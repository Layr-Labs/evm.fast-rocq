From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0004 ProofBatch0009 ProofBatch0006 ProofBatch0015 ProofBatch0018 ProofBatch0155 ProofBatch0038 ProofBatch0014 ProofBatch0023 ProofBatch0040 ProofBatch0156 ProofBatch0007 ProofBatch0010 ProofBatch0008 ProofBatch0003 ProofBatch0011 ProofBatch0012 ProofBatch0017 ProofBatch0005 ProofBatch0016 ProofBatch0019 ProofBatch0041 ProofBatch0035 ProofBatch0039 ProofBatch0021 ProofBatch0020 ProofBatch0042 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0013 ProofBatch0022 ProofBatch0119 ProofBatch0154 ProofBatch0167 ProofBatch0025 ProofBatch0161 ProofBatch0028 ProofBatch0158 ProofBatch0030 ProofBatch0034 ProofBatch0043 ProofBatch0044 ProofBatch0024 ProofBatch0052 ProofBatch0070 ProofBatch0047 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0068 ProofBatch0151 ProofBatch0162 ProofBatch0002 ProofBatch0037 ProofBatch0060 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0049 ProofBatch0139 ProofBatch0076 ProofBatch0157 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0054 ProofBatch0051 ProofBatch0084 ProofBatch0067 ProofBatch0078 ProofBatch0112 ProofBatch0093 ProofBatch0062 ProofBatch0136 ProofBatch0071 ProofBatch0134 ProofBatch0072 ProofBatch0126 ProofBatch0130 ProofBatch0137 ProofBatch0125 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0138 ProofBatch0149 ProofBatch0103 ProofBatch0073 ProofBatch0063 ProofBatch0055 ProofBatch0065 ProofBatch0120 ProofBatch0129 ProofBatch0124 ProofBatch0075 ProofBatch0077 ProofBatch0105 ProofBatch0133 ProofBatch0046 ProofBatch0094 ProofBatch0090 ProofBatch0056 ProofBatch0053 ProofBatch0036 ProofBatch0029 ProofBatch0050 ProofBatch0089 ProofBatch0095 ProofBatch0132 ProofBatch0118 ProofBatch0061 ProofBatch0059 ProofBatch0081 ProofBatch0082 ProofBatch0096 ProofBatch0088 ProofBatch0102 ProofBatch0097 ProofBatch0091 ProofBatch0140 ProofBatch0131 ProofBatch0127 ProofBatch0123 ProofBatch0116 ProofBatch0106 ProofBatch0086 ProofBatch0128 ProofBatch0142 ProofBatch0141 ProofBatch0152 ProofBatch0066.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_to_lab lab_filter stack_alloc word_to_stack stack_rawcall stack_remove stack_names backend data_to_word bvl_to_bvi labLang lab_to_target word_to_word wordConvs word_depth word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps crepSem crepProps pan_commonProps loopSem loopProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters BaselineCompiler SourceDeclarations MachineConfigCorrect MachineInterference SourceFacts BackendConfigFacts BaselineArtifactLayout.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation HeaderInstallation BitmapSeparation ArtifactFacts NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.cakeml.semantics Require ast fpSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof.
From InitE.Compilation Require StackNames WordPipeline Stack RawCalls CompilerConfig StackAllocation StackRemoval FrontendCrep FrontendLoops FrontendWords Sections Target Complete ConcreteCertificate Frontend Maximum.
From Stdlib Require List Setoid ZArith Lia.
From Galette.cakeml.compiler.backend.proofs Require stack_to_labProof stack_rawcallProof stack_allocProof stack_removeProof stack_namesProof lab_filterProof word_gcFunctions backendProof word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof word_depthProof data_to_word_gcProof.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.semantics Require wordConvs wordSem stackSem stackProps labSem targetSem backendProps targetProps labProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts consts_with permute_swap.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Target Require RegisterNameFacts Configuration ReducedTypes.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.semantics.proofs Require evaluateProps semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.

Module Qb04.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import QcAK.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YaPz g b)(YdL(YaZ fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YQz ->List.nth_error args j=Some Ycaj ->
leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Ycm F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdL _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Yb3Y g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye7 _ fast_sound _ _ Q a x y i Ma).
- apply(Ya3i YQz f args i_key(Var Local YaDT)32 j);[exact YaVU|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YbgS _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaZ fast_leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End Qb04.

Module Qdf6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Definition rb:=dispatch YQY YTJ.
Definition rg:=YaCi request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YDp w->List.forallb(differs w)YTJ=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->
evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue /\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YDp)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Yepo YQY w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybc _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YTJ dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s /\unlisted s /\j<=dimword 64 /\
(forall i,Ya s i_key i ->dimword 64-YfG i<=j).
Eval vm_compute in segment_base rb.
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qdx.YbV s request_loop(YI request_loop+(YI request_loop+118)*dimword 64).
Proof.
intros M U r t k E Good W;refine(YnI YI rg rb no_kind_inv 118 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma & A & Cap & Rank)G Nz Tick Step NT.
destruct(Yape a i_key(Var Local(strlit "n"))v G Nz)as(i & I & Low).
change(YfG i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x & u & No & NC & Same)].
+ rewrite Yes in Step;injection Step as <- <-;split.
* intros h P;pose proof(YbQu rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
* exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as <-.
rewrite(YTR i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+ rewrite No in Step;injection Step as <- <-;split.
* intros h P;pose proof(YbQu rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
* destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End Qdf6.

Module QcRA.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1.
Import Qb6 Qdn QaVP Qnj QazU Qtx Qb0r Qbve.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLs length_state.

Import Qbfs.
Import QceT.

Definition economical:=leaves |+ (strlit "memzero",QaQR.zero) |+ (strlit "memcpy",QaQR.copy).
Lemma economical_ok {F}:@Ydk F(YaZ economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaZ in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as <-;exact(QaQR.Yacq F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+ subst f;injection Lookup as <-;exact(QaQR.zero_bound F ps p sh Decl).
+ exact(YaO4 _ _ _ _ _ Decl Lookup).
Qed.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(economical,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[apply YeGK|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Eval vm_compute in match snd tree_state with(_,(_, (x,_)))::_=>x|_=>0 end.
Print small_price.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply Ydab.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QcRA.

Module Qdf7.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Import Qbve Qnj QcRz QcRA.
Local Transparent Yi guestAst.
Lemma vector_decl:YmF(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YaiQ);(strlit "memzero",YaiQ)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YawN F).
- exact(Yas7 F).
- exact(YeOM F).
- exact(small_good F).
- exact(YaID F _ 38 96 _(N.le_refl _) (N.le_refl _) (YaW3 F)).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(315910500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YbOV F(strlit "htr_bytes_vector") [top;(0,96);top]315910500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YaOM in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YaiQ;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in *;lia|apply R;[unfold small_price,after in *;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qb6 Qdn Qbfs Qtx QceT.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydk F(YaZ fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaZ fast_leaves)YbUs.
End Qdf7.

Module QdV3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import Qdf6 QcAJ QcRx QcRy.
Import Qdf7.
Definition single_fee:N:=2700000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YQY.
Definition selected_price f:=YdL(YaZ fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YTJ=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YDp w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaQ YI(selected_call f)s)as(j&J).
destruct(YdL5 YQY w f YTJ s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YbqE YQY w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye7 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w YTJ=Some f ->List.In(f,1%nat)YQz ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->Ya s YDp w->Qdx.YbV s request_loop(YaPz rg rb single_fee).
Proof.
intros P In Bound;refine(Yb3Y rg rb single_fee(fun u:state 64 F=>Ya u YDp w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YbqE YQY w f _ a Ka P)in E.
refine(Ya3i YQz f YQY i_key(Var Local YaDT)32 1(fun u=>Ya u YDp w)YaVU In(proj2 Qa2u.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybl YDp(counted_call f YQY i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YbgS _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=YaPz rg rb single_fee.
Lemma request_loop_work {F}:@Ycm F YI request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w & Not).
assert(K:Ya s YDp w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YTJ in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ydrx _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Yd40 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ydn3 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ydi4 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ydjz _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaZ leaves)Yahr with Some n=>n|None=>0 end.
Lemma list_work {F}:@Ycm F YI Yahr list_fee.
Proof.
refine(YAk(fun _ _=>Some dispatch_loop_cost)_ YaO4 _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves |+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match YdL(YaZ request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Ycm F YI requests total_requests.
Proof. refine(Ye7 _(YmI _ _ _ _ _ _ YaO4 YdRT list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QdV3.

Module QceV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import Qb04.
Import QceU.
Definition outer_prices r:=leaves |+ (strlit "htr_payload",Qb04.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match YdL(YaZ(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition Yj7e:=Eval vm_compute in merkle_cost total_requests.





Print Yj7e.
End QceV.

Module QcRB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QhZ QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.

Import QceU.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.

Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S Qbx8 QcL QceV Qb04.

Import Qnj.
 
Definition heaped(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs /\Yaas w /\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs /\Yaas w /\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->Yaas w' ->space w'<=space w ->kr v w' k.
Lemma YcSW F f ps body sh G n P:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(heaped G n P) ->@spec_ok F f(held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh(Gv & Hw & Hx & Hr)r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs(fun k=>k<=n) (fun v _ k=>k<=n /\P vs v)M W L Sh(conj Gv(conj Hw(conj(fun _ h=>h) (fun v _ k a b=>conj a b))))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' & W' & Le & Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as <- <- <-.
destruct(Yip body s t _ Fl M(proj2(YbfB s w W)Hw)E eq_refl)as(Rm & Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(YbfB t _ W')Ht)|rewrite <-(YbQw t _ W'),<-(YbQw s w W);exact Rm].
Qed.
 
Definition YcDt:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word n)]=>
(forall k,k<=100 ->kx k) /\Yaas w /\forall v w' k,k<=100 ->Yaas w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma YfdP F:@spec_ok F(strlit "alloc")YcDt.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn[YcDt]in H;try contradiction;destruct H as(Hx & Hw & Hr).
pose proof(Y2G F ps body sh D s w _(fun k=>k<=100)(fun _ _ k=>k<=100)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as C.
pose proof(YfdN F ps body sh D s w[ValWord n] (fun _=>True)(fun _ w' _=>Yaas w' /\space w'+w2n n<=space w)M W L Sh
(conj(fun _=>Logic.I)(conj Hw(fun _ _ _ a b=>conj a b)))r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1 & _ & C),T as(w' & W' & T1 & T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma YdYk w:space w<=2952790018.
Proof.
assert(Lim:w2n Yy=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
 
Lemma YfBf:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YgnW:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YdcN:N:=28.
Definition modest(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word n)]=>w2n n<=2^YdcN|_=>False end.
Definition log_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=YdcN /\w2n n<=2^w2n d|_,_=>False end.
Lemma YgtN(d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl(n2w 1)d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as <-.
rewrite lsl_value by exact Ld;change(w2n(n2w 1:word 64))with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem YhX1 F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)YfBf eq_refl);intros vs w kx kr Sh(G & Hw & Hx & Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,YdcN in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(YfE(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28 /\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w1 a(d & -> & Ld & La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(YgtN(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+ apply Yv4 in G1;cbn[word_cmp]in G1;rewrite YqS in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YaL5 by(unfold wrap;lia);unfold after;lia].
+ apply YAx in G1;cbn[word_cmp]in G1;rewrite YqS in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,YdcN;split;assumption].
Qed.
Definition one_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs with[a;b]=>v=a \/v=b|_=>False end.
Theorem YjDR F:@spec_ok F(strlit "max") (heaped(fun _=>True)100 one_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)YgnW eq_refl);intros vs w kx kr Sh(_ & Hw & Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma YjCr F:@spec_ok F(strlit "heap_mark") (heaped(fun _=>True)100(fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_ & _ & Hx & Hr);exact(YawN F ps body sh D s w vs kx kr M W L Sh(conj Hx(fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP Yi(strlit "heap_mark")=Some(ps,(Yh guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem YhX2 F:@spec_ok F(strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(YcSW F _ _ _ _ _ _ _ YfBf ltac:(vm_compute;reflexivity) (YhX1 F)). Qed.
Theorem YjDS F:@spec_ok F(strlit "max") (held(fun _=>True)100 one_of).
Proof. exact(YcSW F _ _ _ _ _ _ _ YgnW ltac:(vm_compute;reflexivity) (YjDR F)). Qed.
Theorem YeIp F:@spec_ok F(strlit "heap_mark") (held(fun _=>True)100(fun _ _=>True)).
Proof. destruct mark_lookup as(ps & sh & D);exact(YcSW F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (YjCr F)). Qed.
End QcRB.

Module Qdf8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QhZ QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.

Import QceU.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.

Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S Qbx8 QcL QceV Qb04.
Import Qnj QcRB.

 
Definition Ycvb:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->YaZ QcAK.fast_leaves f=Some n ->@spec_ok F f(Ygt n).
Proof. intros D Q;exact(YyI F _ _ _ _ _ D(QcAK.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition Yd2M:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));
(strlit "alloc",YcDt);(strlit "memcpy",guarded QNP.fits copy_price YaK8);(strlit "memzero",guarded QNP.fits YaM4(fun _ _=>True));(strlit "sha256_pair",Ygt Ycvb);(strlit "heap_release",Ygt 5)].
Lemma YgA9 F:@spec_ok F(strlit "sha256_pair") (Ygt Ycvb).
Proof. flat. Qed.
Lemma YeZt F:@spec_ok F(strlit "heap_release") (Ygt 5).
Proof. flat. Qed.
Lemma YlCQ F:@specs_ok F Yd2M.
Proof.
unfold Yd2M;repeat(apply specs_cons;[|]);[exact(YhX2 F)|exact(YjDS F)|exact(YeIp F)|exact(YfdP F)|exact(YaW3 F)|exact(YaIw F)|exact(YgA9 F)|exact(YeZt F)|exact specs_nil].
Qed.
Lemma Yhj3:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YdTV(vs:list(panSem.v 64)):Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28 /\w2n l<=2^28|_=>False end.
Definition Y9s:N:=1360000000000.
 
Lemma Yfem(a:word 64):w2n a<=2^28 ->w2n(a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma YiZs(c:word 64)r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb(negb(bool_decide(1=0)))false)with false in H;injection H as <-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small(a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in *;rewrite <-(n2w_w2n a),<-(n2w_w2n b)at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma Yg1V b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with |- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t |- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition Yg8x:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma YlbQ a b:copy_price[a;b;panSem.Val(Word(n2w 32))]=Yg8x.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with |- QNP.fits[_;_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end;
rewrite ?YlbQ in *;unfold Yg8x in *.
 
Lemma YlCP(n d s:word 64)a b:log_of[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->
space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28 /\w2n n<=w2n s /\1<=w2n s<=92274688 /\w2n(n*n2w 32)%w=32*w2n n /\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld & Ln)Sh Sp;unfold YdcN in Ld;pose proof(YgtN(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite Yfem in Sp by exact Up;pose proof(YdYk b);pose proof(YdYk a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite <-V in Ln;change(2^28)with 268435456 in *.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply Yfem;change(2^28)with 268435456;lia.
- rewrite Yfem;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b |- _=>
destruct(YlCP n d s a b L S T)as(?Ld & ?Ln & (?Sl & ?Sh) & ?Vn & ?Vr)end.
Lemma copy_most a b(x:word 64):w2n x<=2952790016 ->copy_price[a;b;panSem.Val(Word x)]<=35433480902.
Proof. intro H;exact(Yg1V 38 96(w2n x)2952790016 H). Qed.
Lemma Yh3V a(x:word 64):w2n x<=2952790016 ->YaM4[a;panSem.Val(Word x)]<=23991419371.
Proof. intro H;exact(Yg1V 36 65(w2n x)2952790016 H). Qed.
Ltac bulk:=repeat match goal with
| H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(copy_most a b x ltac:(lia)));clear H
| H:?k<=YaM4[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(Yh3V a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,YcDt,guarded,priced,Ygt.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem YlCL F:@spec_ok F(strlit "merkleize") (heaped YdTV Y9s(fun _ _=>True)).
Proof.
apply(body_ok F Yd2M 40 _ _ _ _ _(YlCQ F)Yhj3 eq_refl);intros vs w kx kr Sh(G & Hw & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn & Gl).
unfold guestFn_merkleize;open_step;unfold Yd2M;twalk;try solve[apply Hx;unfold after,Y9s in *;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,Y9s in *;lia].
all:try solve[apply Hr;[unfold after,Y9s in *;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold QNP.fits,Yaws;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,Y9s in *;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base /\1<=w2n cur<=w2n w4 /\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur & -> & Cu & Ac);reduce;split;[apply Hx;unfold after,Y9s;lia|split;intro Gc].
- apply Yv4 in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,Y9s in *;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h |- _=>pose proof(YiZs _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf /\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with |- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(YfE(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base /\w2n j<=w2n hf /\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j & -> & Lj & Aj);reduce;split;[apply Hx;unfold after,Y9s;lia|split;intro Gj].
+ apply Yv4 in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ycvb in *;try solve[apply Hx;unfold after,Y9s in *;lia].
eexists;split;[reflexivity|rewrite YaL5 by(unfold wrap;lia);unfold after;lia].
+ apply YAx in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,Y9s in *;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,Y9s in *;lia].
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base /\w2n d<=28 /\a<=1351272000100+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d & -> & Lj & Aj);reduce;split;[apply Hx;unfold after,Y9s;lia|split;intro Gj].
+ apply Yv4 in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ycvb in *;try solve[apply Hx;unfold after,Y9s in *;lia].
eexists;split;[reflexivity|rewrite YaL5 by(unfold wrap;lia);unfold after;lia].
+ twalk;short;try solve[apply Hx;unfold after,Y9s in *;lia].
all:apply Hr;[unfold after,Y9s in *;lia|exact Logic.I].
Qed.
Theorem YlCM F:@spec_ok F(strlit "merkleize") (held YdTV Y9s(fun _ _=>True)).
Proof. exact(YcSW F _ _ _ _ _ _ _ Yhj3 ltac:(vm_compute;reflexivity) (YlCL F)). Qed.
End Qdf8.

Module QdV4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QhZ QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.

Import QceU.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.

Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S Qbx8 QcL QceV Qb04.
Import Qnj QcRB Qdf8.

 
Definition few:N:=92274688.
Definition YcmT(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n<=few|_=>False end.
Definition YdNH:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",YcDt);(strlit "merkleize",held YdTV Y9s(fun _ _=>True));
(strlit "memcpy",guarded QNP.fits copy_price YaK8);(strlit "memzero",guarded QNP.fits YaM4(fun _ _=>True));(strlit "sha256_pair",Ygt Ycvb);(strlit "heap_release",Ygt 5)].
Lemma Ykih F:@specs_ok F YdNH.
Proof.
unfold YdNH;repeat(apply specs_cons;[|]);[exact(YeIp F)|exact(YfdP F)|exact(YlCM F)|exact(YaW3 F)|exact(YaIw F)|exact(YgA9 F)|exact(YeZt F)|exact specs_nil].
Qed.
Lemma Ykig:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ya7s:N:=20410000000000.
Lemma YiPj(c:word 64)r:w2n c<=2^28 ->wordLang.word_sh ast.Lsl c 2=Some r ->w2n r=4*w2n c.
Proof.
intros L H;change(2^28)with 268435456 in L;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as <-.
rewrite lsl_value by lia;change(2^2)with 4;rewrite N.mod_small by(unfold wrap;lia);lia.
Qed.
Lemma Ylbu a:YaM4[a;panSem.Val(Word(n2w 32))]=296.
Proof. vm_compute;reflexivity. Qed.
Ltac brief:=short;rewrite ?Ylbu in *;try match goal with |- QNP.fits[_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end.
 
Definition YkU9(base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),
l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base /\k<=15 /\w2n kw=k /\w2n size=4^k /\3*w2n off+1=4^k /\Yaas w /\a<=h+(Y9s+300)*k.
Theorem Ykif F:@spec_ok F(strlit "merkleize_progressive") (heaped YcmT Ya7s(fun _ _=>True)).
Proof.
apply(body_ok F YdNH 40 _ _ _ _ _(Ykih F)Ykig eq_refl);intros vs w kx kr Sh(G & Hw & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold YcmT,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold YdNH;twalk;try assumption;try solve[apply Hx;unfold after,Ya7s in *;lia].
match goal with |- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YfE(YkU9 base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after,Y9s;lia]. }
intros l' u a(r0 & off & size & kw & -> & Lk & Vk & Vs & Vo & Hu & Ak);reduce;split;[apply Hx;unfold after,Y9s,Ya7s in *;lia|split;intro Gc].
- apply Yv4 in Gc;cbn[word_cmp]in Gc;rewrite YqS in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
twalk;try assumption;unfold YdTV,Y9s in *;try solve[apply Hx;unfold after,Ya7s in *;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r |- _=>pose proof(YiPj _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YaL5 by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after,Y9s;lia|shown;fail].
- clear Gc;assert(Ak':a<=20400000006000)by(unfold Y9s in Ak;lia);clear Ak;twalk;brief;try solve[apply Hx;unfold after,Ya7s in *;lia].
match goal with |- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(YfE(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base /\w2n c<=15 /\a2+13700*w2n c<=20400000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c & -> & Lc & Ac);reduce;split;[apply Hx;unfold after,Ya7s;lia|split;intro Gj].
+ apply Yv4 in Gj;cbn[word_cmp]in Gj;
assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite <-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold Ycvb in *;try solve[apply Hx;unfold after,Ya7s in *;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+ twalk;brief;try solve[apply Hx;unfold after,Ya7s in *;lia].
all:apply Hr;[unfold after,Ya7s in *;lia|exact Logic.I].
Qed.
 
Lemma YjIi F:@spec_ok F(strlit "mix_in_length") (Ygt 2590459791455).
Proof. flat. Qed.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped YcmT Ya7s(fun _ _=>True));(strlit "mix_in_length",Ygt 2590459791455)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(Ykif F)|exact(YjIi F)|exact specs_nil]. Qed.
Lemma Yjuz:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=23000459792000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem Yjuw F:@spec_ok F(strlit "htr_plist_chunks") (heaped YcmT list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)Yjuz eq_refl);intros vs w kx kr Sh(G & Hw & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold YcmT in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold Ya7s in *;try solve[apply Hx;unfold after,list_fee in *;lia].
all:apply Hr;[unfold after,list_fee in *;lia|exact Logic.I].
Qed.
 
Definition Yc0H(_:list(panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few|_=>False end.
Lemma Yh9M F:@spec_ok F(strlit "memcpy") (Ygt 3825909825638).
Proof. flat. Qed.
Lemma Yh3J F:@spec_ok F(strlit "memzero") (Ygt 2590459777786).
Proof. flat. Qed.
Definition pack_table:specs:=[(strlit "alloc",YcDt);(strlit "memcpy",Ygt 3825909825638);(strlit "memzero",Ygt 2590459777786)].
Lemma Yj0D F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(YfdP F)|exact(Yh9M F)|exact(Yh3J F)|exact specs_nil]. Qed.
Lemma Ygyg:FLOOKUP Yi(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_pack_bytes,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition Ycus:N:=6416369604000.
Lemma chunk_count(c:word 64)r a b:wordLang.word_sh ast.Lsr c 5=Some r ->space a+w2n(r*n2w 32)%w<=space b ->w2n r<=few.
Proof.
intros H Sp;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as <-.
pose proof(YdYk b);pose proof(YdYk a);unfold few.
set(r:=word_lsr c 5)in *;assert(V:w2n r=w2n c/32)by(unfold r;rewrite w2n_lsr;reflexivity).
pose proof(Ymv c)as Bc;change wrap with 18446744073709551616 in Bc.
pose proof(N.div_mod(w2n c)32 ltac:(discriminate))as Dm.
assert(E:w2n(r*n2w 32)%w=32*w2n r).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
lia.
Qed.
Theorem Yj0z F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)Ycus Yc0H).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(Yj0D F)Ygyg eq_refl);intros vs w kx kr Sh(G & Hw & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try solve[apply Hx;unfold after,Ycus in *;lia].
all:apply Hr;[unfold after,Ycus in *;lia|unfold Yc0H,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem Yj0A F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)Ycus Yc0H).
Proof. exact(YcSW F _ _ _ _ _ _ _ Ygyg ltac:(vm_compute;reflexivity) (Yj0z F)). Qed.
 
Definition Ydll:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)Ycus Yc0H);
(strlit "htr_plist_chunks",heaped YcmT list_fee(fun _ _=>True));(strlit "heap_release",Ygt 5)].
Lemma YhSn F:@specs_ok F Ydll.
Proof. unfold Ydll;repeat(apply specs_cons;[|]);[exact(YeIp F)|exact(Yj0A F)|exact(Yjuw F)|exact(YeZt F)|exact specs_nil]. Qed.
Lemma YhSj:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YcKb:N:=29416829397000.
Theorem YhSg F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)YcKb(fun _ _=>True)).
Proof.
apply(body_ok F Ydll 20 _ _ _ _ _(YhSn F)YhSj eq_refl);intros vs w kx kr Sh(G & Hw & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold Ydll;hwalk;try assumption;unfold Ycus,list_fee in *;try solve[apply Hx;unfold after,YcKb in *;lia].
all:first[apply Hr;[unfold after,YcKb in *;lia|exact Logic.I]|idtac].
all:match goal with H:Yc0H _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
End QdV4.

Module QcRC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QhZ QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.

Import QceU.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.

Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S Qbx8 QcL QceV Qb04.
Import Qnj QcRB Qdf8 QdV4.

 
 
Definition soft(n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->(Yaas w ->Yaas w') ->kr v w' k.
Lemma YlfL F f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(Ygt n) ->@spec_ok F f(soft n).
Proof.
intros D Fl C ps' body' sh' D' s w vs kx kr M W L Sh(Hx & Hr)r t k E Nt K.
pose proof(C ps' body' sh' D' s w vs(fun k=>k<=n)(fun _ _ k=>k<=n)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' & W' & Le);exists w';split;[exact W'|apply Hr;[exact Le|]].
rewrite D in D';injection D' as <- <- <-;intro Hw.
exact(proj1(YbfB t _ W')(proj2(Yip body s t _ Fl M(proj2(YbfB s w W)Hw)E eq_refl))).
Qed.
Ltac soften:=eapply YlfL;[vm_compute;reflexivity|vm_compute;reflexivity|flat].




















 
Definition Yazb:prog 64:=site Ycc9 payload.
Definition YcdI:prog 64:=site YbmA payload.
Definition loop_part(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition Yb9L:N:=29416829397100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)YcKb(fun _ _=>True))].
Lemma YkU5 F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(YhSg F)|exact specs_nil]. Qed.
Lemma YgYR F(s:state 64 F):mapped s ->has_heap s ->Qdx.YbV s(loop_part Yazb)Yb9L.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(YkU5 F)M(YfUh s)_).
intros w W;pose proof(proj1(YbfB s w W)H)as Hw.
let v:=eval vm_compute in(loop_part Yazb)in change(loop_part Yazb)with v.
unfold round_table,Yb9L;hwalk;try assumption;unfold YcKb in *;unfold after in *;try lia.
Qed.
Definition tx_fee:N:=Eval vm_compute in YaPz(YaCi Yazb) (loop_part Yazb)Yb9L.
Lemma YlD8 F(s:state 64 F):mapped s ->has_heap s ->Qdx.YbV s Yazb tx_fee.
Proof.
intros M H;destruct YdLt as(L1 & A1 & _).
assert(Sh:Yazb=While(YaCi Yazb) (loop_part Yazb))by(vm_compute;reflexivity).
assert(Bd:loop_part Yazb=counted_call(strlit "htr_pbytes") (Yb28 Yazb)i_key)by(vm_compute;reflexivity).
change tx_fee with(YaPz(YaCi Yazb) (loop_part Yazb)Yb9L).
rewrite Sh at 1;refine(Yb3Y _ _ Yb9L has_heap(fun _ h=>h)_(fun u Mu Hu=>YgYR F u Mu Hu)_ s M H).
- vm_compute;reflexivity.
- rewrite Bd;apply(Ya3i YQz(strlit "htr_pbytes")_ i_key(Var Local YaDT)32 2);[exact YaVU|exact YgCV|exact A1|reflexivity|].
intros a z Ma Ha Run;split.
+ rewrite <-Bd in Run;exact(proj2(Yip(loop_part Yazb)a z None ltac:(vm_compute;reflexivity)Ma Ha Run eq_refl)).
+ refine(YbgS _ _ _ _ _ _ _ Run);vm_compute;reflexivity.
Qed.
Definition wd_extra:N:=Eval vm_compute in match leaf_loop_fee(YaCi YcdI) (loop_part YcdI)with Some n=>n|None=>0 end.
Definition wd_fee:N:=Eval vm_compute in YI YcdI+wd_extra.


Print tx_fee. Print wd_fee.
End QcRC.

Module QcAL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qaw QbP Qaf.
Import Qbi Q9K Qa8 Qu1.
Import Parameters SourceSemantics.
Import Qau Qcpx QcBG QaZw QoM QkY Qjv Qs0 QG.
Local Opaque Yi evaluate Yh.
Import QcS Qdx QaH QiJ Qh4 Qae.
Import panProps.
Import Qaa Qab Qex Qa0C Qa4T Qa2u.
Open Scope N_scope.
 
Local Transparent Yh.
Definition Y9u:=site Ycc9 payload.
Definition Ybsl(p:prog 64):bool:=match p with While _(Seq(panLang.Call _ f _)_)=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition outside_hash f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"htr_new_payload_request";"htr_payload"])).
Example tx_loop_body_marked:Ybsl Y9u=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Example hash_exclusions:forallb(YaE Ybsl outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkIW:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yj7d:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(Yh guestFn_htr_payload,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Y9u.
Definition Ycos {F} (p:prog 64) (s:state 64 F):=forall u,reached p s Y9u u ->Y7 u.
Definition YavY {F} p:=forall s:state 64 F,mapped s ->Y7 s ->Ycos p s.
Definition no_hash:=excludes_site Ybsl outside_hash.
Lemma YdHD {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->Ycos p s.
Proof.
intros C E u R;pose proof(YaT _ _ hash_exclusions _ _ _ _ C E R)as Off;rewrite tx_loop_body_marked in Off;discriminate Off.
Qed.
Lemma Yb0e {F} p(s:state 64 F):Ybsl p=false ->
(forall q u,child_run p s q u ->Ycos q u) ->Ycos p s.
Proof.
intros Off Step u R;destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a & b & A & B)].
- rewrite tx_loop_body_marked in Off;discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma Yf5S {F} p:no_hash p=true ->@YavY F p.
Proof. intros Q s M _;apply YdHD;[exact(proj1 M)|exact Q]. Qed.
Lemma Yf5Q {F} k sh e p:@YavY F p ->@YavY F(Dec k sh e p).
Proof.
intros Path s M A;apply Yb0e;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma Yf5R {F} a b:@YavY F a -> @YavY F b ->
(forall s t:state 64 F,mapped s ->Y7 s ->evaluate(a,s)=(None,t) ->Y7 t) ->
@YavY F(Seq a b).
Proof.
intros L R Keep s M A;apply Yb0e;[reflexivity|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YP;eassumption|eapply Keep;eassumption].
Qed.
Lemma Yext {F} a b:@YavY F a ->no_hash b=true ->@YavY F(Seq a b).
Proof.
intros Left Right s M A;apply Yb0e;[reflexivity|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply YdHD;[exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma Yf5P {F} k sh f args p:Ybsl(DecCall k sh f args p)=false ->outside_hash f=true ->
@Ybbp F f -> @YavY F p ->@YavY F(DecCall k sh f args p).
Proof.
intros Mk Off Keep Path s M A;apply Yb0e;[exact Mk|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>apply YdHD;[exact(proj1 M)|exact(Yeh _ _ hash_exclusions _ _ _ _ _ _(proj1 M)E Off)]end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Cl);rewrite(proj1 M)in L end.
apply Path.
+ match goal with E:evaluate(_,?entry)=_ |- _=>exact(YP _ entry _ _ E M)end.
+ match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
Local Transparent Y9u.
Lemma Yjzj:exists g b,Y9u=While g b /\no_hash b=true /\arena_check Yye b=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
 
Lemma Yi0A {F}:@YavY F Y9u.
Proof.
intros s M A u R;destruct Yjzj as(g & b & Eq & Off & Chk);rewrite Eq in R.
assert(I:forall q v,reached(While g b)s q v ->(q=While g b /\Y7 v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> & Ax)|Ex];[|right;exact(YDk _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;exact Off|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_ |- _=>refine(YvL Yye YHz _ Chk(dec_clock x)v r Mx Ax E _);destruct K as[->| ->];exact Logic.I end. }
destruct(I _ _ R)as[(_ & Q)|Q];[exact Q|].
exfalso;rewrite <-Eq in Q;revert Q;vm_compute;discriminate.
Qed.
Local Opaque Y9u.
Lemma Yf5W {F} f args ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->@YavY F body ->@YavY F(panLang.Call(Some(None,None))f args).
Proof.
intros Decl Body s M A;apply Yb0e;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
apply Body;assumption.
Qed.
Lemma YkVK {F} f ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->arena_check Yye body=true ->@Ybbp F f.
Proof.
intros D C vs p ls sh L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(YvL Yye YHz _ C(set_locals ls s)t(Some(panSem.Return v))M A E Logic.I).
Qed.
Lemma mark_lookup:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac route_step:=first[apply Yf5Q
|eapply Yf5P;[reflexivity|vm_compute;reflexivity|first[apply YbTH|exact(YkVK _ _ _ _ mark_lookup ltac:(vm_compute;reflexivity))]|]
|eapply Yf5R;[apply Yf5S;vm_compute;reflexivity| |intros st fin M A E;refine(YvL Yye YHz _ _ st fin None M A E Logic.I);vm_compute;reflexivity]].
Lemma Yj7g {F}:@YavY F(Yh guestFn_htr_payload).
Proof.
unfold Yh;cbn[guestFn_htr_payload body];repeat route_step.
eapply Yext;[exact(@Yi0A F)|vm_compute;reflexivity].
Qed.
Lemma YkI3 {F}:@YavY F(Yh guestFn_htr_new_payload_request).
Proof.
unfold Yh at 1;cbn[guestFn_htr_new_payload_request body];do 2 route_step.
eapply Yext;[eapply Yf5W;[exact Yj7d|exact(@Yj7g F)]|vm_compute;reflexivity].
Qed.
Ltac main_step:=first[apply Yf5Q
|eapply Yext;[eapply Yf5W;[exact YkIW|exact(@YkI3 _)]|vm_compute;reflexivity]
|eapply Yf5P;[reflexivity|vm_compute;reflexivity|apply YbTH|]
|eapply Yf5R;[apply Yf5S;vm_compute;reflexivity| |first[apply YdqR|intros st fin M A E;refine(YvL Yye YHz _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Lemma YjBj {F}:@YavY F YpC.
Proof. unfold YpC,YoD;cbn[guestFn_main body];repeat main_step. Qed.
Lemma YjBk {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->Ycos YoD s.
Proof.
intros M Base;change YoD with(Seq Yf2 YpC);apply Yb0e;[reflexivity|].
intros q u St;inversion St;subst.
- apply YdHD;[exact(proj1 M)|vm_compute;reflexivity].
- apply YjBj;[eapply YP;eassumption|eapply Yyi;eassumption].
Qed.
Theorem YlDZ {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Y9u u ->Y7 u.
Proof.
intros M Base;revert u;change(Ycos QG.entry_call s);apply Yb0e;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
exact(YjBk(set_locals ls(dec_clock s))M Base).
Qed.
Theorem YhkS {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Y9u u ->has_heap u.
Proof.
intros M Base R;destruct(YlDZ s u M Base R)as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
End QcAL.

Module Qdf9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QhZ QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbqx.


Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.

Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S Qbx8 QcL QceV Qb04.
Import QcRC QcAL Qbfs Qdf7 QdV3 QmQ Qau Qaj.
 
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some tx_fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaZ fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):Ykr root start(YaZ fast_leaves).
Proof. intros f ps p sh n D Q;apply Yfu;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Lemma tx_loop_reached:Ycj QG.entry_call start Yazb tx_fee.
Proof. intros s r t k R M;exact(YlD8 F s M(YhkS start s Ms Base R)r t k). Qed.
Lemma payload_reached:Ycj QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y6m _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=tx_fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Yfu;change(leaf_loop_fee(YaCi YcdI) (loop_part YcdI)=Some price)in P.
exact(root_loop(YaCi(site YbmA payload))_(Yb28(site YbmA payload))_ price Yfju(proj2(proj2(proj2 YdLt)))P).
Qed.
Definition thin_prices:=outer_prices total_requests |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:Ykr QG.entry_call start(YaZ thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaZ,thin_prices,outer_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as <-;destruct YeQw as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as <-;destruct requests_decl as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;apply Yfu,requests_work. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N3];[congruence|].
apply Yfu;exact(YaO4 _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match YdL(YaZ thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:phase_ok Merkle thin_merkle.
Proof.
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qau.Yad _ _ _ D)as B.
refine(YSo _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.


Print thin_payload_fee. Print thin_merkle.
End Qdf9.

Module QdV5.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaC Qat QaP QaL QaF QZ Qad Qtc Qaf QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak.
Import QdR Qgt Qsj Qcq QkP QaT Qcu Qpw Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QiB QcA QfE Qf9.
Import Qcm Qn0 Qab QaJ Qf1 QaW Qfw QaKY QaMI.
Import QgV Qb3 Qac QhD QbG Qib Qag Qaa Qau QdC QcB Qai QaN.
Import Qcx Qwr QCB QvA QpJ QhO QKW QJP QLF QD0.
Import QGn QMc QKm QJV Q7g Qaca Q91.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT QaH Qay Qtt QN QT QQ QJ Qaj QeI.
Import QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv.
Import Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ Qyp.
Import QLY QMU QM1 Qa1 QwN Qxn Qtk QhZ QcS QNf Qdn.
Import QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam.
Import QkM Qqt QkE QsZ QjV Qgi Qgl QrN Qqf QhM Qaq2 QI6.
Import Qml Qb6.
Import string.
Import QUo QLl Qdt QG3 QbP QpT QPo QsE Q5z Q6B QD7 QDk.
Import QDB QbEK QbBr QvI QoY QXL QmQ QaDZ.

Import Qu1 QnN QaX Qae QcL Qaw QiJ Qh4 QaRr QnC QaKr Qyy QAL Qa3C Qb0t.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qbvl Qbvg Qbmm Qaxk.
 
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Theorem hashes_heap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YRp u ->has_heap u /\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ refine(YkX hashes_mark start u YRp 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
unfold QiJ.room,QeS.YwO;rewrite Ph;cbn[ValWord];change(w2n Qae.Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016 <? 2952790016-w2n h)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:Yjj YRp hashes_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & Facts).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
destruct(hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(Ya65 _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in *;lia.
Qed.
End QdV5.

Module QcoP.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 Qbot QbVJ QbRb.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Definition item_split:spec:=fun vs w kx kr=>(forall k,k<=item_cost ->kx k) /\
forall a b c d w' k,k<=item_cost ->(a=n2w 1 \/k<=1500) ->kr(panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d])w' k.
Lemma item_decl:YmF(strlit "rlp_item") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item)quad.
Proof. look_up. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygt,priced].
Theorem item_split_ok F:@spec_ok F(strlit "rlp_item")item_split.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in *;
try match goal with K:_<=count_steps _ |- _=>apply count_all in K end;try solve[apply Hx;unfold item_cost,count_steps,count_base in *;lia].
all:try solve[apply Hr;[unfold item_cost,count_steps,count_base in *;lia|first[left;reflexivity|right;lia]]].
all:tests;numbers;lia.
Qed.

Local Transparent Yi guestAst.
Lemma fixed_item_decl:YmF(strlit "tx_fixed_bytes") [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One.
Proof. look_up. Qed.
Lemma scalar_item_decl:YmF(strlit "tx_scalar_item") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma list_item_decl:YmF(strlit "tx_list_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma scalar_word_decl:YmF(strlit "tx_scalar_word") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One.
Proof. look_up. Qed.
Lemma scalar_wide_decl:YmF(strlit "tx_scalar_u256") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
 
Definition slot_read(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word arr)::panSem.Val(Word i)::_=>ordinaryDomain(arr+i*n2w 16)%w /\ordinaryDomain(arr+(i*n2w 16+n2w 8))%w|_=>False end.
Definition field(dear cheap:N) (P:panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\
forall v w' k,k<=cheap ->slot_read vs ->P v ->kr v w' k.
Definition field_cost:N:=item_cost+20000.
Definition item_specs:specs:=[(strlit "rlp_item",item_split)].
Lemma item_specs_ok F:@specs_ok F item_specs.
Proof. apply specs_cons;[apply item_split_ok|apply specs_nil]. Qed.
Ltac field_pay Hx Hr:=unfold after,field_cost in *;first[apply Hx;lia|apply Hr;[lia|first[assumption|split;assumption]|first[exact I|idtac]]].
Ltac iwalk:=repeat first[progress lwalk|progress unfold item_split,field].
Lemma kind_cheap(a:word 64)k:(a=n2w 1 \/k<=1500) ->(if word_cmp NotEqual a(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->k<=1500.
Proof. intros[->|L]H;[vm_compute in H;discriminate H|exact L]. Qed.
Ltac kinds:=repeat match goal with H:?a=n2w 1 \/_,G:(if word_cmp NotEqual ?a(n2w 0)then _ else _)=n2w 0 |- _=>pose proof(kind_cheap _ _ H G);clear H end.
Theorem fixed_item_ok F:@spec_ok F(strlit "tx_fixed_bytes") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)fixed_item_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_fixed_bytes,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem list_item_ok F:@spec_ok F(strlit "tx_list_item") (field field_cost field_cost(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)list_item_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
iwalk;field_pay Hx Hr.
Qed.
Definition scalar_field(dear cheap:N):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\
forall p n w' k,k<=cheap ->slot_read vs ->kr(panSem.RStruct[ValWord p;ValWord n])w' k.
Theorem scalar_item_ok F:@spec_ok F(strlit "tx_scalar_item") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_item,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in *;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "tx_scalar_item",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YXE(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YbZC|apply specs_nil]]. Qed.
Theorem scalar_wide_ok F:@spec_ok F(strlit "tx_scalar_u256") (field field_cost 12000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_wide_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0 |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YXE]in *;field_pay Hx Hr.
Qed.
Theorem scalar_word_ok F:@spec_ok F(strlit "tx_scalar_word") (field field_cost 5000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_word_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field];try solve[field_pay Hx Hr].
match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0 |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;
rewrite <-(n2w_w2n n);set(m:=w2n n)in *;clearbody m;rename H into M8 end.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "j") (strlit "v")m 60 4000))end.
{ exists 0;eexists;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
intros l u b(j & x & Lj & -> & Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,field_cost in *;lia|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[field_pay Hx Hr].
exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in *;lia]].
- lwalk;field_pay Hx Hr.
Qed.
End QcoP.

Module QcAM.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 Qbot QbVJ QbRb QcoP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Local Transparent Yi guestAst.
Lemma slices_decl:YmF(strlit "rlp_list_to_slices") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_to_slices) (Comb[One;One]).
Proof. look_up. Qed.
Lemma hashes_decl:YmF(strlit "decode_blob_hashes") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_blob_hashes) (Comb[One;One]).
Proof. look_up. Qed.
Lemma access_decl:YmF(strlit "decode_access_list") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_access_list) (Comb[One;One]).
Proof. look_up. Qed.
Lemma authorizations_decl:YmF(strlit "decode_authorizations") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_authorizations) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition walk_state(E:env)x p c a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(16*i) /\l=upd x(ValWord(n2w i))E /\a<=a0+c*i.
Definition slots_most:N:=1944059872.
Lemma few_slots p i:inside p(16*i) ->i+1<slots_most.
Proof. intro In;pose proof(Y70 _ _ In)as Top;unfold YjN,slots_most in *;lia. Qed.
Lemma pair_words(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Ltac pairs:=match goal with H:shape_of ?v=Comb[One;One] |- _=>let E:=fresh "E" in destruct(pair_words v H)as(? & ? & E);first[is_var v;subst v|injection E as E;subst];clear H;cbv iota beta end.
Definition copy_most:N:=Eval vm_compute in copy_price[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 32)].
Ltac short_copy:=match goal with H:_<=copy_price ?v |- _=>closed_last v;change(copy_price v)with copy_most in H end.
Definition list_specs:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_list_to_slices",Ygt slices_cost);(strlit "alloc",Ygt 84);(strlit "memcpy",guarded fits copy_price YaK8);
(strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_list_item",field field_cost field_cost(fun _=>True));
(strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
apply specs_cons;[apply item_split_ok|].
apply specs_cons;[exact(YyI F _ _ _ _ _ slices_decl(slices_price F))|].
apply specs_cons;[apply(QNP.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YaW3|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply list_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]]].
Qed.
Ltac mwalk:=repeat first[pairs|progress iwalk|open_guard|settle|short_copy].
Ltac take Hx:=apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx|reduce;split;intro G].
Ltac walk_array name i c:=match goal with |- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(name,panSem.RStruct[panSem.Val(Word ?x);_])]=>
apply(YfE(walk_state E i x c a));[exists 0;split;[left;reflexivity|split;[reflexivity|lia]]|]end end.
Ltac next_element In i:=exists(i+1);split;[first
[match goal with S:slot_read(panSem.Val(Word ?x)::panSem.Val(Word(n2w i))::_) |- inside ?x _=>exact(next_slice x i In(proj1 S) (proj2 S))end
|match goal with A:ordinaryDomain(?x+n2w i*n2w 16)%w,B:ordinaryDomain(?x+(n2w i*n2w 16+n2w 8))%w |- inside ?x _=>exact(next_slice x i In A B)end]
|split;[rewrite(plus_one i);reflexivity|]].
Local Opaque item_cost slices_cost.
Definition hash_step:N:=2600+copy_most.
Definition hashes_price:N:=slices_cost+field_cost+3000+hash_step*slots_most.
Theorem hashes_work F:@Ycm F YI(Yh guestFn_decode_blob_hashes)hashes_price.
Proof.
refine(Yta F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=hashes_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=hashes_price).
assert(Hx:forall k,k<=hashes_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=hashes_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=hashes_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_blob_hashes,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,hashes_price in *;lia).
walk_array(strlit "lst") (strlit "i")hash_step.
intros l u b(i & In & -> & Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+hash_step<=slices_cost+1000+hash_step*slots_most)by(unfold after in *;nia).
take Hx;[unfold after,hashes_price in *;lia| |].
all:mwalk;try(apply Hx;unfold after,hashes_price,hash_step in *;lia).
all:try(apply Hr;unfold after,hashes_price,hash_step in *;lia).
next_element In i;unfold after,hash_step in *;lia.
Qed.
Definition record_step:N:=item_cost+2*slices_cost+2*field_cost+10000+hash_step*slots_most.
Definition records_price:N:=slices_cost+3000+record_step*slots_most.
Theorem records_work F:@Ycm F YI(Yh guestFn_decode_access_list)records_price.
Proof.
refine(Yta F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=records_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=records_price).
assert(Hx:forall k,k<=records_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=records_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=records_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_access_list,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,records_price in *;lia).
walk_array(strlit "lst") (strlit "i")record_step.
intros l u b(i & In & -> & Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+record_step<=slices_cost+1000+record_step*slots_most)by(unfold after in *;nia).
take Hx;[unfold after,records_price in *;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,field_cost in *;lia).
all:try(apply Hr;unfold after,records_price,record_step in *;lia).
match goal with |- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=b+item_cost+2*slices_cost+field_cost+4000)by(unfold after in *;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l u' e(j & In' & -> & Pay');clear G;pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=b+item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,records_price,record_step in *;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,hash_step in *;lia).
1:{ next_element In' j;unfold after,hash_step in *;lia. }
next_element In i;unfold after,record_step,hash_step in *;lia.
Qed.
Definition grant_step:N:=item_cost+slices_cost+field_cost+60000.
Definition grants_price:N:=slices_cost+3000+grant_step*slots_most.
Theorem grants_work F:@Ycm F YI(Yh guestFn_decode_authorizations)grants_price.
Proof.
refine(Yta F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grants_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=grants_price).
assert(Hx:forall k,k<=grants_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=grants_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grants_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_authorizations,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,grants_price in *;lia).
walk_array(strlit "lst") (strlit "i")grant_step.
intros l u b(i & In & -> & Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+grant_step<=slices_cost+1000+grant_step*slots_most)by(unfold after in *;nia).
take Hx;[unfold after,grants_price in *;lia| |].
all:mwalk;try(apply Hx;unfold after,grants_price,grant_step,field_cost in *;lia).
all:try(apply Hr;unfold after,grants_price,grant_step in *;lia).
all:next_element In i;unfold after,grant_step in *;lia.
Qed.
End QcAM.

Module Qdga.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 Qbot QbVJ QbRb QcoP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QcAM QJ Qaa QiJ Qh4 Qbx8.
 
Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).


Local Opaque item_cost slices_cost.
 
Ltac parts:=match goal with |- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Theorem record_work F:@Ycm F YI records_round record_step.
Proof.
refine(Yta F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=record_step).
assert(Hx:forall k,k<=record_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=record_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=record_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,record_step,field_cost in *;lia).
match goal with |- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in *;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j & In' & -> & Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,record_step in *;lia| |].
all:mwalk;try(apply Hx;unfold after,record_step,hash_step in *;lia).
next_element In' j;unfold after,hash_step in *;lia.
Qed.
Theorem grant_work F:@Ycm F YI grants_round grant_step.
Proof.
refine(Yta F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grant_step).
assert(Hx:forall k,k<=grant_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grant_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=grant_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,grant_step,field_cost in *;lia).
Qed.
 
End Qdga.

Module Qdgb.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 Qbot QbVJ QbRb QcoP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QcAM.
 
Local Opaque item_cost.
Theorem wide_work F:@Ycm F YI(Yh guestFn_tx_scalar_u256)field_cost.
Proof.
refine(Yta F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0 |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YXE]in *;unfold after,field_cost in *;apply Hx;lia.
Qed.
Theorem word_work F:@Ycm F YI(Yh guestFn_tx_scalar_word)field_cost.
Proof.
refine(Yta F scalar_specs 60 _(List.map strlit["arr";"i";"maxb";"envcode"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|e0[|? ?]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?];destruct e0 as[[e]|?|? ?].
all:unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in *;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0 |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;
rewrite <-(n2w_w2n n);set(len8:=w2n n)in *;clearbody len8;rename H into M8 end.
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "j") (strlit "v")len8 60 4000))end;
[exists 0;eexists;split;[lia|split;[reflexivity|unfold after in *;lia]]|].
all:intros l' u b(j & x & Lj & -> & Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in *;apply Hx;lia|reduce;split;intro G];
[apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in *;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in *;lia]].
Qed.
End Qdgb.

Module QdV6.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 Qbot QbVJ QbRb QcoP.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qb6 Qdn QcAM QJ Qaa QzL Qml QLl QUo QqD Qaw QiJ Qh4 QRM Qbx8 Qdga Qddt Qaq2 Qbmm Qa7I Qaxk Qu1 Qddu Qdgb QcPR QcPS.
Import QnC Qa4S.
 
Local Open Scope hol_string_scope.
Import QbRb QcoP QcAM Qdga Qdgb.
Definition decode_rate:N:=Eval vm_compute in(YI(While records_test records_round)+record_step)/32+1.
Definition list_prices:=YaZ(YbQo |+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost)).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition records_flat:N:=Eval vm_compute in 2*YI(While records_test records_round)+record_step.
Definition grants_flat:N:=Eval vm_compute in 2*YI(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=QRM.paid_quote C(Yl0 list_prices 0)list_prices(Ydb l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)).
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(Yl0 list_prices 0)list_prices(Ydb l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst YaeO.
Definition versioned_round:=snd YaeO.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YI(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YI(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YRp).

Local Opaque list_prices.
Lemma list_prices_sound F:@Ydk F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices.
refine(YmI _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YmI _ _ _ _ _ _(YcBQ F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true /\floor_ok grants_round=true /\floor_ok versioned_round=true /\floor_ok YbHK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Yatt:YI(While records_test records_round)+record_step<=decode_rate*32 /\YI(While grants_test grants_round)+grant_step<=decode_rate*96 /\
YI(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)=Some records_paid /\
loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid /\
loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid /\
wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid /\
loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid /\
loop_quote hashes_rate[]rounds_flat YRp=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:Ykr root start list_prices.
Proof. intros f ps body sh n D Q;exact(Yfu _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:Yfq C root start(Ydb l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->
Ych C root start q n ->loop_quote C l n p=Some k ->Ych C root start p k.
Proof.
intros Rt Rg Q E;refine(QRM.paid_quote_ok C _ _ _ _ root start(fun p n H=>YQU _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as <- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:Yfq C root start(Ydb l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Ych C root start p k.
Proof.
intros Rt Rg E;refine(QRM.paid_quote_ok C _ _ _ _ root start(fun p n H=>YQU _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma records_loop_paid:Ych decode_rate root start(While records_test records_round)records_flat.
Proof.
refine(Ycu6 0 decode_rate 32 root start records_test records_round record_step(proj1 round_floors)ltac:(lia)
(YFS 0 root start records_round record_step(proj1 round_floors) (Yfu _ _ _ _(record_work F))) (proj1 Yatt)_).
intros s v r u _ M H _ _ E R;exact(YgPi F(dec_clock s)r u M H E R).
Qed.
Lemma grants_loop_paid:Ych decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(Ycu6 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia)
(YFS 0 root start grants_round grant_step(proj1(proj2 round_floors)) (Yfu _ _ _ _(grant_work F))) (proj1(proj2 Yatt))_).
intros s v r u _ M H _ _ E R;exact(Yf30 F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:Ych decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof. exact(loop_quote_ok decode_rate[]records_flat(Yh guestFn_decode_access_list)records_paid(While records_test records_round) (no_rate _ _ _) (or_introl eq_refl)records_loop_paid(proj1 quotes_checked)). Qed.
Lemma grants_ok:Ych decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:Ych decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:Yfq decode_rate root start(Ydb rlp_rates))by exact(Yaki _ _ _ _ _ _ _ _ _ access_decl(Yaki _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:YmF(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Ych decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(Ybi0 decode_rate _ _ _ root start(fun p n H=>YQU _ _ _ 0 list_env p n H)list_env(Yaki _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Ych decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid YbHK(Yaki _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl)
(YFS _ root start YbHK scan_known(proj2(proj2(proj2 round_floors))) (Yfu _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(Yf5X F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YUp(globals u)+400<=YUp(globals s) ->room u+400<=room s.
Proof.
intros(a & h & H & _ & U)(b & g & G & _ & V);unfold YUp;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(YD9 s h H U),(YD9 u g G V);lia.
Qed.
Lemma rounds_ok:Ych hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(Ycu6 decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Yatt))_).
intros s v r u _ M H _ _ E R.
destruct(Yip versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_ & Hu).
exact(grows_room s u H Hu(Ye3t(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Ych hashes_rate root start YRp hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YRp hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.

Print hashes_rate. Print hashes_flat.
End QdV6.

Module QceW.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaC Qat QaP QaL QaF QZ Qad Qtc Qaf QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak.
Import QdR Qgt Qsj Qcq QkP QaT Qcu Qpw Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QiB QcA QfE Qf9.
Import Qcm Qn0 Qab QaJ Qf1 QaW Qfw QaKY QaMI.
Import QgV Qb3 Qac QhD QbG Qib Qag Qaa Qau QdC QcB Qai QaN.
Import Qcx Qwr QCB QvA QpJ QhO QKW QJP QLF QD0.
Import QGn QMc QKm QJV Q7g Qaca Q91.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT QaH Qay Qtt QN QT QQ QJ Qaj QeI.
Import QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv.
Import Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ Qyp.
Import QLY QMU QM1 Qa1 QwN Qxn Qtk QhZ QcS QNf Qdn.
Import QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam.
Import QkM Qqt QkE QsZ QjV Qgi Qgl QrN Qqf QhM Qaq2 QI6.
Import Qml Qb6.
Import string.
Import QUo QLl Qdt QG3 QbP QpT QPo QsE Q5z Q6B QD7 QDk.
Import QDB QbEK QbBr QvI QoY QXL QmQ QaDZ.

Import Qu1 QnN QaX Qae QcL Qaw QiJ Qh4 QaRr QnC QaKr Qyy QAL Qa3C Qb0t.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qbvl Qbvg Qbmm Qaxk.
 

Import QdV6.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:Yjj YRp hashes_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & Facts).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
destruct(QdV5.hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(Ya65 _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in *;lia.
Qed.
End QceW.

Module Qbi6.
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

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QaQT.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee(n:funname):nat:=
if bool_decide(n=strlit "bswap64")then 3%nat else
if bool_decide(n=strlit "st_le32")then 1%nat else
if bool_decide(n=strlit "st_be32")then 1%nat else
if bool_decide(n=strlit "u256_from_word")then 1%nat else
if bool_decide(n=strlit "u256_is_zero")then 3%nat else
if bool_decide(n=strlit "u256_bit")then 1%nat else
if bool_decide(n=strlit "u256_add_carry")then 2%nat else
if bool_decide(n=strlit "u256_add")then 3%nat else
if bool_decide(n=strlit "u256_sub")then 9%nat else
if bool_decide(n=strlit "mul64x64")then 5%nat else
if bool_decide(n=strlit "u256_mul")then 6%nat else
if bool_decide(n=strlit "u256_mul_full")then 20%nat else
if bool_decide(n=strlit "u256_divmod")then 1%nat else
if bool_decide(n=strlit "u256_div")then 1%nat else
if bool_decide(n=strlit "u256_to_be32")then 1%nat else
if bool_decide(n=strlit "sha256_block")then 326%nat else
if bool_decide(n=strlit "sha256_pair")then 535%nat else
if bool_decide(n=strlit "keccak_f1600")then 1100%nat else
if bool_decide(n=strlit "htab_item")then 3%nat else
if bool_decide(n=strlit "fp_mul")then 98%nat else
if bool_decide(n=strlit "fp_sqr")then 65%nat else
if bool_decide(n=strlit "mod_half")then 2%nat else
if bool_decide(n=strlit "fn_mul")then 2%nat else
if bool_decide(n=strlit "ec_double")then 4%nat else
if bool_decide(n=strlit "ec_add_affine")then 5%nat else
if bool_decide(n=strlit "lst_push")then 1%nat else
if bool_decide(n=strlit "stack_pop")then 1%nat else
if bool_decide(n=strlit "rmd_f")then 6%nat else
if bool_decide(n=strlit "blake2_g")then 5%nat else
if bool_decide(n=strlit "p256_fp_mul")then 95%nat else
if bool_decide(n=strlit "p256_fp_sqr")then 51%nat else
if bool_decide(n=strlit "p256_ec_double")then 4%nat else
if bool_decide(n=strlit "p256_ec_add_affine")then 5%nat else
if bool_decide(n=strlit "fq_mul")then 175%nat else
if bool_decide(n=strlit "bls_fp_add_raw")then 3%nat else
if bool_decide(n=strlit "bls_fp_sub_raw")then 4%nat else
if bool_decide(n=strlit "bls_fp_add")then 2%nat else
if bool_decide(n=strlit "bls_fp_sub")then 4%nat else
if bool_decide(n=strlit "bls_fp_mul")then 108%nat else
if bool_decide(n=strlit "bls_fp_shr1")then 2%nat else
if bool_decide(n=strlit "bls_fp_half_can")then 4%nat else
if bool_decide(n=strlit "bls_fp_from_be48")then 8%nat else
if bool_decide(n=strlit "fp2_set_one")then 5%nat else
if bool_decide(n=strlit "fp2_add")then 6%nat else
if bool_decide(n=strlit "fp2_mul")then 5%nat else
if bool_decide(n=strlit "fp2_mul_xi")then 3%nat else
if bool_decide(n=strlit "fp2_scale")then 5%nat else
if bool_decide(n=strlit "fp6_sub")then 1%nat else
if bool_decide(n=strlit "g1_add")then 3%nat else
if bool_decide(n=strlit "withdrawal_rlp_len")then 7%nat else
O.
Fixpoint cticks(k:nat)(p:crepLang.prog a) :=
match k with O=>p | Datatypes.S j=>crepLang.Seq crepLang.Tick(cticks j p)end.
Definition billed(m:fmap funname(list N*crepLang.prog a)):=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,cticks(entry_fee name)p))m.
Definition charge(s:crepSem.state a F):=crepSem.set_code(billed(crepSem.code s))s.
Definition code_rel ctxt m :=crep_to_loopProof.code_rel ctxt(billed m).
Definition rels(s:crepSem.state a F) (t:loopSem.state a F)ctxt l:=
state_rel s t /\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l :rels s t ctxt l -> crepSem.clock s=clock t.
Proof. intros(S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->
FLOOKUP(billed m)f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval(charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p : crepLang.prog a) (s : crepSem.state a F)budget :=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck u,ck<=budget /\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(nc_res res,u) /\
state_rel s1 u /\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.


Definition atomic {a}(p:crepLang.prog a):Prop:=match p with
| crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False
| _=>True end.
Lemma atom_code {a F} p(s:crepSem.state a F)r u:atomic p ->
crepSem.evaluate(p,s)=(r,u) -> crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn[atomic];intros A E;try contradiction;
rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;
rewrite ?eval_charge;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn[charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as <- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation(p:crepLang.prog a)b : crep_block_ticks p=Some b ->
atomic p -> forall s:crepSem.state a F,simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct(Qbi8.source_block_simulation p b P(charge s)r(charge u)t ctx l
(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval : forall(s:crepSem.state a F) (e : crepLang.exp a)v t ctxt tmp l p le ntmp nl,
crepSem.eval s e = SOME v /\
state_rel s t /\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\
code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t) /\
compile_exp ctxt tmp l e = (p, (le, (ntmp,nl))) /\
vmax ctxt < tmp ->
exists ck st,evaluate(nested_seq p,set_clock(clock t + ck)t) = (NONE,st) /\
eval st le = SOME(wlab_wloc v) /\
state_rel s st /\ mem_rel(crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals st) /\
code_rel ctxt(crepSem.code s) (code st) /\
locals_rel ctxt nl(crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval(charge s)e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End Qbi6.

Module QbkK.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill(i:N) : nat :=
if i =? 84 then 3%nat else
if i =? 86 then 1%nat else
if i =? 88 then 1%nat else
if i =? 99 then 1%nat else
if i =? 102 then 3%nat else
if i =? 104 then 1%nat else
if i =? 115 then 2%nat else
if i =? 116 then 3%nat else
if i =? 117 then 9%nat else
if i =? 119 then 5%nat else
if i =? 120 then 6%nat else
if i =? 121 then 20%nat else
if i =? 129 then 1%nat else
if i =? 130 then 1%nat else
if i =? 147 then 1%nat else
if i =? 151 then 326%nat else
if i =? 154 then 535%nat else
if i =? 156 then 1100%nat else
if i =? 197 then 3%nat else
if i =? 206 then 98%nat else
if i =? 207 then 65%nat else
if i =? 211 then 2%nat else
if i =? 215 then 2%nat else
if i =? 223 then 4%nat else
if i =? 224 then 5%nat else
if i =? 437 then 1%nat else
if i =? 475 then 1%nat else
if i =? 627 then 6%nat else
if i =? 633 then 5%nat else
if i =? 645 then 95%nat else
if i =? 646 then 51%nat else
if i =? 650 then 4%nat else
if i =? 651 then 5%nat else
if i =? 661 then 175%nat else
if i =? 708 then 3%nat else
if i =? 709 then 4%nat else
if i =? 710 then 2%nat else
if i =? 711 then 4%nat else
if i =? 714 then 108%nat else
if i =? 718 then 2%nat else
if i =? 719 then 4%nat else
if i =? 725 then 8%nat else
if i =? 731 then 5%nat else
if i =? 734 then 6%nat else
if i =? 739 then 5%nat else
if i =? 741 then 3%nat else
if i =? 742 then 5%nat else
if i =? 750 then 1%nat else
if i =? 771 then 3%nat else
if i =? 844 then 7%nat else
O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p | S k=>Seq Tick(ticks k p)end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in(i,match p with Seq h b=>Seq h(ticks(bill i)b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted(p:list(N*prog 64)):=filter_skip(List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i(h p:prog 64) :
emitted[(i,Seq h(Seq Tick p))] = emitted[(i,Seq h p)].
Proof.
unfold emitted;cbn[List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct(flatten false h i _[] [])as[x[b m]].
destruct(flatten false p i m[] [])as[y[d k]].
cbn[filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i(h p:prog 64)n :
emitted[(i,Seq h(ticks n p))] = emitted[(i,Seq h p)].
Proof. induction n;[reflexivity|cbn[ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list(ds:list(N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as[|[i p]ds IH];[reflexivity|].
assert(Head:emitted[meter(i,p)]=emitted[(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in *;cbn[List.map filter_skip]in *.
destruct(prog_to_section(meter(i,p))), (prog_to_section(i,p)).
cbn[filter_skip]in *. rewrite IH. now inversion Head.
Qed.
Lemma erased : emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End QbkK.

Module QbRc.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
 
Section Segments.
Context {a:N}.
 
 
Definition esc:N:=3.
Definition C:N:=10.
Variable extra:option N->N.
Fixpoint fee(p:wordLang.prog a)(post:N):N:=
match p with
| wordLang.Seq l r=>fee l(fee r post)
| wordLang.If _ _ _ l r=>N.max(fee l post)(fee r post)
| wordLang.Loop _ b _=>N.max C post+1
| wordLang.Call None d _ _=>C+extra d-1
| wordLang.Call(Some(_,(_, (q,_))))d _ h=>extra d-1+N.max C(N.max(fee q post)(match h with None=>C|Some(_, (t,_))=>esc+fee t post end))
| wordLang.Tick=>post-1
| wordLang.Raise _ => C+1-esc
| wordLang.ShareInst _ _ _=>post+1
| wordLang.Break _|wordLang.Continue _|wordLang.Return _ _=>C
| _=>post end.
Fixpoint loops(p:wordLang.prog a):N:=
match p with
| wordLang.Seq l r|wordLang.If _ _ _ l r=>N.max(loops l)(loops r)
| wordLang.Loop _ b _=>N.max(fee b C) (loops b)
| wordLang.Call(Some(_,(_, (q,_))))_ _ h=>N.max(loops q)(match h with None=>0|Some(_, (t,_))=>loops t end)
| _=>0 end.
Fixpoint supported(p:wordLang.prog a) : bool :=
match p with
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q && match h with None=>true|Some(_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match Yaxv p with Some _=>true|None=>false end end.
End Segments.
Definition premium(d:option N):N:=match d with
| None=>4 | Some i=>if i=?304 then 4 else if(i=?165)||(i=?319)then 2 else
if(i=?300)||(i=?301)||(i=?303)||(i=?333)||(i=?599)then 3 else 1 end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t)in supported p && (fee premium p C <=? C+premium(Some(fst t))) && (loops premium p <=? C+1).

Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
End QbRc.

Module Qb7z.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition due(post:N) (r:option(wordSem.result a)):=match r with
| None=>post | Some(wordSem.Exception _ _)=>7
| Some(wordSem.Result _ _)|Some(wordSem.Break _)|Some(wordSem.Continue _)=>10
| _=>0 end.
Definition paid ac p s post:Prop:=
exists k,Ytx k ac(p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) ->
k+due post r+wordSem.clock u<=fee premium p post+wordSem.clock s.
Lemma seq_paid ac p q s post:
paid ac p s(fee premium q post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u post) ->
paid ac(wordLang.Seq p q)s post.
Proof.
intros(k & B & L)H.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- exists(YaD8 p s k(fun _=>0));split.
+ apply sequence_simulation;[exact B|intros ? X;congruence].
+ specialize(L _ _ eq_refl);unfold YaD8;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as <- <-.
cbn[fee];destruct z;cbn[due]in *;lia.
- destruct(H _ eq_refl)as(j & D & J).
exists(YaD8 p s k(fun _=>j));split.
+ apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as <-;exact D].
+ specialize(L _ _ eq_refl);unfold YaD8;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn[fee due]in *;lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s post -> paid ac q s post -> paid ac(wordLang.If cmp reg ri p q)s post.
Proof.
intros(k & B & L)(j & D & J).
exists(Ya2z cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold Ya2z;rewrite wordSem.evaluate_eqn in R;cbn[wordSem.evaluate_body]in R;cbn[fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as <- _;cbn[due];lia].
- specialize(L _ _ R);lia.
- specialize(J _ _ R);lia.
Qed.
End Credit.
End Qb7z.

Module QdV7.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Import Qb7z.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma call_path_credit post ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match YIn ret h r u with
| None=>v=u /\ due post z<=due C r
| Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct(wordSem.get_vars args s)as[xs|]; [|discriminate C0].
destruct(wordSem.bad_dest_args dest args); [injection parent as <- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[q ss]]|]; [|discriminate C0].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_ || _)%bool; [injection parent as <- _;contradiction|].
destruct(wordSem.cut_envs live(wordSem.locals s))as[envs|]; [|discriminate C0].
injection C0 as <- <-. rewrite(proj2(N.eqb_neq _ _)nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as[[loc vals|loc val| | | | | |]|];cbn[YIn];try(injection parent as <- <-;first[contradiction|split;reflexivity]).
+ destruct(_ || _)%bool; [injection parent as <- _;contradiction|].
destruct(wordSem.pop_env u)as[y|]; [|injection parent as <- _;contradiction].
destruct(bool_decide _); [exact parent|injection parent as <- _;contradiction].
+ destruct h as[[hv[handler[lab1 lab2]]]|]; [|injection parent as <- <-;split;reflexivity].
destruct(negb _); [injection parent as <- _;contradiction|].
destruct(bool_decide _); [exact parent|injection parent as <- _;contradiction].
- injection C0 as <- <-. destruct(bool_decide _); [|injection parent as <- _;contradiction].
rewrite(proj2(N.eqb_neq _ _)nz),body in parent.
destruct r as[[| | | | | | |]|];injection parent as <- <-;try contradiction;split;reflexivity.
Qed.

Lemma miss ret dest args h s z v post:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->due post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct(wordSem.get_vars args s);[|injection R as <- _;reflexivity].
destruct(wordSem.bad_dest_args dest args);[injection R as <- _;reflexivity|].
destruct(wordSem.find_code _ _ _)as[[ys[q ss]]|];[|injection R as <- _;reflexivity].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_ || _)%bool;[injection R as <- _;reflexivity|].
destruct(wordSem.cut_envs live(wordSem.locals s));[|injection R as <- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;reflexivity|discriminate].
- destruct(bool_decide _);[|injection R as <- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;reflexivity|discriminate].
Qed.
End Credit.
End QdV7.

Module Qdgc.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Import Qb7z.
Import QdV7.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma cont_fee post ret dest args h r u q y :
YIn ret h r u=Some(q,y) ->
premium dest+fee premium q post+C<=fee premium(wordLang.Call ret dest args h)post+1+due C r.
Proof.
unfold YIn. destruct ret as[[vs[live[k labels]]]|],r as[[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros[= <- _];cbn[fee due];unfold C;lia.
- destruct h as[[v[p lab]]|];[|discriminate];intros[= <- _];cbn[fee due];unfold C,esc;lia.
Qed.
Lemma paid_call ac ret dest args h s post:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
paid ac p x C /\ fee premium p C<=C+premium dest) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->YIn ret h r u=Some(q,y) ->paid ac q y post) ->
paid ac(wordLang.Call ret dest args h)s post.
Proof.
intros Body Next.
assert(Off:(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->
paid ac(wordLang.Call ret dest args h)s post).
{ intro A;exists(0+0);split.
- apply YaTF;destruct A;intros;congruence.
- intros z v D;rewrite(miss _ _ _ _ _ _ _ _ D A);pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));lia. }
destruct(N.eq_dec(wordSem.clock s)0)as[Z|NZ];[apply Off;auto|].
destruct(call_child ret dest args h s)as[[p x]|]eqn:X;[|apply Off;auto].
destruct(Body _ _ eq_refl NZ)as((k & K & L) & Fee).
pose proof(proj1(proj2(YauV _ _ _ _ _ _ _ X)))as T.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U;specialize(L _ _ eq_refl).
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[Bad|Ok].
{ exists 0;split.
- intros ? ? ? ? ? ? ? ? ? ? ? ? [run[good _]];congruence.
- intros ? ? E;rewrite D in E;injection E as <- <-;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));subst z;cbn[due];lia. }
pose proof(call_path_credit post _ _ _ _ _ _ _ _ _ _ _ X NZ U D Ok)as Path.
destruct(YIn ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ eq_refl NZ U Y)as(j & J & B).
exists(k+j);split.
+ apply YaTF.
* intros a1 a2 A _;rewrite X in A;injection A as <- <-;exact K.
* intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as <- <-;rewrite U in E;injection E as <- <-;rewrite Y in F0;injection F0 as <- <-;exact J.
+ intros ? ? E;rewrite D in E;injection E as <- <-.
specialize(B _ _ Path);pose proof(proj2(YbG2 _ _ _ _ _ _ Y)).
pose proof(cont_fee post ret dest args h r u q y Y);lia.
- exists(k+0);split.
+ apply YaTF.
* intros a1 a2 A _;rewrite X in A;injection A as <- <-;exact K.
* intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as <- <-;rewrite U in E;injection E as <- <-;congruence.
+ intros ? ? E;rewrite D in E;injection E as <- <-;destruct Path as[-> Le].
destruct ret as[[vs[live[pr labels]]]|];cbn[fee];lia.
Qed.
End Credit.
End Qdgc.

Module Qdgd.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Import Qb7z.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma basic_paid ac p b s post:Yaxv p=Some b ->paid ac p s post.
Proof.
intros P;destruct p;try discriminate P;
first[exists 0;split;[apply YdcE|]
|exists b;split;[apply Yc2B;exact P|]];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as <-;cbn[fee];unfold C,esc;wev E.
all: repeat match type of E with
| context[if ?d then _ else _]=>destruct d eqn:?
| context[match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as <- _;cbn[due];lia].
all:try solve[injection E as <- <-;cbn[due];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as <- <-;cbn[due];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
| context[if ?d then _ else _]=>destruct d eqn:?
| context[match ?v with _=>_ end]=>destruct v eqn:?
| context[wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
| context[wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
| context[wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
| context[wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as <- _;cbn[due];lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due];lia.
Qed.
End Credit.
End Qdgd.

Module Qdge.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Import Qb7z.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma loop_paid ac names p en s post:
fee premium p C<=11 ->
(forall x,wordSem.cut_state(names,LN)s=Some x ->paid ac p x C) ->
(forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac(wordLang.Loop names p en) (wordSem.dec_clock u)post) ->
paid ac(wordLang.Loop names p en)s post.
Proof.
intros P B H.
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X.
2:{ exists(Ybun names p s(fun _=>0)(fun _=>0));split.
- apply loop_step;intros;congruence.
- unfold Ybun;rewrite X;intros r t R;rewrite wev_loop,X in R;injection R as <- <-;cbn[due fee];ws_fields;lia. }
destruct(B x eq_refl)as(k & K & L).
pose proof(proj1(wcut_state_fields _ _ _ X))as Clock.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U.
specialize(L _ _ eq_refl).
assert(A:exists j,(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
Ytx j ac(wordLang.Loop names p en,wordSem.dec_clock u) /\
forall z v,wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u)=(z,v) ->
j+due post z+wordSem.clock v<=fee premium(wordLang.Loop names p en)post+wordSem.clock(wordSem.dec_clock u))).
{ destruct(wordSem.cont_loop r)eqn:R;[|exists 0;congruence].
destruct(N.eq_dec(wordSem.clock u)0)as[Z|NZ];[exists 0;intros;contradiction|].
destruct(H x r u eq_refl U R NZ)as(j & J);exists j;intros;exact J. }
destruct A as(j & J).
exists(Ybun names p s(fun _=>k)(fun _=>j));split.
- apply loop_step.
+ intros y Y;rewrite X in Y;injection Y as <-;exact K.
+ intros y q v Y V R Z;rewrite X in Y;injection Y as <-;rewrite U in V;injection V as <- <-;exact(proj1(J R Z)).
- unfold Ybun;rewrite X,U;intros z v V;rewrite wev_loop,X,U in V.
cbn[fee];unfold C in *.
destruct(wordSem.cont_loop r)eqn:R.
+ assert(Q:due 10 r=10)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
destruct(wordSem.clock u=?0)eqn:Z.
* injection V as <- <-;cbn[due];unfold wordSem.flush_state;ws_fields;lia.
* apply N.eqb_neq in Z;pose proof(proj2(J eq_refl Z)_ _ V)as M;cbn[fee]in M;unfold C,wordSem.dec_clock in M;ws_fields;lia.
+ destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
* apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W.
-- pose proof(proj1(wcut_state_fields _ _ _ W));injection V as <- <-;cbn[due]in *;lia.
-- injection V as <- <-;cbn[due]in *;ws_fields;lia.
* destruct r as[[| | | | | | |]|];try discriminate;injection V as <- <-;cbn[due]in *;lia.
Qed.
End Credit.
End Qdge.

Module QcAN.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Import Qb7z.
Import Qdgc Qdgd Qdge.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition valid(code:num_map(N*wordLang.prog a)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true /\ fee premium q C<=C+premium(Some i) /\ loops premium q<=11.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported Yaxv]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];try discriminate.
all:try apply Bool.andb_true_iff in B as[L R];repeat split;try discriminate;first[apply IH;assumption|exact Logic.I].
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply IH;exact B.
Qed.
Lemma stable p s r u:valid(wordSem.code s) ->supported p=true ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros tab P Run;symmetry;eapply no_install_evaluate_const_code;split;[exact Run|].
split;[apply support_no_install;exact P|].
intros i n q L;apply support_no_install;exact(proj1(tab i n q L)).
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as <-;reflexivity. Qed.
Lemma child_credit ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ premium(Some idx)<=premium dest.
Proof.
intros C. destruct(YauV _ _ _ _ _ _ _ C)as(_ & _ & i & n & L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _ =? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+ destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m;split; [exact E|lia].
+ injection C as <- _. exists d,m;split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. repeat match goal with |-context[if ?test then _ else _]=>destruct test end;lia.
Qed.


Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->loops premium(wordLang.Call ret dest args h)<=11 ->
YIn ret h r u=Some(q,y) ->supported q=true /\ loops premium q<=11.
Proof.
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler lab]]|],r as[[| | | | | | |]|];
cbn[YIn supported loops];try solve[intros;discriminate].
all:repeat match goal with |-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u)end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];injection E as <- _;split;first[assumption|lia].
Qed.
End Credit.
End QcAN.

Module QceX.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import QbRc.
Import Qb7z.
Import Qdgc Qdgd Qdge.
Import QcAN.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Theorem word_credit ac cap:forall p s post,
wordSem.clock s<=cap -> valid(wordSem.code s) ->supported p=true ->loops premium p<=11 ->paid ac p s post.
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st post Lim Tab Supp Loop;
try solve[eapply basic_paid;reflexivity|discriminate Supp].
- apply paid_call.
+ intros q x Call NZ;destruct(YauV _ _ _ _ _ _ _ Call)as(E & T & _).
destruct(child_credit _ _ _ _ _ _ _ Call)as(i & n & Look & Le).
destruct(Tab _ _ _ Look)as(Q & Price & Cy).
split;[apply(lower(wordSem.clock x));try lia;try assumption;now rewrite E|lia].
+ intros b x r u q y Call NZ Run Follow.
destruct(YauV _ _ _ _ _ _ _ Call)as(E & T & i & n & Look).
destruct(continuation _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(YbG2 _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(lower(wordSem.clock y));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U(proj1(Tab _ _ _ Look))Run).
- cbn[supported loops]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B].
apply seq_paid;[apply IHp1;try assumption;lia|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;try assumption;try lia;now rewrite(stable _ _ _ _ Tab A E).
- cbn[supported loops]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B].
apply if_paid;[apply IHp1|apply IHp2];try assumption;lia.
- cbn[supported loops]in Supp,Loop;apply loop_paid;[lia| |].
+ intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+ intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(lower(wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(valid(wordSem.code u));now rewrite(stable _ _ _ _ T Supp E).
Qed.
End Credit.

Theorem YjSd:valid(fromAList WordPipeline.optimized).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff,!N.leb_le in H;unfold C in *;change(10+1)with 11 in H;tauto.
Qed.
End QceX.

Module QceY.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import QceX QcAN QbRc Qb7z.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ac start(s : wordSem.state a(N * c)ffi_t)k res s1(t : stackSem.state a c ffi_t)lens,
valid(wordSem.code s) -> premium(Some start)=1 ->
wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck(t1 : stackSem.state a c ffi_t)res1,
ck<=wordSem.clock s+10 /\
evaluate(Call NONE(inl start)NONE,set_clock(clock t + ck)t) = (res1,t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME(Halt(Word(n2w 2))) /\
isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\
the(wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero(Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct(word_credit ac(wordSem.clock s) (wordLang.Call None(Some start) [0]None)s 10(N.le_refl _)price eq_refl(N.le_0_l _))as(b & B & L).
specialize(L _ _ Hev). cbn[fee]in L. rewrite zero in L. unfold C in L.
assert(Bound:b<=wordSem.clock s+10)by lia.
destruct(B k 0 0 res s1 t Nil(LENGTH(bitmaps t))Nil
(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck,t1,res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res = res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];
first[exact HR
| exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR))
| destruct HR as(l0 & l & HR0 & _);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End QceY.

Module QcRD.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import QbkK.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped(x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb(bill(fst x))O end.
Lemma map_meter(f:N*prog a -> N*prog a)ds:
(forall x,shaped x=true -> meter(f x)=f(meter x)) ->
forallb shaped ds=true -> map meter(map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as[|x ds IH];[reflexivity|].
cbn[map forallb];rewrite Bool.andb_true_iff;intros(X & Y);now rewrite C,IH.
Qed.
Lemma on_body(f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks(bill i)p))) ->
forall x,shaped x=true -> meter(f x)=f(meter x).
Proof.
intros I C[i p]H.
destruct(bill i)eqn:B.
- pose proof(I i p)as E. destruct(f(i,p))as[j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f(p:prog a)n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter(stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter(stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k(p:prog a)n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter(map(stack_remove.prog_comp j off k)ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next(p:prog a)n k:stack_alloc.next_lab(ticks n p)k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k(p:prog a)n:
stack_alloc.comp i k(ticks n p)=let '(q,l):=stack_alloc.comp i k p in(ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter(map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End QcRD.

Module Qb7A.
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

Definition receives(d:N):bool:=List.existsb(N.eqb d) [128;256;306;308;146;661;714;786].
Section Growth.
Context {a:N} (sizes:spt N).
Definition YfSz(bonus:bool) (x y:prog a):bool:=
match dest_case x y with
|None=>true
|Some(k,d)=>match lookup d sizes with
|None=>false
|Some l=>(l<=?k)||(bonus && receives d)
end end.
Fixpoint legal(bonus:bool) (p:prog a):bool:=
match p with
|Seq x y=>YfSz bonus x y && (legal bonus x && legal bonus y)
|If _ _ _ l r=>legal bonus l && legal bonus r
|Loop b=>legal bonus b
|Call(Some(q,_))_ h=>legal bonus q && match h with Some(t,_)=>legal bonus t|None=>true end
|Install _ _ _ _ _=>false
| _=>true end.
Definition Ybo1(d:N)(p:prog a):bool:=
(match p with Seq(StackAlloc n)_=>match lookup d sizes with Some k=>n=?k|None=>false end|_=>true end)
&& legal true p && (if receives d then legal false p else true).
Context {c F:Type}.
Definition valid(s:state a c F):Prop:=
(forall d p,lookup d(code s)=Some p ->Ybo1 d p=true) /\
(forall i,fst(snd(compile_oracle s i))=[]).
Lemma YbSc p(s:state a c F)r t:evaluate(p,s)=(r,t) -> valid s ->valid t.
Proof.
intros E(V & O);destruct(evaluate_code_bitmaps p s r t E)as(k & Eo & Ec & _).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab & M & L)]; [exact(V n q L)|].
apply in_map_iff in M as(x & <- & Hx);apply In_GENLIST_iff in Hx as(i & Hi & ->).
rewrite sptree.lookup_fromAList in L;apply ALOOKUP_In in L.
change(List.In(n,q) (fst(snd(compile_oracle s i))))in L;rewrite O in L;contradiction.
- intros i;rewrite Eo;apply O.
Qed.
Lemma Ybgw(s:state a c F)d p:valid s -> lookup d(code s)=Some p ->legal true p=true.
Proof. intros(V & _)E;specialize(V _ _ E);unfold Ybo1 in V;rewrite !Bool.andb_true_iff in V;tauto. Qed.
Lemma known_call(s:state a c F)d p:valid s -> find_code d(regs s)(code s)=Some p ->legal true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(Ybgw s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(Ybgw s _ _ V)|discriminate].
Qed.
End Growth.
End Qb7A.

Module QbFd.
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

Import QbkK QcRD Qb7A.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb(fun t=>Ybo1 idx(fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a))t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t(p:prog a)n:comp t(ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter(stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body(fun '(n,b)=>(n,comp_top(collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite <-RawCalls.rawCalls_eq;symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End QbFd.

Module QbRd.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill(i:N) : nat :=
if i =? 151 then 25%nat else if i =? 154 then 43%nat else if i =? 661 then 8%nat else O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p | S k=>Seq Tick(ticks k p)end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in(i,match p with Seq h b=>Seq h(ticks(bill i)b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted(p:list(N*prog 64)):=filter_skip(List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i(h p:prog 64) :
emitted[(i,Seq h(Seq Tick p))] = emitted[(i,Seq h p)].
Proof.
unfold emitted;cbn[List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct(flatten false h i _[] [])as[x[b m]].
destruct(flatten false p i m[] [])as[y[d k]].
cbn[filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i(h p:prog 64)n :
emitted[(i,Seq h(ticks n p))] = emitted[(i,Seq h p)].
Proof. induction n;[reflexivity|cbn[ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list(ds:list(N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as[|[i p]ds IH];[reflexivity|].
assert(Head:emitted[meter(i,p)]=emitted[(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in *;cbn[List.map filter_skip]in *.
destruct(prog_to_section(meter(i,p))), (prog_to_section(i,p)).
cbn[filter_skip]in *. rewrite IH. now inversion Head.
Qed.
Lemma erased : emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End QbRd.

Module Qdgf.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import QbRd.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped(x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb(bill(fst x))O end.
Lemma map_meter(f:N*prog a -> N*prog a)ds:
(forall x,shaped x=true -> meter(f x)=f(meter x)) ->
forallb shaped ds=true -> map meter(map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as[|x ds IH];[reflexivity|].
cbn[map forallb];rewrite Bool.andb_true_iff;intros(X & Y);now rewrite C,IH.
Qed.
Lemma on_body(f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks(bill i)p))) ->
forall x,shaped x=true -> meter(f x)=f(meter x).
Proof.
intros I C[i p]H.
destruct(bill i)eqn:B.
- pose proof(I i p)as E. destruct(f(i,p))as[j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f(p:prog a)n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter(stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter(stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k(p:prog a)n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter(map(stack_remove.prog_comp j off k)ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next(p:prog a)n k:stack_alloc.next_lab(ticks n p)k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k(p:prog a)n:
stack_alloc.comp i k(ticks n p)=let '(q,l):=stack_alloc.comp i k p in(ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter(map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End Qdgf.

Module Qbyn.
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

Import QbRd Qdgf Qb7A.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb(fun t=>Ybo1 idx(fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a))t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t(p:prog a)n:comp t(ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter(stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body(fun '(n,b)=>(n,comp_top(collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite <-RawCalls.rawCalls_eq;symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End Qbyn.

Module Qbyo.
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



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import Qcpc Qcpd Qcpe.


Import QaNJ QbRd Qdgf Qbyn Qb1g.

Definition allocated:=List.map meter StackAllocation.allocated.
Definition measured_removed:=List.map meter StackRemoval.removed.
Lemma YhC0 : List.forallb shaped RawCalls.rawCalls=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhCZ : List.forallb shaped StackAllocation.allocated=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhC1 : List.forallb shaped StackRemoval.removed=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile(backend.data_conf baselineBackendConfig)raw=allocated.
Proof.
unfold raw,allocated;rewrite <-StackAllocation.allocated_eq.
unfold stack_alloc.compile;rewrite List.map_app,alloc_meter by exact YhC0;reflexivity.
Qed.
Lemma removed_eq:stack_remove.compile false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof.
unfold allocated,measured_removed;rewrite <-StackRemoval.removed_eq.
unfold stack_remove.compile;rewrite List.map_app,remove_meter by exact YhCZ;reflexivity.
Qed.
Lemma renamed_eq:stack_names.compile YM4 measured_removed=metered.
Proof.
unfold measured_removed,metered;rewrite <-StackNames.renamed_eq,rename_meter by exact YhC1;reflexivity.
Qed.
Lemma reachable_metered : YcyH 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F)oracle rename_oracle bm space fuel r u :
let removed := stack_namesProof.make_init YM4(fromAList measured_removed)rename_oracle s in
let before := make_init_any YGt YBK bm space oracle false(asm.addr_offset ac)YxY(fromAList allocated)removed in
discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location oracle allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList metered ->
compile_oracle s=(I ## (stack_names.compile YM4 ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None(inl bvl_to_bvi.InitGlobals_location)None,set_clock fuel before)=(r,u) -> r<>Some Error ->
exists v,evaluate(Call None(inl 0)None,set_clock(fuel+1)s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct(YeZN 6 YGt YBK bm space YxY bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac)allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate)empty run ok)
as(v & exec & trace).
rewrite <-renamed_eq in code_ok.
destruct(YeKL YM4 measured_removed rename_oracle s 0(fuel+1)r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec)as(w & named & events).
exists w;split; [exact named|now rewrite events].
Qed.
End Qbyo.

Module Qa2z.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qbqy QaNI.



Import FrontendWords.
Import QaZx Qboy.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qbas QbvB.



Import Qbyq Qbyr.

Import stackSem.
Import QbBQ QbBR QbvC ExactAllocation.

Import QbFg QaNJ QbFh AllocationInit QbFi.



Import QaUh QbII.



Import Qbjd.
 
Import Qbs8 QceX QceY.

Import QbRd Qbyn Qbyo QbRc QcAN.
Import sptree.
Fixpoint wticks(n:nat)(p:wordLang.prog 64) :=
match n with Datatypes.O=>p|Datatypes.S m=>wordLang.Seq wordLang.Tick(wticks m p)end.
Definition wmeter(x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in(i,(k,wticks(bill i)p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.


Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f))Qbyn.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList Qbyn.raw ->
(forall i,fst(snd(stackSem.compile_oracle s i))=[]) -> YaVu s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with(x:=(idx,p))in approved; [exact approved|exact L].
- intros i k p H;rewrite oracle in H;discriminate.
Qed.

Definition guest_raw_input {c F} co(s:stackSem.state 64 c F) :=
stack_allocProof.make_init YRX(fromAList ds)co s.
End Qa2z.

Module QaZv.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qbqy QaNI.



Import FrontendWords.
Import QaZx Qboy.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qbas QbvB.



Import Qbyq Qbyr.

Import stackSem.
Import QbBQ QbBR QbvC ExactAllocation.

Import QbFg QaNJ QbFh AllocationInit QbFi.



Import QaUh QbII.



Import Qbjd.
 
Import Qbs8 QceX QceY.

Import QbkK QbFd QbRc QcAN.
Import sptree.

Definition wticks:=Qa2z.wticks.
Definition wmeter(x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in(i,(k,wticks(bill i)p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.
End QaZv.

Module QcoQ.
Import Base.
Import list.

Import QbkK QaZv.

Open Scope N_scope.
Fixpoint lticks(k:nat)(p:loopLang.prog 64):=match k with
| O=>p | S j=>loopLang.Seq loopLang.Tick(lticks j p)end.
Definition lmeter(x:N*(list N*loopLang.prog 64)) :=
let '(i,(k,p)):=x in(i,(k,lticks(bill i)p)).
Definition YcXL:=List.map lmeter FrontendLoops.loops.
Definition YavU:=List.map wmeter FrontendWords.words.
Lemma vars k p l:loopLang.acc_vars(lticks k p)l=loopLang.acc_vars p l.
Proof. induction k;auto. Qed.
Lemma comp_ticks k i args p:loop_to_word.comp_func i args(lticks k p)=
Qa2z.wticks k(loop_to_word.comp_func i args p).
Proof.
unfold loop_to_word.comp_func;rewrite vars.
induction k;[reflexivity|].
cbn[lticks Qa2z.wticks loop_to_word.comp]. rewrite <-IHk.
destruct(loop_to_word.comp _ _ _);reflexivity.
Qed.
Lemma Ydw3:loop_to_word.compile YcXL=YavU.
Proof.
unfold YcXL,YavU;rewrite <-FrontendWords.words_eq.
generalize FrontendLoops.loops. induction l as[|[i[args p]]l IH];[reflexivity|].
unfold loop_to_word.compile,loop_to_word.compile_prog in *.
cbn[List.map lmeter wmeter MAP];rewrite comp_ticks,IH;reflexivity.
Qed.
End QcoQ.

Module QceZ.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6.
Import QcoQ.


Definition YboT:=List.map(fun '(f,(ns,p))=>(f,(ns,cticks(entry_fee f)p)))FrontendCrep.crep.
Definition YbVL:=crep_to_loop.compile_prog(ISA riscv_config)YboT.
Lemma YhYX:loop_to_word.compile YbVL=YavU.
Proof. vm_compute;reflexivity. Qed.
End QceZ.

Module QcAO.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6.
Import QcoQ.


Import QceZ.
Lemma YfBI:code_rel2 Ybfo(alist_to_fmap YboT) (fromAList YbVL).
Proof.
assert(F:make_funcs FrontendCrep.crep=make_funcs YboT).
{ unfold make_funcs,YboT;generalize FrontendCrep.crep;intro l.
rewrite !LENGTH_length,length_map.
set(ch:=fun x:funname*(list N*crepLang.prog 64)=>let '(f,(ns,p)):=x in(f,(ns,cticks(entry_fee f)p))).
assert(N:MAP FST(List.map ch l)=MAP FST l)by(subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn[MAP List.map FST];f_equal;assumption]).
assert(L:MAP(fun x=>LENGTH(FST(SND x))) (List.map ch l)=MAP(fun x=>LENGTH(FST(SND x)))l)by(clear N;subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn[MAP List.map FST SND];f_equal;assumption]).
rewrite N,L;reflexivity. }
unfold Ybfo;rewrite F.
apply(mk_ctxt_code_imp_code_rel2 _ _(strlit "main") (match ALOOKUP YboT(strlit "main")with Some(_,p)=>p|_=>crepLang.Skip end)).
split;vm_compute;reflexivity.
Qed.
End QcAO.

Module Qdgg.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import QbRr QbRs QbgJ Qc6a.
Section Entry.
Context {a : N} {B C Ffi : Type}.
Theorem weighted_aligned_entry(cost:work a->N) : forall(mc_conf : machine_config a B C) (code : list(sec a))
(coracle : N -> config * list(sec a)) (c c' : config) (asm_conf : asm_config a)bytes(ms : B)
cbspace(t : asm_state a)m dm sdm i(ffi : ffi_state Ffi),
mc_conf_ok mc_conf /\
(no_share_mem_inst code ->
compiler_oracle_ok coracle c'.(labels) (LENGTH bytes)asm_conf mc_conf.(ffi_names)) /\
good_code(asmProps.config mc_conf.(target)) (@LN(spt N))code /\
asm_conf = asmProps.config mc_conf.(target) /\
c.(labels) = LN /\ c.(pos) = 0 /\
lab_to_target.compile asm_conf c code = SOME(bytes,c') /\
c'.(lab_to_target.ffi_names) = SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm /\
MAP(fun rec => w2n(get_pc mc_conf.(target)ms) + entry_pc rec)c'.(shmem_extra) =
DROP i(MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =
ZIP(GENLIST(fun index => index + i) (LENGTH c'.(shmem_extra)),
MAP(fun rec => (nbytes rec, (Addr(addr_reg rec) (n2w(addr_off rec)),
(reg rec, (n2w(exit_pc rec) + get_pc mc_conf.(target)ms)%w))))c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) = SOME i /\
cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword a /\
(forall ffis,c.(lab_to_target.ffi_names) = SOME ffis ->
EVERY(fun x => ⌜exists s,x = ExtCall s⌝)ffis) ->
forall extra,filter_skip extra=filter_skip code -> forall ticks out u,
let original := make_init mc_conf ffi t m dm sdm ms extra(lab_to_target.compile asm_conf)
(get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace coracle in
labSem.evaluate(labSem.set_clock ticks(align_dm(align_sdm original)))=(Halt out,u) ->
exists layout labs,
remove_labels(init_clock c)asm_conf 0 LN(TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered := make_init mc_conf ffi t m dm sdm ms(filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle)in
state_rel(mc_conf,(layout,(labs,get_pc mc_conf.(target)ms)))filtered t ms /\ oracle_tie mc_conf ms filtered /\
exists v,labSem.evaluate(labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u /\
YHc cost(labSem.set_clock ticks filtered)<=YHc cost(labSem.set_clock ticks(align_dm(align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre extra Erased ticks out u orig run.
destruct(YgGx mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)
as(layout & labs & check & machine & tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof(proj1(proj1 pre))as dim. pose proof run as whole.
change(labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u))in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct(labSem.evaluate(labSem.set_clock ticks orig))as[r v]eqn:E.
injection run as -> <-.
change(labSem.ffi(align_dm(align_sdm v)))with(labSem.ffi v).
match goal with |- exists w,labSem.evaluate(labSem.set_clock ticks ?f)=_ /\ _ =>
assert(Rel:lab_filterProof.state_rel f orig)end.
{ split;[exists(compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro;try reflexivity. all: cbn[orig make_init labSem.pc];rewrite ?lab_filterProof.adjust_pc_0, ?Erased;try reflexivity;rewrite <-Erased;reflexivity. }
destruct(YfXT _ _ _ _ _ Rel E)as(w & halt & trace). exists w. split;[exact halt|]. split;[exact trace|].
change(labSem.set_clock ticks(align_dm(align_sdm orig)))with(align_dm(align_sdm(labSem.set_clock ticks orig))).
rewrite(YgfX cost(labSem.set_clock ticks orig)dim).
exact(YfXU cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.

End Entry.
End Qdgg.

Module QcRE.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QbRd.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked : labels_ok measured_sections.
Proof. split;vm_compute;reflexivity. Qed.
Lemma guest_calling_convention :
EVERY(fun p => call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute;reflexivity. Qed.
Lemma guest_entry_pc : loc_to_pc 0 0 measured_sections = Some 0.
Proof. vm_compute;reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F)co save regs0 :
labSem.code s=measured_sections ->
ptr_reg s=10 -> len_reg s=11 -> ptr2_reg s=12 -> len2_reg s=13 -> link_reg s=1 ->
~failed s -> (forall i,FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in(cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save -> io_regs s n i k=None) ->
(forall k n,k IN save -> cc_regs s n k=None) ->
(forall x,x IN mem_domain s -> w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s -> w2n x MOD 8=0) ->
state_rel(make_init(fromAList metered)co regs0 save s)s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H;rewrite lookup_fromAList in H. split.
+ rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map,Forall_forall in A. exact(A _(ALOOKUP_In _ _ _ H)).
+ rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with |- _ /\ _ => split end;try assumption;try(rewrite link,len;discriminate);try(rewrite link,ptr;discriminate);
try(rewrite link,len2;discriminate);try(rewrite link,ptr2;discriminate).
+ intros i. destruct(co i)as[cfg[ps bs]]eqn:E. specialize(empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+ rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+ rewrite cod;exact(proj1(labels_ok_imp _ guest_labels_checked)).
+ unfold good_dimindex;vm_compute;auto.
Qed.
End QcRE.

Module Qb05.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import QbRr QbRs.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbRq.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaQi QaUX QbmH Qcfv QnM.
Import LabPrice Qbys QbMC Qcfu QbRp QaVO.
Local Opaque YPf Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QbDI QbgJ Qb4u QcK2 Qdgg QcRE QbRd.
Definition guest_lab_start input ms :=
align_dm(align_sdm(make_init(machineConfig baselineSubmission) (sourceFfi input)bootstrapEndpoint
(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain ms measured_sections(lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w 3788(fun _=>(YPf,[])))).

Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite <- Sections.sections_eq. exact erased. Qed.


 
Theorem weighted_run_halts cost input ms ticks out u : YbZ7 cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->
YbKr input ms(YHc cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast & mem & ptr & dm & sdm & Hp & Hgis & Hshared & A2 & A4 & Ab & le & room & disj & B0 & B1 & B2 & B3 & B4 & bits & names & meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok & mmio & size).
destruct Yd1O as(_ & F & Sh).
assert(pos:lab_to_target.pos YPf=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaFy(filter_skip Sections.sections)nativeCode YPf Ycol)as P.
change(lab_to_target.pos YaFy)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YPf,[])) (labels YPf) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YPf,[]))
YaFy YPf ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact Yew2|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact Ycol|];split;[exact F|];
split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact Yew3|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
measured_sections filtered_same ticks out u run)as(layout & labs & check & machine & tie & v & halt & trace & light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _ => set(st:=s)in *;set(p:=pc)in *;set(aa:=a)in * end.
pose proof(Yehc cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine))
(Yew1 cost layout labs checked check))as covered.
destruct(YfiA cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt
ltac:(discriminate)mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps & ms' & B & done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qb05.

Module QcAP.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D QbRd QcRE Qb05.
Local Opaque metered measured_sections.
Definition named_start input ms :=
stack_to_labProof.make_init(fromAList metered)stack_oracle(MAP(stack_names.find_name YM4) [2;3;4])YacW(guest_lab_start input ms).
Lemma named_start_related input ms : stack_to_labProof.state_rel(named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed;try reflexivity;try discriminate.
- change(~(1 IN YacW)). unfold YacW;rewrite <-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
Qed.
Lemma named_entry_location input ms : loc_to_pc 0 0(labSem.code(guest_lab_start input ms))=Some(pc(guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End QcAP.

Module Qdgh.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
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
Import Qa3K Qb05.
Theorem guest_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.memory_assumption YM4 bitmaps 0(guest_lab_start input ms).
Proof.
intros R. destruct bootstrap_endpoint_heap_registers as(_ & H11 & H12 & H13).
destruct R as(_ & Hpc & _). rewrite bootstrap_endpoint_pc in Hpc.
exists(n2w sourceBase),(n2w stackStart),(n2w ramEnd),(n2w(initDataRam+24)).
split;[change(Word(asmSem.regs bootstrapEndpoint 11)=Word(n2w sourceBase));rewrite H11;reflexivity|].
split;[change(Word(asmSem.regs bootstrapEndpoint 12)=Word(n2w stackStart));rewrite H12;reflexivity|].
split;[change(Word(asmSem.regs bootstrapEndpoint 13)=Word(n2w ramEnd));rewrite H13;reflexivity|].
change(labSem.mem(guest_lab_start input ms))with(packedWordMemory installedMemory).
split;[exact(installed_source_header_word 0 ltac:(lia))|].
split;[rewrite baseline_bitmap_end_address;exact(installed_source_header_word 1 ltac:(lia))|].
split;[rewrite(proj1(proj2 original_literal_sizes));exact(installed_source_header_word 2 ltac:(lia))|].
change(wordSem.position(labSem.code_buffer(guest_lab_start input ms)))with(get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w.
change(wordSem.space_left(labSem.code_buffer(guest_lab_start input ms)))with 3788.
rewrite Hpc,(proj1 original_literal_sizes).
split;[exact(installed_source_header_word 3 ltac:(lia))|].
split;[exact(installed_source_header_word 4 ltac:(lia))|].
split;[reflexivity|]. do 5(split;[vm_compute;reflexivity|]).
change(labSem.mem_domain(guest_lab_start input ms))with(baselineDataDomain INTER(fun w=>byte_aligned w)).
replace(baselineDataDomain INTER(fun w=>byte_aligned w))with
(((fun w:word 64=>byte_aligned w)INTER baselineBitmapByteDomain)UNION(baselineHeapStackDomain INTER(fun w=>byte_aligned w))).
2: { exact(rearrange baselineHeapStackDomain baselineBitmapByteDomain byte_aligned). }
apply pan_to_targetProof.STAR_same_memory;[apply baseline_bitmap_installed_separation|exact Yf42|].
apply YgOn,baseline_bitmap_heap_stack_disjoint.
Qed.
End Qdgh.

Module Qbox.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QbRd Qb05 QcAP Qbyn Qa2z Qbyo.
Local Opaque metered ds measured_removed allocated.
Lemma checked_guest_stack : stack_to_labProof.good_code YxY ds.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms :=
stack_namesProof.make_init YM4(fromAList measured_removed)stack_oracle(named_start input ms).
Lemma named_discharge input ms :
stack_removeProof.discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location stack_oracle allocated(removed_start input ms).
Proof.
pose proof(stack_to_labProof.initialization_discharge YM4(backend.data_conf baselineBackendConfig)false(asm.addr_offset ac)
YGt YBK YxY bvl_to_bvi.InitGlobals_location ds stack_oracle
(fromAList metered)stack_oracle YacW(guest_lab_start input ms)checked_guest_stack)as D.
assert(saved : EVERY(fun r=>@bool_decide(stack_names.find_name YM4(r+YxY-2)IN YacW) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as[<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize(D ltac:(intros;repeat split;reflexivity)ltac:(vm_compute;discriminate)ltac:(vm_compute;discriminate)riscv_names_bijective saved).
rewrite Qbyn.raw_eq,Qbyo.allocated_eq in D.
unfold removed_start,named_start. rewrite <-Qbyo.removed_eq. exact D.
Qed.

Import Qdgh.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these(removed_start input ms)bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact(guest_memory_setup input ms R)].
Qed.

Definition allocated_start input ms :=
stack_removeProof.make_init_any YGt YBK bitmaps 0 stack_oracle false(asm.addr_offset ac)
YxY(fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms := guest_raw_input stack_oracle(allocated_start input ms).
Definition word_oracle(_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) :=
((LENGTH bitmaps,YPf),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.full_make_init(backend.stack_conf baselineBackendConfig)YRX YBK
YxY(asm.addr_offset ac)bitmaps ds(guest_lab_start input ms)YacW 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold YRX. rewrite Qbyn.raw_eq,Qbyo.allocated_eq.
change(stack_to_lab.jump(backend.stack_conf baselineBackendConfig))with false.
fold YGt.
fold YBK YxY.

assert(cd:stack_remove.compile false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location allocated=measured_removed)by exact Qbyo.removed_eq.
rewrite cd.
fold YM4. rewrite Qbyo.renamed_eq.

change(stack_removeProof.make_init_opt YGt YBK bitmaps 0 stack_oracle false(asm.addr_offset ac)
YxY(fromAList allocated) (removed_start input ms)=Some v)in opt.
match goal with |- (stack_allocProof.make_init _ _ _(stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _(stack_namesProof.make_init _ _ ?o2(stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) = _ =>
change o1 with stack_oracle;change o2 with stack_oracle;change o3 with stack_oracle;
assert(E:rs=MAP(stack_names.find_name YM4) [2;3;4])by(vm_compute;reflexivity);try rewrite E
end.
fold(named_start input ms). fold(removed_start input ms).

refine(f_equal(fun x => (compiled_stack_start input ms,x))_). change(stack_removeProof.make_init_opt YGt YBK bitmaps 0 stack_oracle false(asm.addr_offset ac)YxY(fromAList allocated) (removed_start input ms)=Some(allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
comp_semantics.init_state_ok ac CompilerConfig.regs(compiled_stack_start input ms)word_oracle.
Proof.
intro R. eapply(stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps(List.tl bitmaps)word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact(concrete_full_init input ms R)].
Qed.
End Qbox.

Module QcAQ.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qb05 QcAP Qbox.
Lemma installed_read_pointers input ms :
stack_removeProof.read_pointers(removed_start input ms) = (n2w sourceBase,(n2w stackStart,n2w ramEnd)).
Proof.
assert(reg: forall r,In r[2;3;4] -> FLOOKUP(stackSem.regs(removed_start input ms))r =
Some(labSem.read_reg(stack_names.find_name YM4 r) (guest_lab_start input ms))).
{ intros r H. apply stack_to_labProof.initial_renamed_regs; [apply riscv_names_bijective|exact H]. }
unfold stack_removeProof.read_pointers;rewrite(reg 2),(reg 3),(reg 4)by(simpl;auto).
destruct bootstrap_endpoint_heap_registers as(_ & A & B & C).
change((asmSem.regs bootstrapEndpoint 11,(asmSem.regs bootstrapEndpoint 12,asmSem.regs bootstrapEndpoint 13)) = (n2w sourceBase,(n2w stackStart,n2w ramEnd))).
rewrite A,B,C;reflexivity.
Qed.
Lemma opt_init_limits {a c F} gen mh bm dsp co jump off k cd(s t:stackSem.state a c F) :
stack_removeProof.make_init_opt gen mh bm dsp co jump off k cd s=Some t ->
stack_removeProof.stack_heap_limit_ok t(stack_removeProof.get_stack_heap_limit mh(stack_removeProof.read_pointers s)).
Proof.
unfold stack_removeProof.make_init_opt.
destruct(evaluate _)as[[r|]u];[discriminate|].
destruct(classical_dec _)as[H|H];[|discriminate].
intro E;injection E as <-.
destruct H as(curr & other & bp & len & H).
do 17 destruct H as[_ H];exact(proj1 H).
Qed.
Lemma installed_limits input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stack_removeProof.stack_heap_limit_ok(allocated_start input ms) (2097104,1944059904).
Proof.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v & opt & _).
pose proof(opt_init_limits _ _ _ _ _ _ _ _ _ _ _ opt)as H.
rewrite installed_read_pointers in H.
assert(E:stack_removeProof.get_stack_heap_limit YBK((n2w sourceBase:word 64),(n2w stackStart,n2w ramEnd))=(2097104,1944059904))by(vm_compute;reflexivity).
rewrite E in H.
unfold allocated_start,stack_removeProof.make_init_any;rewrite opt;exact H.
Qed.
End QcAQ.

Module QdV8.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.



Import QbRd Qa2z Qbyn.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY(fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)measured_words.
Proof. vm_compute;reflexivity. Qed.
End QdV8.

Module Qdgi.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import Qbyn Qa2z Qbox QdV8.
Definition compiled_word_start input ms :=
comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList measured_words)word_oracle.
Local Opaque allocated_start stack_removeProof.make_init_any.
Lemma raw_input_bitmaps {c F} co(s:stackSem.state 64 c F) :
stackSem.bitmaps(guest_raw_input co s)=stackSem.bitmaps s.
Proof. reflexivity. Qed.
Lemma installed_stack_bitmaps input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stackSem.bitmaps(compiled_stack_start input ms)=Artifacts.bitmaps.
Proof.
unfold compiled_stack_start;rewrite raw_input_bitmaps.
Local Transparent allocated_start. unfold allocated_start;rewrite stack_removeProof.make_init_any_bitmaps.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v & opt & _).
rewrite opt;reflexivity.
Qed.
Local Opaque allocated_start.
Lemma raw_input_code {c F} co(s:stackSem.state 64 c F) :
stackSem.code(guest_raw_input co s)=fromAList ds.
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0(compiled_word_start input ms) (compiled_stack_start input ms) []0.
Proof.
unfold compiled_word_start. apply Yei6.
rewrite stack_result_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact(initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite(installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert(E:fst Stack.stackResult=Artifacts.bitmaps)by(vm_compute;reflexivity).
change(isPREFIX(fst Stack.stackResult)Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End Qdgi.

Module QcoR.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbFd QaZv Qbox Qdgi.
Definition compiled_word_start input ms :=
comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList measured_words)word_oracle.
End QcoR.

Module Qdgj.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA Qb05 QcAP Qbox QcAQ.
Lemma installed_heap input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let s:=allocated_start input ms in
FLOOKUP(stackSem.store s)stackLang.CurrHeap=Some(Word(n2w sourceBase)) /\
stackSem.mdomain s=Ybnu /\
stackSem.sh_mdomain s=stackSem.sh_mdomain(removed_start input ms) /\
(forall a,a IN Ybnu -> stackSem.memory s a=stackSem.memory(removed_start input ms)a).
Proof.
intros s. set(s2:=removed_start input ms).
pose proof(named_discharge input ms)as HD.
pose proof(removed_memory_setup input ms R)as HP.
pose proof(pan_to_targetProof.init_code_pre_from_initialization _ _ _ _ _ _ _ _ _ _ _ HD HP)as Pre.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj HD HP))as(v & opt & _).
destruct HD as(HEv & HOrc & HCo & HCd & Hsp8 & HOne & HSaved & HNoStack & HNoStore & HNoAlloc & HMaxHeap).
assert(CR:stack_removeProof.code_rel false(addr_offset ac)YxY(fromAList Qbyo.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert(Err:lookup stack_remove.stack_err_lab(stackSem.code s2)=Some(stack_remove.halt_inst(n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof(stack_removeProof.init_code_thm YGt YBK YxY bitmaps 0 s2 false(addr_offset ac) (fromAList Qbyo.allocated)stack_oracle(conj Pre(conj CR(conj HCo(conj HOrc(conj Err HMaxHeap))))))as Facts.
fold s2 in Facts,opt.
destruct(stackSem.evaluate(stack_remove.init_code YGt YBK YxY,s2))as[[res|]t]eqn:E;[contradiction|].
destruct Facts as((w2 & w3 & w4 & R2 & A2 & O2 & R4 & A4 & L24 & O4 & O3 & R3) & Rel & F & Init & Md & Sh & Mem).
assert(ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn[THE wordSem.theWord]in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert(bound:=O3 ltac:(repeat split;vm_compute;reflexivity || discriminate)).
set(red:=stack_removeProof.init_reduce YGt false(addr_offset ac)YxY(fromAList Qbyo.allocated)bitmaps 0 stack_oracle t).
assert(eqs:s=red).
{ unfold s,allocated_start,stack_removeProof.make_init_any. fold s2. rewrite opt.
exact(YdQF _ _ _ _ _ _ _ _ _ _ _ _ E opt). }
fold red in Rel,Mem. rewrite eqs.
assert(dom:stackSem.mdomain red=Ybnu).
{ unfold red,stack_removeProof.init_reduce;cbv zeta;cbn[stackSem.mdomain].
rewrite(stack_removeProof.FAPPLY_SOME _ _ _ O2),(stack_removeProof.FAPPLY_SOME _ _ _ bound).
cbn[wordSem.theWord]. unfold Ybnu;f_equal;vm_compute;reflexivity. }
split.
- unfold stack_removeProof.state_rel in Rel. destruct Rel as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Curr & _).
rewrite <-Curr;exact O2.
- split;[exact dom|]. split;[symmetry;exact Sh|].
intros a H. symmetry;apply(proj1(fun2set_eq _ _ _)Mem);rewrite dom;exact H.
Qed.
End Qdgj.

Module QdV9.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA QbkL QaMa QaNI QaZx.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbkN QcoQ Qbyn QaZv Qb05 Qbox QcAQ QcoR Qdgj.
Definition metered_initial input mem k target_mem :=
let s:=Yam8 input mem k target_mem in
@loopSem.mk_state 64 HostMemory(loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s)k(fromAList YcXL)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList YcXL)(fromAList YavU).
Proof.
intros i args p L;split.
- rewrite <-Ydw3;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY(fun f => ALL_DISTINCT(fst(snd f)))YcXL)by(vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem(w : wordSem.state 64 c HostMemory)len :
let s:=metered_initial input mem(wordSem.clock w) (wordSem.memory w)in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP(wordSem.store w)stackLang.CurrHeap=Some(Word(loopSem.base_addr s)) ->
FLOOKUP(wordSem.store w)stackLang.HeapLength=Some(Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList YavU -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad;discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code(fromAList YavU) (compiled_word_start input ms).
Lemma initial_fields {c F} co(s:stackSem.state 64 c F) :
let t:=Qa2z.guest_raw_input co s in
stackSem.mdomain t=stackSem.mdomain s /\ stackSem.sh_mdomain t=stackSem.sh_mdomain s /\
stackSem.memory t=stackSem.memory s /\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
crep_to_loopProof.mem_rel Y1f(wordSem.memory(unoptimized_word_start input ms))
(crepSem.memaddrs(YCJ input Y1f)).
Proof.
destruct(installed_heap input ms R)as(_ & _ & _ & M).
intros a H;rewrite <- YcpP in H.
change(packedWordMemory installedMemory a=stackSem.memory(Qa2z.guest_raw_input stack_oracle(allocated_start input ms))a).
rewrite(proj1(proj2(proj2(initial_fields stack_oracle(allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel
(metered_initial input Y1f(wordSem.clock w) (wordSem.memory w))w.
Proof.
intros w;apply(guest_word_state_rel _ _ _(n2w 1944059904*bytes_in_word)%w).
all: pose proof(initial_fields stack_oracle(allocated_start input ms))as(Md & Sd & Sm & St).
- change(stackSem.mdomain(Qa2z.guest_raw_input stack_oracle(allocated_start input ms))=crepSem.memaddrs(YCJ input Y1f)).
rewrite Md,(proj1(proj2(installed_heap input ms R)));apply YcpP.
- change(stackSem.sh_mdomain(Qa2z.guest_raw_input stack_oracle(allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1(proj2(proj2(installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change(stackSem.be(compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof(pan_to_targetProof.full_make_init_be(backend.stack_conf baselineBackendConfig)YRX YBK YxY(addr_offset ac)bitmaps Qbyn.ds(guest_lab_start input ms)YacW 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(stackSem.ffi(compiled_stack_start input ms)=sourceFfi input).
pose proof(stack_to_labProof.full_make_init_ffi(backend.stack_conf baselineBackendConfig)YRX YBK YxY
(addr_offset ac)bitmaps Qbyn.ds(guest_lab_start input ms)YacW 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(FLOOKUP(stackSem.store(Qa2z.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_heap input ms R)).
- change(FLOOKUP(stackSem.store(Qa2z.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_limits input ms R)).
- change((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End QdV9.

Module QcRF.
Import Base.
Import sptree alist.
Import list.
Import wordLang word_depth.

Import QbkK QaZv.

Open Scope N_scope.
Definition table:=spt(N*prog 64).
Definition charges(u v:table):Prop:=forall i,
lookup i v=option_map(fun '(n,p)=>(n,wticks(bill i)p)) (lookup i u).
Lemma loaded:charges(fromAList WordPipeline.optimized)(fromAList measured_words).
Proof.
unfold charges,measured_words;intro i;rewrite !lookup_fromAList.
generalize WordPipeline.optimized. induction l as[|[j[n p]]l IH];[reflexivity|].
cbn[List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma deleted u v d:charges u v -> charges(delete d u)(delete d v).
Proof. intros H i;rewrite !lookup_delete,H;destruct(decide _);reflexivity. Qed.
Lemma Yfeb u i ns m k p:call_graph u i ns m(wticks k p)=call_graph u i ns m p.
Proof.
destruct(@call_graph_eqns 64)as(A & _ & _ & _ & _ & _ & _ & L).
induction k;[reflexivity|].
cbn[wticks Qa2z.wticks];rewrite A,IHk. specialize(L u i ns m Tick);cbn beta iota in L;rewrite L.
unfold mk_Branch;repeat destruct(decide _);congruence.
Qed.
Lemma YhYG m(u v:table)i ns p:charges u v ->
call_graph v i ns m p=call_graph u i ns m p.
Proof.
destruct(@call_graph_eqns 64)as(A & B & C & D & E & F & G & L).
remember(size u)as x;revert u v i ns p Heqx.
induction x as[x IH]using(well_founded_induction N.lt_wf_0).
intros u v i ns p X H;remember(m-LENGTH ns)as y;revert ns i p Heqy.
induction y as[y J]using(well_founded_induction N.lt_wf_0).
intros ns i p Y.
induction p using wordConvs.prog_nested_ind;
try solve[rewrite !A || rewrite !B || rewrite !D || rewrite !E || rewrite !F || rewrite !G;congruence];
try solve[match goal with |- call_graph _ _ _ _ ?t=_=>exact(eq_trans(L v i ns m t)(eq_sym(L u i ns m t)))end].
rewrite !C. destruct dest as[d|];[|reflexivity].
rewrite H. destruct(lookup d u)as[[w b]|]eqn:U;[|reflexivity]. cbn[option_map].
destruct ret as[[z[z1[cont[j k]]]]|].
- assert(S:call_graph(delete d v)d[d]m b=call_graph(delete d u)d[d]m b).
{ refine(IH(size(delete d u))_ _ _ _ _ _ eq_refl(deleted _ _ d H)).
rewrite X,size_delete;destruct(decide(lookup d u=None));[congruence|].
pose proof(lookup_size _ _ _ U);lia. }
destruct h as[[z2[eh[j2 k2]]]|];cbn beta iota zeta in *;rewrite ?Bool.andb_false_r,Yfeb,S;repeat match goal with Eq:call_graph v _ _ _ _ = _ |- _ => rewrite Eq end;reflexivity.
- destruct(LENGTH ns <? m)eqn:K;[|reflexivity].
apply N.ltb_lt in K. assert(Lt:m-LENGTH(d::ns)<y). 2:{ rewrite Yfeb,(J _ Lt _ d b eq_refl);reflexivity. }
unfold LENGTH in *;cbn[length];lia.
Qed.

Lemma YiTn i: full_call_graph i(fromAList measured_words)=full_call_graph i(fromAList WordPipeline.optimized).
Proof.
assert(Q:size(fromAList measured_words)=size(fromAList WordPipeline.optimized))by(vm_compute;reflexivity).
unfold full_call_graph;rewrite Q,(loaded i).
destruct(lookup i(fromAList WordPipeline.optimized))as[[k p]|];[|reflexivity].
cbn[option_map];rewrite Yfeb, (YhYG _ _ _ _ _ _ loaded);reflexivity.
Qed.
End QcRF.

Module Qce0.
 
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
Section Correct.
Context {a : N} {c ffi_t : Type}.
Local Abbreviation state := (state a c ffi_t).
Local Abbreviation compile_fun :=
(c -> list(N * (N * prog a)) -> option(list word8 * (list(word a) * c))).
Definition YdEM(len:N)(prog prog':wordLang.prog a) := forall st:state,
domain(locals st) = set(even_list len) -> gc_fun_const_ok(gc_fun st) ->
exists perm',
let '(res,rst) := evaluate(prog,set_permute perm' st)in
if bool_decide(res = SOME Error)then True else
let '(res',rcst) := evaluate(prog',st)in
res = res' /\ word_state_eq_rel rst rcst /\
match res with
| NONE => True
| SOME(Break _) => True
| SOME(Continue _) => True
| SOME _ => locals rst = locals rcst
end.

Definition code_rel(src dst:num_map(N*prog a)) :=
forall i n p,lookup i src=Some(n,p) ->
exists q,lookup i dst=Some(n,q) /\ YdEM n p q /\ no_install q /\ no_alloc q.
Lemma YhTp(st : state)l o1 o' x args prog locsize :
code_rel(code st)l ->
find_code o1(add_ret_loc o' x) (code st) (state_stack_size st) = SOME(args, (prog,locsize)) ->
exists q,YdEM(LENGTH args)prog q /\ (no_install q /\ no_alloc q) /\
find_code o1(add_ret_loc o' x)l(state_stack_size st) = SOME(args, (q,locsize)).
Proof.
intros Hc Hf. destruct o1 as[p|];unfold find_code in *.
- destruct(lookup p(code st))as[[ar e]|]eqn:E; [|discriminate].
destruct(LENGTH(add_ret_loc o' x) =? ar)eqn:El; [|discriminate]. injection Hf as <- <- <-.
destruct(Hc _ _ _ E)as(q & Hl & Sim & K). apply N.eqb_eq in El.
exists q;split;[rewrite El;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El,N.eqb_refl. reflexivity.
- destruct(bool_decide(add_ret_loc o' x = []))eqn:Eb; [discriminate|].
destruct(LAST(add_ret_loc o' x))as[w|loc n]eqn:Ela; [discriminate|].
destruct(n =? 0); [|discriminate].
destruct(lookup loc(code st))as[[ar e]|]eqn:E; [|discriminate].
destruct(LENGTH(add_ret_loc o' x) =? ar + 1)eqn:El; [|discriminate]. injection Hf as <- <- <-.
destruct(Hc _ _ _ E)as(q & Hl & Sim & K). apply N.eqb_eq in El.
assert(Hne : add_ret_loc o' x <> [])by(intros H;assert(Hb : bool_decide(add_ret_loc o' x = []) = true)by(apply bool_decide_spec,H);congruence).
assert(Hfl : LENGTH(FRONT(add_ret_loc o' x)) = ar)by(pose proof(LENGTH_FRONT_succ _ Hne);lia).
exists q;split;[rewrite Hfl;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El,N.eqb_refl. reflexivity.
Qed.
Local Definition nrel(cc : compile_fun) (rst rst1 : state) : Prop :=
code_rel(code rst) (code rst1) /\ domain(code rst) = domain(code rst1) /\
rst1 = tgo cc(code rst1) (compile_oracle rst)rst.

Lemma nrel_intro cc l(st s' : state) :
code s' = code st -> compile_oracle s' = compile_oracle st ->
code_rel(code st)l -> domain(code st) = domain l ->
nrel cc s' (tgo cc l(compile_oracle st)s').
Proof.
intros Hc Ho Hr Hd. unfold nrel. cbn[code tgo set_compile set_compile_oracle set_code].
rewrite Hc,Ho. auto.
Qed.

Lemma nrel_tc cc(s1 s2 : state)t k :
nrel cc s1 s2 -> nrel cc(set_termdep t(set_clock k s1)) (set_termdep t(set_clock k s2)).
Proof. intros(H1 & H2 & H3). split; [exact H1|split; [exact H2|]]. rewrite H3 at 1. reflexivity. Qed.

Lemma nrel_code cc(s1 s2 : state) : nrel cc s1 s2 -> s2 = tgo cc(code s2) (compile_oracle s1)s1.
Proof. intros(_ & _ & H). exact H. Qed.

Lemma nrel_f cc(s1 s2 : state) (f : state -> state) :
(forall s,code(f s) = code s) -> (forall s,compile_oracle(f s) = compile_oracle s) ->
(forall l' o' s,f(tgo cc l' o' s) = tgo cc l' o' (f s)) ->
nrel cc s1 s2 -> nrel cc(f s1) (f s2).
Proof.
intros Hc Ho Ht(H1 & H2 & H3). set(L := code s2)in *. rewrite H3,Ht. unfold nrel.
cbn[code tgo set_compile set_compile_oracle set_code]. rewrite Hc,Ho. auto.
Qed.

Lemma nrel_flush cc b(s1 s2 : state) : nrel cc s1 s2 -> nrel cc(flush_state b s1) (flush_state b s2).
Proof. apply nrel_f; [destruct b;reflexivity..|intros;apply tgo_flush_state]. Qed.
Lemma nrel_set_locals cc e(s1 s2 : state) : nrel cc s1 s2 -> nrel cc(set_locals e s1) (set_locals e s2).
Proof. apply nrel_f; [reflexivity..|intros;apply tgo_set_locals]. Qed.



Local Definition NI(st : state) (p : prog a) : Prop :=
no_install p /\ no_alloc p /\ no_install_code(code st) /\ no_alloc_code(code st).

Local Definition ni_goal(x : prog a * state) : Prop :=
forall l cc,
code_rel(code(snd x))l -> domain(code(snd x)) = domain l ->
compile(snd x) = cc -> gc_fun_const_ok(gc_fun(snd x)) -> NI(snd x) (fst x) ->
exists perm',
let '(res,rst) := evaluate(fst x,set_permute perm' (snd x))in
if bool_decide(res = SOME Error)then True else
let '(res1,rst1) := evaluate(fst x,tgo cc l(compile_oracle(snd x)) (snd x))in
res1 = res /\ nrel cc rst rst1.

Ltac cs_const :=
unfold set_var,set_vars,unset_var,set_store,flush_state,dec_clock,set_fp_var in *;
cbn[code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer
set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];
first[reflexivity
| match goal with
| E : inst _ _ = SOME _ |- _ => pose proof(inst_const_full _ _ _ E)
| E : mem_store _ _ _ = SOME _ |- _ => pose proof(mem_store_const _ _ _ _ E)
| E : jump_exc _ = SOME _ |- _ => pose proof(jump_exc_const _ _ _ E)
| E : alloc _ _ _ = _ |- _ => pose proof(alloc_code_gc_fun_const _ _ _ _ _ E)
| E : share_inst _ _ _ _ = _ |- _ => pose proof(share_inst_const _ _ _ _ _ _ E)
end;tauto].

Ltac bd_simp :=
repeat match goal with
| |- context[@bool_decide(?u = ?v) ?d] =>
first[replace(@bool_decide(u = v)d)with false
by(symmetry;apply Bool.not_true_iff_false;intros Hbd;apply bool_decide_spec in Hbd;discriminate)
| replace(@bool_decide(u = v)d)with true by(symmetry;apply bool_decide_spec;reflexivity) ]
end.

Ltac cs_loop :=
repeat first
[progress bd_simp;cbn beta iota zeta
| match goal with
| |- context[match ?x with _ => _ end] =>
lazymatch x with
| context[tgo] => fail
| context[evaluate] => fail
| context[match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E;
cbn[PAIR_MAP OPTION_MAP I]in *;autorewrite with tgo_db wdp
end
end].

Ltac cs_cases :=
repeat match goal with
| E : ?X = ?v |- _ =>
lazymatch v with
| true => idtac | false => idtac | SOME _ => idtac | NONE => idtac
end;
lazymatch goal with |- context[X] => idtac end;
rewrite E;cbn beta iota zeta
end.

Ltac cs_go st stt Hsrc E1 F1 :=
rewrite(evaluate_eqn _(set_permute _ st)), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];
autorewrite with tgo_db wdp;cs_cases;autorewrite with tgo_db wdp;
rewrite !fix_clock_evaluate,Hsrc;fold stt;rewrite E1, ?F1;
autorewrite with tgo_db wdp;cs_cases;cbn beta iota zeta.

Ltac ni_fin :=
cbn beta iota zeta;bd_simp;cbn beta iota zeta;
first[exact Logic.I
| match goal with |- (if ?b then True else _) => destruct b; [exact Logic.I|]end;
split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption]
| split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_simple st :=
exists(permute st);rewrite rm_perm;
rewrite(evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];
autorewrite with tgo_db;
repeat match goal with
| |- context[match ?x with _ => _ end] =>
lazymatch x with
| context[tgo] => fail
| context[match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E;
cbn[PAIR_MAP OPTION_MAP I]in *;autorewrite with tgo_db
end
end;
cbn[PAIR_MAP OPTION_MAP I];
first[exact Logic.I
| split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_err st :=
exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];
autorewrite with tgo_db;bd_simp;cs_cases;autorewrite with tgo_db;ni_fin.

Ltac ni_prog :=
first[assumption
| match goal with H : no_install ?p /\ no_alloc ?p |- _ => first[exact(proj1 H) | exact(proj2 H)]end
| match goal with H : NI _ _ |- _ =>
let Hi := fresh in let Ha := fresh in destruct H as(Hi & Ha & _);
unfold no_install,no_alloc in *;cbn[not_created_subprogs]in Hi,Ha;tauto end].

Ltac ni_code :=
cbn[code set_var set_vars set_locals set_permute set_termdep set_clock dec_clock call_env set_stack_max
set_locals_size];
repeat(match goal with H : code ?X = code ?Y |- context[code ?X] => progress rewrite H end);
match goal with H : NI _ _ |- _ => first[exact(proj1(proj2(proj2 H))) | exact(proj2(proj2(proj2 H))) ]end.

Ltac ni_tac :=
cbn[fst snd];unfold NI;split; [ni_prog|split; [ni_prog|split;ni_code]].

Theorem ni_main : forall x,ni_goal x.
Proof.
intros x;induction x as[[p st]IH]using(well_founded_induction eval_lt_wf).
unfold ni_goal. intros l cc Hcr Hdom Hcomp Hgc Hni. cbn[fst snd]in *.
destruct p.
all: try(ni_simple st;fail).
 
- destruct(termdep st =? 0)eqn:Et.
{ exists(permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Et. cbn. exact Logic.I. }
set(st' := set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a)st)).
assert(Hlt : eval_lt(p,st') (MustTerminate p,st))
by(unfold eval_lt,st';cbn;apply N.eqb_neq in Et;left;lia).
destruct(IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
autorewrite with tgo_db. cbn[termdep set_permute]. rewrite Et.
change(set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a) (set_permute perm st)))
with(set_permute perm st').
change(tgo cc l((compile_oracle st)) (set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a)st)))
with(tgo cc l((compile_oracle st'))st').
destruct(evaluate(p,set_permute perm st'))as[r1 s1]eqn:E1.
destruct(bool_decide(r1 = SOME Error))eqn:Eb.
{ destruct(bool_decide(r1 = SOME TimeOut));cbn beta iota zeta; [exact Logic.I|]. rewrite Eb. exact Logic.I. }
destruct(evaluate(p,tgo cc l((compile_oracle st'))st'))as[r2 s2]eqn:E2. destruct H as[-> Hs].
destruct(bool_decide(r1 = SOME TimeOut));cbn beta iota zeta; [exact Logic.I|]. rewrite Eb.
split; [reflexivity|]. apply nrel_tc,Hs.
 
- rename o into ret,o0 into dest,l0 into args,o1 into hdl.
destruct(get_vars args st)as[xs|]eqn:Egv; [|ni_err st].
destruct(bad_dest_args dest args)eqn:Ebd; [ni_err st|].
destruct(find_code dest(add_ret_loc ret xs) (code st) (state_stack_size st))as[[args1[prog ss]]|]eqn:Efc;
[|ni_err st].
destruct(YhTp st l _ _ _ _ _ _ Hcr Efc)as(prog' & Hsnd & Hnp & Efc').
destruct ret as[[rn[names[rh[l1 l2]]]]|].
2: {
destruct hdl as[hh|]; [ni_err st|].
destruct(clock st =? 0)eqn:Ec0; [ni_err st|].
set(stt := call_env args1 ss(dec_clock st)).
assert(Hlt : eval_lt(prog',stt) (Call NONE dest args NONE,st))
by(unfold eval_lt,stt,call_env,dec_clock;cbn;apply N.eqb_neq in Ec0;right;split; [reflexivity|left;lia]).
destruct(IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
change(compile_oracle stt)with(compile_oracle st)in H1.
destruct(Hsnd(set_permute perm1 stt)
ltac:(apply domain_fromList2_even)Hgc)as[perm2 H2].
rewrite set_permute_set_permute in H2.
destruct(evaluate(prog,set_permute perm2 stt))as[r0 s1]eqn:E2.
destruct(bool_decide(r0 = SOME Error))eqn:Eb0.
{ exists perm2. rewrite(evaluate_eqn _(set_permute perm2 st)). cbn[evaluate_body]. autorewrite with wdp.
rewrite Egv,Ebd,Efc. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm2(dec_clock st)))with(set_permute perm2 stt). rewrite E2.
apply bool_decide_spec in Eb0. subst r0. cbn. exact Logic.I. }
destruct(evaluate(prog',set_permute perm1 stt))as[r c1]eqn:E1.
destruct H2 as(<- & Hw & Hloc).
rewrite Eb0 in H1.
destruct(evaluate(prog',tgo cc l((compile_oracle st))stt))as[r1 t1]eqn:F1. destruct H1 as[-> Hs].
destruct(bad_fun_return r0)eqn:Ebf.
{ exists perm2. rewrite(evaluate_eqn _(set_permute perm2 st)). cbn[evaluate_body]. autorewrite with wdp.
rewrite Egv,Ebd,Efc. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm2(dec_clock st)))with(set_permute perm2 stt). rewrite E2,Ebf.
cbn beta iota zeta. rewrite(bdt(SOME(@Error a) = SOME Error)eq_refl). exact Logic.I. }
assert(Hl1 : locals s1 = locals c1)by(destruct r0 as[[]|];cbn in Ebf;try discriminate;exact Hloc).
pose proof(permute_swap_lemma prog(set_permute perm2 stt) (permute c1))as Hsw. rewrite E2 in Hsw.
destruct(Hsw ltac:(intros E;rewrite E in Eb0;rewrite(bdt(SOME(@Error a) = SOME Error)eq_refl)in Eb0;discriminate))
as[perm3 E3]. rewrite set_permute_set_permute, (wser_locals_perm _ _ Hw Hl1)in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
autorewrite with wdp tgo_db.
rewrite Egv,Ebd,Efc,Efc'. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm3(dec_clock st)))with(set_permute perm3 stt). rewrite E3.
change(call_env args1 ss(tgo cc l((compile_oracle st)) (dec_clock st)))with(tgo cc l((compile_oracle st))stt).
rewrite F1,Ebf. cbn beta iota zeta. rewrite Eb0. split; [reflexivity|exact Hs]. }
 
pose proof(evaluate_eqn(Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl)st)as EE.
cbn[evaluate_body]in EE. rewrite Egv,Ebd,Efc in EE. cbn beta iota zeta in EE.
match type of EE with _ = (if ?b then _ else _) => destruct b eqn:Ech end; [ni_err st|]. clear EE.
destruct(cut_envs names(locals st))as[envs|]eqn:Ecut; [|ni_err st].
destruct(clock st =? 0)eqn:Ec0; [ni_err st|].
set(stt := call_env args1 ss(push_env envs hdl(dec_clock st))).
destruct(ce_facts args1 ss envs hdl(dec_clock st))as(Hc_code & Hc_comp & Hc_or & Hc_gc & Hc_clk & Hc_td & Hc_loc).
fold stt in Hc_code,Hc_comp,Hc_or,Hc_gc,Hc_clk,Hc_td,Hc_loc.
cbn[code compile compile_oracle gc_fun clock termdep dec_clock set_clock]in Hc_code,Hc_comp,Hc_or,Hc_gc,Hc_clk,Hc_td.
assert(Hlt : eval_lt(prog',stt) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl,st))
by(unfold eval_lt;cbn[fst snd];rewrite Hc_clk,Hc_td;apply N.eqb_neq in Ec0;right;split; [reflexivity|left;lia]).
destruct(IH _ Hlt l cc ltac:(cbn[snd];rewrite Hc_code;exact Hcr)ltac:(cbn[snd];rewrite Hc_code;exact Hdom)
ltac:(cbn[snd];rewrite Hc_comp;exact Hcomp)ltac:(cbn[snd];rewrite Hc_gc;exact Hgc)ltac:(ni_tac))as[perm1 H1].
cbn[fst snd]in H1. rewrite Hc_or in H1.
destruct(Hsnd(set_permute perm1 stt)
ltac:(cbn[locals set_permute];rewrite Hc_loc;apply domain_fromList2_even)
ltac:(cbn[gc_fun set_permute];rewrite Hc_gc;exact Hgc))as[perm2 H2].
rewrite set_permute_set_permute in H2.
assert(Hsrc : forall P,call_env args1 ss(push_env envs hdl(set_permute(perm_cons(permute st 0)P) (dec_clock st)))
= set_permute P stt)
by(intros P;rewrite(push_env_perm_cons' envs hdl(dec_clock st)P(permute st 0)eq_refl),
call_env_set_permute;reflexivity).
destruct(evaluate(prog,set_permute perm2 stt))as[r0 s1]eqn:E2.
destruct(bool_decide(r0 = SOME Error))eqn:Eb0.
{ apply bool_decide_spec in Eb0. subst r0. exists(perm_cons(permute st 0)perm2).
cs_go st stt Hsrc E2 E2. ni_fin. }
destruct(evaluate(prog',set_permute perm1 stt))as[r c1]eqn:E1.
destruct H2 as(<- & Hw & Hloc).
rewrite Eb0 in H1.
destruct(evaluate(prog',tgo cc l((compile_oracle st))stt))as[r1 t1]eqn:F1. destruct H1 as[-> Hs].
assert(Hr0 : r0 <> SOME Error)
by(intros E;rewrite E in Eb0;apply Bool.not_true_iff_false in Eb0;apply Eb0,bool_decide_spec;reflexivity).
assert(Hsw : forall pp,locals s1 = locals c1 ->
exists perm4,evaluate(prog,set_permute perm4 stt) = (r0,set_permute pp c1)).
{ intros pp Hl. pose proof(permute_swap_lemma prog(set_permute perm2 stt)pp)as Hp. rewrite E2 in Hp.
destruct(Hp Hr0)as[perm4 E4]. exists perm4. rewrite set_permute_set_permute in E4. rewrite E4.
rewrite <- (wser_locals_perm _ _ Hw Hl). reflexivity. }
destruct(evaluate_clock _ _ _ _ E1)as[Hck1 Htd1]. cbn[clock termdep set_permute]in Hck1,Htd1.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1 & _ & _ & _ & Hcp1 & _). cbn[gc_fun compile set_permute]in Hg1,Hcp1.
assert(HcC1 : code c1 = code st).
{ rewrite <- Hc_code. symmetry. eapply(no_install_evaluate_const_code prog' (set_permute perm1 stt)_ c1).
split; [exact E1|split; [exact(proj1 Hnp)|]]. cbn[code set_permute]. rewrite Hc_code. exact(proj1(proj2(proj2 Hni))). }
destruct r0 as[[x ys|x y|kk0|kk0| | |ff|]|].
+  
destruct(pop_env c1)as[q|]eqn:Ep.
2: { destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. cs_loop;ni_fin. }
assert(Hq : clock q = clock c1 /\ termdep q = termdep c1 /\ code q = code c1 /\ gc_fun q = gc_fun c1 /\
compile_oracle q = compile_oracle c1)
by(pose proof(pop_env_const _ _ Ep);pose proof(pop_env_code_gc_fun_clock _ _ Ep);tauto).
destruct Hq as(Hqc & Hqt & Hqcd & Hqg & Hqo).
assert(Hcq : compile q = compile c1)by(unfold pop_env in Ep;destruct(stack c1)as[|[? ? ? [[? ?]|]] ?];try discriminate;injection Ep as <-;reflexivity).
assert(Hlt3 : eval_lt(rh,set_vars rn ys q) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl,st)).
{ unfold eval_lt,set_vars;cbn[fst snd clock termdep set_locals]. rewrite Hqc,Hqt,Htd1,Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right;split; [reflexivity|left;lia]. }
destruct Hs as(Hr1 & Hd1 & Ht1).
destruct(IH _ Hlt3(code t1)cc ltac:(cbn[snd code set_vars set_locals];rewrite Hqcd;exact Hr1)
ltac:(cbn[snd code set_vars set_locals];rewrite Hqcd;exact Hd1)
ltac:(cbn[snd compile set_vars set_locals];rewrite Hcq, <- Hcp1,Hc_comp;exact Hcomp)
ltac:(cbn[snd gc_fun set_vars set_locals];rewrite Hqg, <- Hg1,Hc_gc;exact Hgc)ltac:(ni_tac))as[perm3 H3].
cbn[fst snd]in H3. change(compile_oracle(set_vars rn ys q))with(compile_oracle q)in H3. rewrite Hqo in H3.
destruct(Hsw perm3 Hloc)as[perm4 E4].
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all: try(ni_fin;fail).
all: exact H3.
+  
destruct hdl as[[n0[h[l3 l4]]]|].
2: { destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs]. }
assert(Hlt3 : eval_lt(h,set_var n0 y c1) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args(SOME(n0, (h, (l3,l4)))),st)).
{ unfold eval_lt,set_var;cbn[fst snd clock termdep set_locals]. rewrite Htd1,Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right;split; [reflexivity|left;lia]. }
destruct Hs as(Hr1 & Hd1 & Ht1).
destruct(IH _ Hlt3(code t1)cc ltac:(cbn[snd code set_var set_locals];exact Hr1)
ltac:(cbn[snd code set_var set_locals];exact Hd1)
ltac:(cbn[snd compile set_var set_locals];rewrite <- Hcp1,Hc_comp;exact Hcomp)
ltac:(cbn[snd gc_fun set_var set_locals];rewrite <- Hg1,Hc_gc;exact Hgc)ltac:(ni_tac))as[perm3 H3].
cbn[fst snd]in H3. change(compile_oracle(set_var n0 y c1))with(compile_oracle c1)in H3.
destruct(Hsw perm3 Hloc)as[perm4 E4].
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all: try(ni_fin;fail).
all: exact H3.
+  
exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
exfalso;apply Hr0;reflexivity.
+  
exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
 
- destruct(IH(p1,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
destruct(evaluate(p1,set_permute perm1 st))as[r1 s1]eqn:E1.
destruct(bool_decide(r1 = SOME Error))eqn:Eb1.
{ exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)). cbn[evaluate_body]. rewrite fix_clock_evaluate,E1.
apply bool_decide_spec in Eb1. subst r1. cbn. exact Logic.I. }
destruct(evaluate(p1,tgo cc l((compile_oracle st))st))as[r1' t1]eqn:F1. destruct H1 as[-> Hs1].
destruct(bool_decide(r1 = NONE))eqn:En.
+ apply bool_decide_spec in En. subst r1.
destruct(evaluate_clock _ _ _ _ E1)as[Hck Htd]. cbn[clock termdep set_permute]in Hck,Htd.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1 & _ & _ & _ & Hc1 & _). cbn[gc_fun compile set_permute]in Hg1,Hc1.
assert(HcS1 : code s1 = code st).
{ symmetry. apply(no_install_evaluate_const_code p1(set_permute perm1 st)NONE s1).
split; [exact E1|split; [|exact(proj1(proj2(proj2 Hni)))]].
destruct Hni as(Hi & _). unfold no_install in *. cbn[not_created_subprogs]in Hi. tauto. }
assert(Hlt : eval_lt(p2,s1) (Seq p1 p2,st)).
{ unfold eval_lt;cbn[fst snd psize]. right. split; [exact Htd|].
destruct(N.lt_ge_cases(clock s1) (clock st)); [left;exact H|right;split;lia]. }
destruct Hs1 as(Hr1 & Hd1 & Ht1).
destruct(IH _ Hlt(code t1)cc Hr1 Hd1 ltac:(cbn[snd];rewrite <- Hc1;exact Hcomp)ltac:(cbn[snd];rewrite <- Hg1;exact Hgc)ltac:(ni_tac))
as[perm2 H2]. cbn[fst snd]in H2.
pose proof(permute_swap_lemma p1(set_permute perm1 st)perm2)as Hsw. rewrite E1 in Hsw.
destruct(Hsw ltac:(discriminate))as[perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite !fix_clock_evaluate,E3,F1. rewrite(bdt(@NONE(result a) = NONE)eq_refl).
rewrite <- Ht1 in H2. exact H2.
+ exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite !fix_clock_evaluate,E1,F1,En. rewrite Eb1. split; [reflexivity|exact Hs1].
 
- destruct(get_var n st)as[x|]eqn:Ex;
[|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_get_var,Ex;ni_fin].
destruct(get_var_imm r st)as[y|]eqn:Ey;
[|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_get_var,tgo_get_var_imm,Ex,Ey;ni_fin].
destruct(word_cmp c0 x y)as[[]|]eqn:Ew;
[| |exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_get_var,tgo_get_var_imm,Ex,Ey,Ew;ni_fin].
+ destruct(IH(p1,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite tgo_get_var,tgo_get_var_imm,sp_get_var,sp_get_var_imm,Ex,Ey,Ew. exact H.
+ destruct(IH(p2,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite tgo_get_var,tgo_get_var_imm,sp_get_var,sp_get_var_imm,Ex,Ey,Ew. exact H.
 
- destruct(cut_state(s,LN)st)as[stt|]eqn:Ecs;
[|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_cut_state,Ecs;ni_fin].
destruct(cut_state_const _ _ _ Ecs)as[env ->].
assert(Hlt1 : eval_lt(p,set_locals env st) (Loop s p s0,st))by(unfold eval_lt;cbn;lia).
destruct(IH _ Hlt1 l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
change(compile_oracle(set_locals env st))with(compile_oracle st)in H1.
destruct(evaluate(p,set_permute perm1(set_locals env st)))as[r1 s1]eqn:E1.
assert(Hrun : forall perm,cut_state(s,LN) (set_permute perm st) = SOME(set_permute perm(set_locals env st)))
by(intros perm;rewrite sp_cut_state,Ecs;reflexivity).
destruct(bool_decide(r1 = SOME Error))eqn:Eb1.
{ apply bool_decide_spec in Eb1. subst r1. exists perm1.
rewrite(evaluate_eqn _(set_permute perm1 st)). cbn[evaluate_body]. rewrite Hrun,fix_clock_evaluate,E1.
cbn[cont_loop]. destruct(bool_decide(SOME Error = SOME(Break 0)))eqn:Ebb;cbn beta iota zeta.
- apply bool_decide_spec in Ebb. discriminate.
- cbn[exit_loop]. rewrite(bdt(@SOME(result a)Error = SOME Error)eq_refl). exact Logic.I. }
destruct(evaluate(p,tgo cc l((compile_oracle st)) (set_locals env st)))as[r1' t1]eqn:F1.
destruct H1 as[-> Hs1].
assert(Htrun : cut_state(s,LN) (tgo cc l((compile_oracle st))st) =
SOME(tgo cc l((compile_oracle st)) (set_locals env st)))
by(rewrite tgo_cut_state,Ecs;reflexivity).
destruct(cont_loop r1)eqn:Ecl.
+ destruct(clock s1 =? 0)eqn:Ec0.
* exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl.
assert(Hck : clock t1 = clock s1)by(rewrite(nrel_code _ _ _ Hs1);reflexivity).
rewrite Hck,Ec0. cbn beta iota zeta.
destruct(bool_decide(SOME TimeOut = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. apply nrel_flush,Hs1.
* destruct(evaluate_clock _ _ _ _ E1)as[Hck Htd]. cbn[clock termdep set_permute set_locals]in Hck,Htd.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1 & _ & _ & _ & Hc1 & _).
cbn[gc_fun compile set_permute set_locals]in Hg1,Hc1.
assert(HcS1 : code s1 = code st).
{ symmetry. apply(no_install_evaluate_const_code p(set_permute perm1(set_locals env st))r1 s1).
split; [exact E1|split; [|exact(proj1(proj2(proj2 Hni)))]].
destruct Hni as(Hi & _). unfold no_install in *. cbn[not_created_subprogs]in Hi. tauto. }
assert(Hlt2 : eval_lt(Loop s p s0,dec_clock s1) (Loop s p s0,st)).
{ unfold eval_lt,dec_clock;cbn[fst snd clock termdep set_clock]. apply N.eqb_neq in Ec0. right;split; [exact Htd|left;lia]. }
destruct Hs1 as(Hr1 & Hd1 & Ht1).
destruct(IH _ Hlt2(code t1)cc Hr1 Hd1 ltac:(cbn[snd dec_clock compile set_clock];rewrite <- Hc1;exact Hcomp)
ltac:(cbn[snd dec_clock gc_fun set_clock];rewrite <- Hg1;exact Hgc)ltac:(ni_tac))as[perm2 H2].
cbn[fst snd]in H2.
pose proof(permute_swap_lemma p(set_permute perm1(set_locals env st))perm2)as Hsw. rewrite E1 in Hsw.
destruct(Hsw ltac:(intros ->;discriminate))as[perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E3,F1,Ecl.
assert(Hck1 : clock t1 = clock s1)by(rewrite Ht1;reflexivity).
change(clock(set_permute perm2 s1))with(clock s1). rewrite Hck1,Ec0. unfold STOP.
change(dec_clock(set_permute perm2 s1))with(set_permute perm2(dec_clock s1)).
rewrite Ht1,tgo_dec_clock. exact H2.
+ destruct(bool_decide(r1 = SOME(Break 0)))eqn:Ebr.
* exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl,Ebr.
rewrite(nrel_code _ _ _ Hs1). rewrite tgo_cut_state.
destruct(cut_state(s0,LN)s1)as[s2|]eqn:Ecs2;cbn[OPTION_MAP].
-- destruct(cut_state_const _ _ _ Ecs2)as[env2 ->]. cbn beta iota zeta.
destruct(bool_decide(@NONE(result a) = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite <- tgo_set_locals, <- (nrel_code _ _ _ Hs1). apply nrel_set_locals,Hs1.
-- cbn beta iota zeta. destruct(bool_decide(SOME(@Error a) = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite <- (nrel_code _ _ _ Hs1). exact Hs1.
* exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl,Ebr. cbn beta iota zeta.
destruct(bool_decide(exit_loop r1 = SOME Error)); [exact Logic.I|]. split; [reflexivity|exact Hs1].
 
- exists(permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
cbn[code tgo set_compile set_compile_oracle set_code]. rewrite <- Hdom,tgo_set_var.
destruct(classical_dec _);ni_fin.
 
- exfalso. destruct Hni as(Hi & _). unfold no_install in Hi. cbn[not_created_subprogs]in Hi. exact(Hi eq_refl).
Qed.

Lemma tgo_self l(s : state) : tgo(compile s)l(compile_oracle s)s = set_code l s.
Proof. destruct s;reflexivity. Qed.

 
Theorem no_install_no_alloc_compile_single_correct : forall(prog : prog a) (st : state)l,
code_rel(code st)l /\ no_install prog /\ no_alloc prog /\
no_install_code(code st) /\ no_alloc_code(code st) /\
domain(code st) = domain l /\ gc_fun_const_ok(gc_fun st) ->
exists perm',
let '(res,rst) := evaluate(prog,set_permute perm' st)in
if bool_decide(res = SOME Error)then True else
let '(res1,rst1) := evaluate(prog,set_code l st)in
res1 = res /\ code_rel(code rst) (code rst1) /\ domain(code rst) = domain(code rst1) /\
rst1 = set_code(code rst1)rst.
Proof.
intros prog st l(Hcr & Hi & Ha & Hic & Hac & Hd & Hg).
destruct(ni_main(prog,st)l(compile st)Hcr Hd eq_refl Hg(conj Hi(conj Ha(conj Hic Hac))))as[perm H].
exists perm. cbn[fst snd]in H. rewrite tgo_self in H.
destruct(evaluate(prog,set_permute perm st))as[res rst]eqn:E.
destruct(bool_decide(res = SOME Error)); [exact Logic.I|].
destruct(evaluate(prog,set_code l st))as[res1 rst1]. destruct H as(-> & H1 & H2 & H3).
split; [reflexivity|split; [exact H1|split; [exact H2|]]].
destruct(evaluate_consts _ _ _ _ E)as(_ & _ & _ & _ & Hc & _). cbn[compile set_permute]in Hc.
rewrite Hc,tgo_self in H3. exact H3.
Qed.

 
Theorem panLang_compile_word_to_word_thm : forall(st : state)l start,
code_rel(code st)l /\ no_install_code(code st) /\ no_alloc_code(code st) /\ no_mt_code(code st) /\
domain(code st) = domain l /\ gc_fun_const_ok(gc_fun st) ->
exists perm' (clk : N),
let prog := Call NONE(SOME start) [0]NONE in
let '(res,rst) := evaluate(prog,set_permute perm' st)in
if bool_decide(res = SOME Error)then True else
let '(res1,rst1) := evaluate(prog,set_code l st)in
res1 = res /\ clock rst1 = clock rst /\ ffi rst1 = ffi rst /\ stack_max rst1 = stack_max rst.
Proof.
intros st l start(Hcr & Hic & Hac & _ & Hd & Hg).
assert(Hi : no_install(@Call a NONE(SOME start) [0]NONE))
by(unfold no_install;cbn[not_created_subprogs];repeat split;discriminate).
assert(Ha : no_alloc(@Call a NONE(SOME start) [0]NONE))
by(unfold no_alloc;cbn[not_created_subprogs];repeat split;discriminate).
destruct(no_install_no_alloc_compile_single_correct(Call NONE(SOME start) [0]NONE)st l
(conj Hcr(conj Hi(conj Ha(conj Hic(conj Hac(conj Hd Hg)))))))as[perm H].
exists perm,0. cbv zeta.
destruct(evaluate(Call NONE(SOME start) [0]NONE,set_permute perm st))as[res rst].
destruct(bool_decide(res = SOME Error)); [exact Logic.I|].
destruct(evaluate(Call NONE(SOME start) [0]NONE,set_code l st))as[res1 rst1].
destruct H as(-> & _ & _ & H3). rewrite H3. split; [reflexivity|]. repeat split.
Qed.

End Correct.
End Qce0.

Module QdWa.
 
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
Import QbkK QaZv QcRF Qce0.
Section Meter.
Context {c F:Type}.
Lemma Yj6N n p q k: @YdEM 64 c F n p q ->
@YdEM 64 c F n(Qa2z.wticks k p)(Qa2z.wticks k q).
Proof.
intros M;induction k;[exact M|]. intros st Local G.
destruct(clock st =? 0)eqn:Z.
- exists(permute st);rewrite rm_perm.
cbn[Qa2z.wticks];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z.
cbn beta iota zeta;rewrite bool_decide_eq_false_2 by discriminate.
rewrite bool_decide_eq_false_2 by discriminate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn beta iota zeta.
repeat split;auto;try apply word_state_eq_rel_refl.
- destruct(IHk(dec_clock st)Local G)as[pr R];exists pr.
assert(Step:forall(s:wordSem.state 64 c F)b,(clock s=?0)=false ->
evaluate(Seq Tick b,s)=evaluate(b,dec_clock s)).
{ intros s b E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite E;reflexivity. }
cbn[Qa2z.wticks]. rewrite !Step by exact Z. exact R.
Qed.
End Meter.

Lemma YdEb(l:list(N*(N*prog 64))):charges(fromAList l)(fromAList(List.map wmeter l)).
Proof.
unfold charges;intro i;rewrite !lookup_fromAList.
induction l as[|[j[n p]]l IH];[reflexivity|].
cbn[List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma domains u v:charges u v -> domain u=domain v.
Proof.
intros M;apply set_ext;intro i;rewrite !domain_lookup,M.
destruct(lookup i u)as[[n p]|];cbn;split;intros[? E];try discriminate;eauto.
Qed.
Lemma YhYO {c F} u v x y:charges u x -> charges v y ->
word_to_wordProof.code_rel u v -> no_install_code y -> no_alloc_code y ->
@Qce0.code_rel 64 c F x y.
Proof.
intros U V R I A i n p E. rewrite U in E.
destruct(lookup i u)as[[j b]|]eqn:B;try discriminate;injection E as <- <-.
destruct(R i _ B)as(col&t&k&alg&cfg&K).
set(q:=SND(SND(compile_single t k alg cfg((i,(j,b)),col)))).
change(lookup i v=Some(j,q))in K.
assert(H:lookup i y=Some(j,Qa2z.wticks(bill i)q))by(rewrite V,K;reflexivity).
eexists;split;[exact H|]. split;[|split;[eapply I|eapply A];exact H].
apply Yj6N. intros st L G. exact(csl_cor t k alg cfg i col b j q st eq_refl L G).
Qed.
End QdWa.

Module Qdgk.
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
Lemma YfUc start :
no_alloc(@wordLang.Call 64 None(Some start) [0]None) /\
no_install(@wordLang.Call 64 None(Some start) [0]None).
Proof. unfold no_alloc,no_install;cbn[not_created_subprogs];repeat split;discriminate. Qed.
Import Qboy QdWa QcoQ QaZv QcRF.
Theorem optimized_word_run {c F} wconf co col optimized(s : wordSem.state 64 c F)start k r u :
word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->
no_install_code(fromAList(List.map wmeter optimized)) -> no_alloc_code(fromAList(List.map wmeter optimized)) ->
wordSem.code s=fromAList YavU -> wordSem.stack s=[] -> gc_fun_const_ok(gc_fun s) ->
let p:=@wordLang.Call 64 None(Some start) [0]None in
evaluate(p,set_clock k s)=(r,u) -> r<>Some Error ->
exists v,evaluate(p,set_clock k(set_code(fromAList(List.map wmeter optimized))s))=(r,v) /\
clock v=clock u /\ ffi v=ffi u /\ stack_max v=stack_max u.
Proof.
intros compiled IT AT source empty gc p run ok.
assert(Hi : no_install_code(fromAList YavU))by(rewrite <-Ydw3;apply loop_to_wordProof.loop_compile_no_install_code).
assert(Ha : no_alloc_code(fromAList YavU))by(rewrite <-Ydw3;apply loop_to_wordProof.loop_compile_no_alloc_code).
assert(Hm : no_mt_code(fromAList YavU))by(rewrite <-Ydw3;apply loop_to_wordProof.loop_compile_no_mt_code).
assert(HU : no_mt_code(fromAList FrontendWords.words))by(rewrite <-words_eq;apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof(no_mt_code_rel_ext _ _(conj HU(code_rel_ext_word_to_word _ _ _ _ _ compiled)))as U.
pose proof(@YhYO c F _ _ _ _(YdEb FrontendWords.words) (YdEb optimized)U IT AT)as R.
assert(dom:domain(fromAList YavU)=domain(fromAList(List.map wmeter optimized))).
{ unfold YavU;rewrite <-(domains _ _(YdEb FrontendWords.words)),<-(domains _ _(YdEb optimized)).
exact(Ygum _ _ _ _ _ compiled). }
destruct(Qce0.panLang_compile_word_to_word_thm(set_clock k s) (fromAList(List.map wmeter optimized))start)as(perm & ignored & H).
{ cbn[code set_clock gc_fun];rewrite source;repeat(split; [assumption|]);exact gc. }
cbv zeta in H;fold p in H.
pose proof(permute_swap_lemma3 p(set_clock k s)perm)as swap;rewrite run in swap.
destruct swap as(perm' & stack' & permuted & _).
{ split; [exact ok|]. cbn[code set_clock wordSem.stack];rewrite empty,source.
repeat split;try assumption;first[apply(proj1(YfUc start))|apply(proj2(YfUc start))]. }
rewrite permuted in H. destruct(bool_decide(r=Some Error))eqn:err; [apply bool_decide_spec in err;contradiction|].
change(set_clock k(set_code(fromAList(List.map wmeter optimized))s))with(set_code(fromAList(List.map wmeter optimized)) (set_clock k s)).
destruct(evaluate(p,set_code(fromAList(List.map wmeter optimized)) (set_clock k s)))as[r' v]eqn:target.
destruct H as(-> & clocks & trace & depth). exists v;auto.
Qed.
End Qdgk.

Module Qdgl.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.



Import QbkK QaZv QbFd.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY(fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)measured_words.
Proof. vm_compute;reflexivity. Qed.
End Qdgl.

Module Qdgm.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.






Import QbBX QcRF Qdgl QbFd QaZv Qbox QcoR QcAQ.
Lemma YeIP :
code.no_install_code(fromAList measured_words) /\ code.no_alloc_code(fromAList measured_words).
Proof.
destruct Ygun as[I A].
split;intros i k p H;rewrite(loaded i)in H;
destruct(sptree.lookup i(fromAList WordPipeline.optimized))as[[j q]|]eqn:E;try discriminate;
injection H as <- <-.
- specialize(I i j q E);induction(QbkK.bill i);[exact I|].
unfold wordConvs.no_install in *;cbn[wticks Qa2z.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
- specialize(A i j q E);induction(QbkK.bill i);[exact A|].
unfold wordConvs.no_alloc in *;cbn[wticks Qa2z.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
Qed.
Lemma raw_stack_length {c F} co(s:stackSem.state 64 c F) :
LENGTH(stackSem.stack(Qa2z.guest_raw_input co s))=LENGTH(stackSem.stack s).
Proof. reflexivity. Qed.
Lemma installed_safe_for_space input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms)k r u :
let w:=compiled_word_start input ms in
let call:=wordLang.Call None(Some bvl_to_bvi.InitGlobals_location) [0]None in
wordSem.evaluate(call,wordSem.set_clock k w)=(r,u) ->
r<>Some wordSem.Error -> r<>Some wordSem.TimeOut ->
wordSem.word_lang_safe_for_space w bvl_to_bvi.InitGlobals_location.
Proof.
intros w call E NE NT ck res t HE.
assert(good:res<>Some wordSem.Error).
{ intros ->;apply NE;eapply Yhrs;[exact E|exact NT|exact HE|discriminate]. }
pose proof(word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location[0] (wordSem.set_clock ck w)res t(fromAList measured_words)
(conj HE(conj good(sptree.subspt_refl(fromAList measured_words)))))as HM.
destruct YeIP as[NI NA].
pose proof(Yfzc w _ ck _ _ HE NI NA)as C.
change(is_true(backendProps.option_le(wordSem.stack_max t)
(OPTION_MAP2 MAX(Some 1) (OPTION_MAP2 N.add(Some 1)
(word_depth.max_depth(wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location(fromAList measured_words)))))))in HM.
assert(frames : wordSem.state_stack_size w=word_to_stack.stack_frame_size(fst(snd Stack.stackResult))).
{ unfold w,compiled_word_start;eapply pan_to_targetProof.initial_stack_frames;[exact stack_result_eq|reflexivity]. }
rewrite frames,YiTn,Maximum.maximum_eq in HM.
change(is_true(backendProps.option_le(wordSem.stack_max t) (Some 539)))in HM.
destruct(YfYI _ HM)as(m & Em & Bm).
exists m;split;[exact Em|]. rewrite C.
change(m<=LENGTH(stackSem.stack(Qa2z.guest_raw_input stack_oracle(allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2(proj2(installed_limits input ms R))).
change(m<=2097104). clear -Bm;lia.
Qed.
End Qdgm.

Module QcAR.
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
Import Qb7A.

 
Section StackRawcall.
Context {a:N}.
Definition comp_seq(p1 p2 : prog a) (i : spt N) (default : prog a) : prog a :=
match dest_case p1 p2 with
| Some(k,dest) =>
match lookup dest i with
| None => default
| Some l =>
if l =? k then RawCall dest else
if l <? k then Seq(StackFree(k - l)) (RawCall dest)else
Seq(StackAlloc(l - k)) (RawCall dest)
end
| _ => default
end.

 
Fixpoint comp(i : spt N) (p : prog a) : prog a :=
match p with
| Seq p1 p2 => comp_seq p1 p2 i(Seq(comp i p1) (comp i p2))
| If c r ri p1 p2 => If c r ri(comp i p1) (comp i p2)
| Loop p1 => Loop(comp i p1)
| Call(Some(p1, (lr, (l1,l2))))dest None =>
Call(Some(comp i p1, (lr, (l1,l2))))dest None
| Call(Some(p1, (lr, (l1,l2))))dest(Some(p2, (k1,k2))) =>
Call(Some(comp i p1, (lr, (l1,l2))))dest(Some(comp i p2, (k1,k2)))
| _ => p
end.

 
Definition comp_top(i : spt N) (p : prog a) : prog a :=
match p with Seq p1 p2 => Seq(comp i p1) (comp i p2) | _ => comp i p end.

 
Definition compile(prog0 : list(N * prog a)) : list(N * prog a) :=
let i := collect_info prog0 LN in
MAP(fun '(n,b) => (n,comp_top i b))prog0.



 
Ltac syn_cases IH :=
match goal with b : prog _ |- _ => destruct b end;cbn[comp];
try match goal with
| o : option(prog _ * _) ,o0 : option(prog _ * _) |- _ =>
destruct o as[[p1[lr[l1 l2]]]|]; [destruct o0 as[[p2[k1 k2]]|]|]
end;
try match goal with
| |- context[comp_seq ?b1 ?b2 ?i _] =>
unfold comp_seq;
let Ed := fresh "Ed" in
destruct(dest_case b1 b2)as[[k dest]|]eqn:Ed;
[apply dest_case_SOME in Ed;destruct Ed as[-> ->];
destruct(lookup dest i)as[l|];
[destruct(l =? k); [|destruct(l <? k)] | ]
| ]
end;
cbn[comp].

Ltac rw_ih IH := repeat(rewrite IH by(cbn[psz];lia)).

Ltac top_cases aux :=
unfold comp_top;match goal with p : prog _ |- _ => destruct p end;
rewrite ?aux;try reflexivity.

Lemma get_labels_comp_aux(i : spt N) : forall e : prog a,get_labels(comp i e) = get_labels e.
Proof.
intros e;induction e as[e IH]using psz_ind.
syn_cases IH;cbn[get_labels];rw_ih IH;rewrite ?(proj1 UNION_EMPTY), ?(proj2 UNION_EMPTY);reflexivity.
Qed.

 
Theorem get_labels_comp : forall i(e : prog a),
get_labels(comp i e) = get_labels e /\ get_labels(comp_top i e) = get_labels e.
Proof.
intros i e;split; [apply get_labels_comp_aux|].
top_cases(get_labels_comp_aux i). cbn[get_labels];rewrite !get_labels_comp_aux;reflexivity.
Qed.

Theorem MAP_FST_compile : forall(code0 : list(N * prog a)),MAP FST(compile code0) = MAP FST code0.
Proof.
intros code0;unfold compile;generalize(collect_info code0 LN)as i;intros i.
induction code0 as[|[n p]l IH];cbn; [reflexivity|]. rewrite IH;reflexivity.
Qed.

Theorem domain_fromAList_compile : forall(code0 : list(N * prog a)),
domain(fromAList(compile code0)) = domain(fromAList code0).
Proof.
intros code0;rewrite !sptree.domain_fromAList.
change(MAP fst(compile code0))with(MAP FST(compile code0)).
rewrite MAP_FST_compile;reflexivity.
Qed.

End StackRawcall.
Section Defs.
Context {a : N} {c ffi_t : Type}.

Definition state_rel(i : spt N) (s t : state a c ffi_t) : Prop :=
exists c0,
domain c0 = domain(code s) /\
t = set_code c0 s /\
state_ok i(code s) /\
forall n b,lookup n(code s) = SOME b ->
exists i,state_ok i(code s) /\ lookup n c0 = SOME(comp_top i b).
Implicit Types s t : state a c ffi_t.
Lemma state_rel_inv i s t :
state_rel i s t -> exists c0,t = set_code c0 s /\ state_rel i s(set_code c0 s).
Proof. intros H;pose proof H as(c0 & _ & -> & _);exists c0;split; [reflexivity|exact H]. Qed.

Lemma state_rel_same_code i s s1 c0 :
state_rel i s(set_code c0 s) -> code s1 = code s -> state_rel i s1(set_code c0 s1).
Proof.
intros(c1 & D & E & O & L)Ec.
assert(c1 = c0)as -> by(apply(f_equal code)in E;exact(eq_sym E)).
exists c0;rewrite Ec;repeat split;auto.
Qed.

Lemma simple_comp i(p : prog a) : simple p = true -> comp i p = p /\ comp_top i p = p.
Proof. destruct p;intros H;try discriminate H;split;reflexivity. Qed.

Lemma state_rel_reindex i i' s t : state_rel i s t -> state_ok i' (code s) -> state_rel i' s t.
Proof. intros(c1 & D & E & O & L)O';exists c1;repeat split;auto. Qed.
Lemma find_code_rel i s cd dest(regs0 : fmap N(word_loc a))b :
state_rel i s(set_code cd s) -> find_code dest regs0(code s) = SOME b ->
exists i',state_ok i' (code s) /\ find_code dest regs0 cd = SOME(comp_top i' b).
Proof.
intros(c1 & D & Ec1 & O & L)H. apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct dest as[l|r];cbn[find_code]in H |- *.
- exact(L _ _ H).
- destruct(FLOOKUP regs0 r)as[[w|l n]|];try discriminate H.
destruct(n =? 0); [exact(L _ _ H)|discriminate H].
Qed.

End Defs.
End QcAR.

Module QcoS.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition facts:=num_map(option(word 64)).
Definition read(a:facts)r:=match lookup r a with Some v=>v|None=>None end.
Definition agrees a s:=forall r w,read a r=Some w ->wordSem.get_var r s=Some(Word w).
Definition update(a:facts)r(v:option(word 64)):=insert r v a.
Lemma Ycfj a s r(x:word_loc 64)v:agrees a s ->(forall w,v=Some w ->x=Word w) ->
agrees(update a r v)(wordSem.set_var r x s).
Proof.
intros A V i w H;unfold read,update in H;rewrite lookup_insert in H.
change(lookup i(insert r x(wordSem.locals s))=Some(Word w)).
rewrite lookup_insert;destruct(decide(i=r));[rewrite(V _ H);reflexivity|exact(A i w H)].
Qed.
Fixpoint moves(a:facts)(ms:list(N*N)):facts:=
match ms with nil=>a|(dst,src)::rest=>update(moves a rest)dst(read a src)end.
Lemma YhzH a s ms vs:agrees a s ->wordSem.get_vars(MAP SND ms)s=Some vs ->
agrees(moves a ms)(wordSem.set_vars(MAP FST ms)vs s).
Proof.
intros A;revert vs;induction ms as[|[d r]ms IH];intros vs G.
- injection G as <-;exact A.
- cbn[MAP SND wordSem.get_vars]in G.
destruct(wordSem.get_var r s)as[x|]eqn:X;[|discriminate].
destruct(wordSem.get_vars _ s)as[ys|]eqn:Y;[|discriminate].
injection G as <-;cbn[moves];apply(Ycfj _(wordSem.set_vars(MAP FST ms)ys s)d x).
+ exact(IH _ eq_refl).
+ intros w E;rewrite(A _ _ E)in X;congruence.
Qed.
End Count.
End QcoS.

Module QcRG.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QcoS.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma unknown s:agrees LN s.
Proof. intros r w H;unfold read in H;rewrite lookup_LN in H;discriminate. Qed.
Definition effect(a:facts) (i:asm.inst 64):facts:=
match i with
|asm.Const r w=>update a r(Some w)
|Arith(Binop op d r(Imm w))=>update a d(match read a r with Some x=>wordLang.word_op op[x;w]|_=>None end)
|Arith(Binop _ d _ _)|Arith(asm.Shift _ d _ _)|Mem asm.Load d _=>update a d None
|_=>LN end.
Lemma Yizq a i s u:agrees a s ->wordSem.inst i s=Some u ->agrees(effect a i)u.
Proof.
intros A E;destruct i as[|r w|z|op r[b w]|];try apply unknown.
- injection E as <-;apply Ycfj;[assumption|congruence].
- destruct z as[op d r ri|sh d r ri| | | | | |];try apply unknown.
+ destruct ri as[j|w]. all:cbn[effect];cbn[wordSem.inst]in E;unfold wordSem.assign in E;
destruct(wordSem.word_exp _ _)eqn:U;[injection E as <-|discriminate];apply Ycfj;try assumption;try congruence.
intros y Y;destruct(read a r)as[x|]eqn:R;[|discriminate].
cbn[wordSem.word_exp MAP]in U;rewrite(A _ _ R)in U.
cbn[wordSem.the_words]in U;rewrite Y in U;inversion U;reflexivity.
+ cbn[wordSem.inst]in E;unfold wordSem.assign in E.
destruct(wordSem.word_exp _ _);[injection E as <-|discriminate].
cbn[effect];apply Ycfj;[exact A|congruence].
- destruct op;try apply unknown.
cbn[wordSem.inst]in E;destruct(wordSem.word_exp _ _)as[[v|]|];try discriminate.
destruct(wordSem.mem_load _ _);[injection E as <-|discriminate].
cbn[effect];apply Ycfj;[exact A|congruence].
Qed.
End Count.
End QcRG.

Module QcAS.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QcoS.
Import QcRG.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition out:=option(wordSem.result 64).
Fixpoint follow(a:facts)p:option(out*facts):=
match p with
|wordLang.Seq b c=>match follow a b with Some(None,m)=>follow m c|z=>z end
|wordLang.Move _ l=>Some(None,moves a l)
|wordLang.Inst i=>Some(None,effect a i)
|wordLang.Tick=>Some(None,a)
|wordLang.Get d _|wordLang.OpCurrHeap _ d _=>Some(None,update a d None)
|wordLang.Continue n=>Some(Some(wordSem.Continue n),a)
|wordLang.Break n=>Some(Some(wordSem.Break n),a)
|wordLang.If cmp j(Reg k)b c=>
match read a j,read a k with
|Some v,Some w=>match wordSem.word_cmp cmp(Word v)(Word w)with
|Some true=>follow a b|Some false=>follow a c|None=>None end
|_,_=>None end
|_=>None end.
Lemma follows p a s r m t u:follow a p=Some(r,m) ->agrees a s ->
wordSem.evaluate(p,s)=(t,u) ->t<>Some wordSem.Error ->t<>Some wordSem.TimeOut ->t=r /\ agrees m u.
Proof.
revert a s r m t u;induction p using wordConvs.prog_nested_ind;
intros fa st rr mm res0 uu Check A E NE NT;cbn[follow]in Check;try discriminate Check.
all:try solve[rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E;
injection Check as <- <-;injection E as <- <-;auto].
all:try(injection Check as <- <-;rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E).
all:try solve[destruct(wordSem.clock st=?0);injection E as <- <-;[contradiction|split;[reflexivity|exact A]]].
all:try solve[destruct(wordSem.inst _ _)eqn:I;injection E as <- <-;[split;[reflexivity|eapply Yizq;eassumption]|contradiction]].
all:try solve[destruct(ALL_DISTINCT _)eqn:D;[destruct(wordSem.get_vars _ _)eqn:G|];injection E as <- <-;try contradiction;split;[reflexivity|eapply YhzH;eassumption]].
all:try solve[lazymatch type of E with context[match ?o with Some _=>_ |None=>_ end]=>destruct o end;injection E as <- <-;try contradiction;split;[reflexivity|apply Ycfj;[assumption|congruence]]].
- rewrite wev_seq in E.
destruct(follow fa p1)as[[[v|]b]|]eqn:L;try discriminate Check;
destruct(wordSem.evaluate(p1,st))as[res1 st1]eqn:B;
assert(G:res1<>Some wordSem.Error /\ res1<>Some wordSem.TimeOut)by
(split;intros ->;cbn in E;injection E as <- _;contradiction);
destruct(IHp1 _ _ _ _ _ _ L A B(proj1 G)(proj2 G))as[-> P].
+ cbn in E;injection E as <- <-;injection Check as <- <-;auto.
+ rewrite bool_decide_eq_true_2 in E by reflexivity;eapply IHp2;eassumption.
- destruct ri as[k|];[|discriminate Check].
lazymatch type of Check with context[match read fa ?j with _=>_ end]=>destruct(read fa j)eqn:X end;[|discriminate Check].
destruct(read fa k)eqn:Y;[|discriminate Check].
rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body wordSem.get_var_imm]in E.
rewrite(A _ _ X),(A _ _ Y)in E.
destruct(wordSem.word_cmp _ _ _)as[[]|]eqn:D;[eapply IHp1|eapply IHp2|discriminate Check];eassumption.
Qed.
End Count.
End QcAS.

Module QcAT.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QcoS.
Import QcRG QcAS.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition knows a i :=match read a 2 with Some w=>w2n w=?i|_=>false end.
Definition Yebd(i:N):facts:=update LN 2(Some(n2w i)).
Definition advances i p:bool:=
match follow(Yebd i)p with
|Some(Some(wordSem.Continue 0),m)=> (i<?24)&&knows m(i+1)
|Some(Some(wordSem.Break 0),_)=>i=?24
|_=>false end.
Definition ready names p:=match lookup 2(names:num_map unit)with
|Some _=>List.forallb(fun i=>advances(N.of_nat i)p) (List.seq O 25)
|None=>false end.
Fixpoint counted a p:bool:=match p with
|wordLang.Seq b c=>match b with
|wordLang.Loop names body _=>knows a 0 && ready names body
|_=>match follow a b with Some(None,m)=>counted m c|_=>false end end
|_=>false end.
End Count.

Definition permutation:=match List.find(fun e=>fst e=?156)WordPipeline.optimized with
|Some(_,(_,p))=>p|_=>wordLang.Skip end.
Lemma rounds_checked:counted LN permutation=true.
Proof. vm_compute;reflexivity. Qed.
End QcAT.

Module Qbs6.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.

 
Definition C:N:=64.
Definition rates3:Type:=(N*N*N)%type.
Definition charge(z:rates3) (r e:N) :=
N.max(snd z) (N.max(fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Definition levy(i:N):N:=0.
Section Segments.
Variable loop_charge:N.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee(p:wordLang.prog a)(ret raise cont br post:N):N:=
match p with
| wordLang.Seq l r=>fee l ret raise cont br(fee r ret raise cont br post)
| wordLang.If _ _ _ l r=>N.max(fee l ret raise cont br post)(fee r ret raise cont br post)
| wordLang.Loop _ b _=>loop_charge+fee b ret raise 0 post 0
| wordLang.Call None d _ _=>charge(extra d)ret raise
| wordLang.Call(Some(_,(_, (q,_))))d _ h=>charge(extra d) (fee q ret raise cont br post) (match h with None=>raise|Some(_, (t,_))=>fee t ret raise cont br post end)
| wordLang.Tick=>post-1
| wordLang.Raise _ => raise+2
| wordLang.ShareInst _ _ _=>post+ 2
| wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret
| _=>post end.

Fixpoint checked(p:wordLang.prog a)(r e c b k:N):bool:=
match p with
|wordLang.Seq x y=>checked x r e c b(fee y r e c b k)&& checked y r e c b k
|wordLang.If _ _ _ x y=>checked x r e c b k && checked y r e c b k
|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v+loop_charge-1 in
(fee x r e l k l<=?v)&& checked x r e l k l
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>checked q r e c b k && match h with None=>true|Some(_, (t,_))=>checked t r e c b k end
|_=>true end.
Fixpoint supported(p:wordLang.prog a) : bool :=
match p with
| wordLang.Break n|wordLang.Continue n=>n=?0
| wordLang.Call _ None _ _=>false
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q && match h with None=>true|Some(_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match Yaxv p with Some _=>true|None=>false end end.
End Segments.

Import QaZv.

Definition local(i:N):=if i=?156 then 1100 else if(i <? 64) || (i =? 90) || (i =? 91)then 0 else 2.
Definition pair {a} x i(p:wordLang.prog a):=let f:=fee(local i)x p in let k:=2*levy i in(k+f C 0 0 0 0,k+f 0 C 0 0 0,k+f 0 0 0 0 0).
Definition improve(a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a(fst t) (snd(snd t))))QaZv.measured_words)in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Fixpoint rates(n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) | Datatypes.S k=>improve(rates k)end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a(fst t) (snd(snd t))))QaZv.measured_words).
Definition premium(d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Import QcAT QcAS.
Definition YeHI(p:wordLang.prog 64):=match p with wordLang.Loop n q e=>Some(n,q,e)|_=>None end.
Fixpoint checked_path a(p:wordLang.prog 64)r e c b k:bool:=match p with
|wordLang.Seq x y=>let post:=fee 1100 premium y r e c b k in
match YeHI x with
|Some(n,q,_)=>let v:=fee 1100 premium q r e 0 post 0 in
knows a 0 && ready n q && (fee 1100 premium q r e v post v<=?v) &&
checked 1100 premium q r e v post v && checked 1100 premium y r e c b k
|None=>checked 1100 premium x r e c b post &&
match follow a x with Some(None,m)=>checked_path m y r e c b k|_=>false end end
|_=>false end.
Definition passes i p r e:=if i=?156 then checked_path LN p r e 0 0 0 else checked(local i)premium p r e 0 0 0.
Definition word_ok(t:N*(N*wordLang.prog 64)):bool:=
let p:=snd(snd t)in supported p && (bool_decide(pair premium(fst t)p = premium(Some(fst t)))) &&
passes(fst t)p C 0 && passes(fst t)p 0 C && passes(fst t)p 0 0.
Lemma word_checked:List.forallb word_ok QaZv.measured_words=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque final_table.
End Qbs6.

Module Qbi7.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.

Import QaZv Qbs6.
Definition lcount(n:nat):=Nat.min 22 n.
Fixpoint mark(n:nat) (p:wordLang.prog 64):wordLang.prog 64:=
match p with
|wordLang.Seq x y=>wordLang.Seq(mark n x)(mark n y)
|wordLang.If c r i x y=>wordLang.If c r i(mark n x)(mark n y)
|wordLang.Loop a x b=>wordLang.Loop a(wticks(lcount n) (mark n x))b
|wordLang.Call(Some(v,(l,(q,lab))))d a h=>
wordLang.Call(Some(v,(l,(mark n q,lab))))d a
(match h with None=>None|Some(j,(t,ls))=>Some(j,(mark n t,ls))end)
|_=>p end.
Definition rounds(i:N):nat:=if i=?156 then 550%nat else if(i <? 64) || (i =? 90) || (i =? 91)then O else 1%nat.
Lemma YgY2 i:local i=2*N.of_nat(rounds i).
Proof. unfold local,rounds;destruct(i=?156),((i <? 64) || (i =? 90) || (i =? 91));reflexivity. Qed.
Definition tag i p:=wticks(N.to_nat(levy i)) (mark(rounds i)p).
Definition stamped:=List.map(fun '(i,(k,p))=>(i,(k,tag i p)))measured_words.
Definition book:=fromAList stamped.
Lemma YhNp i k p:lookup i(fromAList measured_words)=Some(k,p) ->
lookup i book=Some(k,tag i p).
Proof.
unfold book,stamped;rewrite !lookup_fromAList;generalize measured_words.
induction l as[|[j[n q]]l IH];[discriminate|].
cbn[List.map ALOOKUP];destruct(decide(j=i))as[->|N];[intros[= -> ->];reflexivity|auto].
Qed.
End Qbi7.

Module Qa6k.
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



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import Qcpc Qcpd Qcpe.


Import QaNJ QbkK QcRD QbFd Qb1g.


Import QcAR.
Import Qbs6 Qbi7.
Fixpoint inside(n:nat) (p:stackLang.prog 64):stackLang.prog 64:=
match p with
|Seq x y=>Seq(inside n x)(inside n y)
|If c r i x y=>If c r i(inside n x)(inside n y)
|Loop x=>Loop(ticks n(inside n x))
|Call(Some(x,lab))d h=>Call(Some(inside n x,lab))d(match h with None=>None|Some(y,k)=>Some(inside n y,k)end)
|_=>p end.
Definition deploy(t:N*stackLang.prog 64):=
let '(i,p):=t in(i,match p with
|Seq h b=>Seq h(ticks(N.to_nat(levy i)) (inside(lcount(rounds i))b))
|_=>p end).
Definition ds:=List.map deploy QbFd.ds.
Definition raw:=QcAR.compile ds.
Definition allocated:=stack_alloc.compile(backend.data_conf baselineBackendConfig)raw.
Definition measured_removed:=stack_remove.compile false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location allocated.
Definition metered:=stack_names.compile YM4 measured_removed.
Lemma raw_eq:QcAR.compile ds=raw.
Proof. reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile(backend.data_conf baselineBackendConfig)raw=allocated.
Proof. reflexivity. Qed.
Lemma removed_eq:stack_remove.compile false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof. reflexivity. Qed.
Lemma renamed_eq:stack_names.compile YM4 measured_removed=metered.
Proof. reflexivity. Qed.
End Qa6k.

Module QcAU.
Import QbkK Qa6k.

Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. vm_cast_no_check(eq_refl(emitted StackNames.renamed)). Qed.
End QcAU.

Module QcRH.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QbkK Qa6k QcAU.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked : labels_ok measured_sections.
Proof. split;vm_compute;reflexivity. Qed.
Lemma guest_calling_convention :
EVERY(fun p => call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute;reflexivity. Qed.
Lemma guest_entry_pc : loc_to_pc 0 0 measured_sections = Some 0.
Proof. vm_compute;reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F)co save regs0 :
labSem.code s=measured_sections ->
ptr_reg s=10 -> len_reg s=11 -> ptr2_reg s=12 -> len2_reg s=13 -> link_reg s=1 ->
~failed s -> (forall i,FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in(cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save -> io_regs s n i k=None) ->
(forall k n,k IN save -> cc_regs s n k=None) ->
(forall x,x IN mem_domain s -> w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s -> w2n x MOD 8=0) ->
state_rel(make_init(fromAList metered)co regs0 save s)s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H;rewrite lookup_fromAList in H. split.
+ rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map,Forall_forall in A. exact(A _(ALOOKUP_In _ _ _ H)).
+ rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with |- _ /\ _ => split end;try assumption;try(rewrite link,len;discriminate);try(rewrite link,ptr;discriminate);
try(rewrite link,len2;discriminate);try(rewrite link,ptr2;discriminate).
+ intros i. destruct(co i)as[cfg[ps bs]]eqn:E. specialize(empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+ rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+ rewrite cod;exact(proj1(labels_ok_imp _ guest_labels_checked)).
+ unfold good_dimindex;vm_compute;auto.
Qed.
End QcRH.

Module Qce1.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import QbRr QbRs.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbRq.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaQi QaUX QbmH Qcfv QnM.
Import LabPrice Qbys QbMC Qcfu QbRp QaVO.
Local Opaque YPf Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QbDI QbgJ Qb4u QcK2 Qdgg QcRH QbkK Qa6k QcAU.
Definition guest_lab_start input ms :=
align_dm(align_sdm(make_init(machineConfig baselineSubmission) (sourceFfi input)bootstrapEndpoint
(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain ms measured_sections(lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w 3788(fun _=>(YPf,[])))).

Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite <- Sections.sections_eq. exact erased. Qed.


 
Theorem weighted_run_halts cost input ms ticks out u : YbZ7 cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->
YbKr input ms(YHc cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast & mem & ptr & dm & sdm & Hp & Hgis & Hshared & A2 & A4 & Ab & le & room & disj & B0 & B1 & B2 & B3 & B4 & bits & names & meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok & mmio & size).
destruct Yd1O as(_ & F & Sh).
assert(pos:lab_to_target.pos YPf=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaFy(filter_skip Sections.sections)nativeCode YPf Ycol)as P.
change(lab_to_target.pos YaFy)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YPf,[])) (labels YPf) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YPf,[]))
YaFy YPf ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact Yew2|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact Ycol|];split;[exact F|];
split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact Yew3|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
measured_sections filtered_same ticks out u run)as(layout & labs & check & machine & tie & v & halt & trace & light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _ => set(st:=s)in *;set(p:=pc)in *;set(aa:=a)in * end.
pose proof(Yehc cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine))
(Yew1 cost layout labs checked check))as covered.
destruct(YfiA cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt
ltac:(discriminate)mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps & ms' & B & done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qce1.

Module QcRI.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D QbkK Qa6k QcAU QcRH Qce1.
Local Opaque metered measured_sections.
Definition named_start input ms :=
stack_to_labProof.make_init(fromAList metered)stack_oracle(MAP(stack_names.find_name YM4) [2;3;4])YacW(guest_lab_start input ms).
Lemma named_start_related input ms : stack_to_labProof.state_rel(named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed;try reflexivity;try discriminate.
- change(~(1 IN YacW)). unfold YacW;rewrite <-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
Qed.
Lemma named_entry_location input ms : loc_to_pc 0 0(labSem.code(guest_lab_start input ms))=Some(pc(guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End QcRI.

Module QdWb.
Import Base.
Import alist sptree.
Import ZArith.
Import Qa87 Qbd7 QbVU Qbr3 Qck1 Qcv7 Qb4t.
Import Qa6k.
Open Scope Z_scope.

 
Definition guest_wdata : table_data := mk_data[
(0%N,body(Some(-35216)) (Some 2805) (Some 2824),None);
(1%N,body None None(Some 4),None);
(2%N,body None None(Some 4),None);
(4%N,body(Some 8)None(Some 11),None);
(5%N,body None(Some 9)None,None);
(6%N,body(Some 16)None None,None);
(64%N,body(Some(-35395)) (Some 2626) (Some 2645),None);
(65%N,body(Some(-35587)) (Some 2434) (Some 2453),None);
(66%N,body None(Some 0) (Some 12),None);
(67%N,body(Some 24)None None,None);
(68%N,body(Some(-14)) (Some 12) (Some 25),None);
(69%N,body(Some 5)None None,None);
(70%N,body(Some 7)None None,None);
(71%N,body(Some(-21)) (Some 7) (Some 20),None);
(72%N,body(Some 5)None None,None);
(73%N,body(Some 7)None None,None);
(74%N,body(Some(-22)) (Some 7) (Some 20),None);
(75%N,body(Some 5)None None,None);
(76%N,body(Some 7)None None,None);
(77%N,body(Some(-121))None None,None);
(78%N,body(Some(-122))None None,None);
(79%N,body(Some(-26))None None,None);
(80%N,body(Some(-45))None None,None);
(81%N,body(Some 14)None None,None);
(82%N,body(Some 30)None None,None);
(83%N,body(Some 14)None None,None);
(84%N,body(Some(-4))None None,None);
(85%N,body(Some 6)None None,None);
(86%N,body(Some(-2))None None,None);
(87%N,body(Some 4)None(Some 15),None);
(88%N,body(Some(-2))None None,None);
(89%N,body(Some(-3))None(Some 7),None);
(90%N,body(Some(-73)) (Some(-9)) (Some 7),None);
(91%N,body(Some(-35))None(Some(-14)),None);
(92%N,body(Some(-11))None None,None);
(93%N,body(Some(-11))None None,None);
(94%N,body(Some(-26)) (Some 3) (Some 15),None);
(95%N,body(Some(-20)) (Some 11) (Some 25),None);
(96%N,body(Some(-21)) (Some 11) (Some 25),None);
(97%N,body(Some(-46))None None,None);
(98%N,body(Some(-13)) (Some 14) (Some 29),None);
(99%N,body(Some(-10))None None,None);
(100%N,body(Some 1)None None,None);
(101%N,body(Some(-7))None None,None);
(102%N,body(Some(-48))None None,None);
(103%N,body(Some(-10))None None,None);
(104%N,body(Some(-18))None(Some 7),None);
(105%N,body(Some(-2))None None,Some(body(Some(-2))None None));
(106%N,body(Some(-21))None None,None);
(107%N,body(Some(-21))None None,None);
(108%N,body(Some(-21))None None,None);
(109%N,body(Some(-21))None None,None);
(110%N,body(Some(-10))None(Some 21),None);
(111%N,body(Some 5)None None,None);
(112%N,body(Some 5)None None,Some(body(Some 5)None None));
(113%N,body(Some 5)None None,Some(body(Some 5)None None));
(114%N,body(Some 5)None None,None);
(115%N,body(Some 0)None None,None);
(116%N,body(Some(-15))None None,Some(body(Some(-15))None None));
(117%N,body(Some(-95))None None,Some(body(Some(-95))None None));
(118%N,body(Some 35)None None,Some(body(Some 35)None None));
(119%N,body(Some(-9))None None,None);
(120%N,body(Some(-3))None(Some 7),None);
(121%N,body(Some(-3))None(Some 7),None);
(122%N,body(Some(-77))None None,None);
(123%N,body(Some(-45))None None,None);
(124%N,body(Some 49)None None,None);
(125%N,body(Some 18)None None,Some(body(Some 18)None None));
(126%N,body(Some(-43))None None,None);
(127%N,body(Some(-42))None(Some 8),None);
(128%N,body(Some(-52))None(Some 84),Some(body(Some(-55))None(Some 81)));
(129%N,body(Some(-1)) (Some(-38)) (Some 95),None);
(130%N,body(Some(-9)) (Some(-44)) (Some 91),None);
(131%N,body(Some 7) (Some(-30)) (Some 105),Some(body(Some 4) (Some(-33)) (Some 102)));
(132%N,body(Some 13)None None,None);
(133%N,body(Some 46) (Some 0) (Some 135),None);
(134%N,body(Some 61) (Some 14) (Some 150),None);
(135%N,body(Some 5) (Some(-49)) (Some 112),None);
(136%N,body(Some 31) (Some(-52)) (Some 167),None);
(137%N,body(Some(-123))None None,Some(body(Some(-123))None None));
(138%N,body(Some(-126))None(Some 7),None);
(139%N,body(Some(-119))None(Some 17),None);
(140%N,body(Some(-131))None(Some 41),None);
(141%N,body(Some(-2))None None,None);
(142%N,body(Some(-2))None None,None);
(143%N,body(Some(-8))None(Some 7),None);
(144%N,body(Some(-1))None(Some 8),None);
(145%N,body(Some(-4))None(Some 7),None);
(146%N,body(Some(-38))None(Some 7),Some(body(Some(-41))None(Some(-26))));
(147%N,body(Some(-13))None(Some 7),None);
(148%N,body(Some(-153))None(Some 32),None);
(149%N,body(Some(-12)) (Some 20) (Some 36),None);
(150%N,body(Some 45)None None,None);
(151%N,body(Some 17)None(Some 7),None);
(152%N,body(Some(-40))None(Some 7),None);
(153%N,body(Some(-253))None(Some 41),None);
(154%N,body(Some(-15))None(Some 7),None);
(155%N,body(Some 166) (Some 20) (Some 36),None);
(156%N,body(Some(-15624))None(Some 7),None);
(157%N,body(Some(-15691))None(Some 7),None);
(158%N,body(Some(-16066))None(Some 24),None);
(159%N,body None(Some(-1))None,None);
(160%N,body(Some(-98)) (Some(-27)) (Some 7),None);
(161%N,body(Some(-23)) (Some 3) (Some 7),None);
(162%N,body(Some(-39)) (Some 12) (Some 18),None);
(163%N,body(Some(-23)) (Some 3) (Some 7),None);
(164%N,body(Some(-36)) (Some(-16)) (Some 7),None);
(165%N,body(Some(-16)) (Some 5) (Some 26),None);
(166%N,body(Some(-38)) (Some 12) (Some 18),None);
(167%N,body(Some(-39)) (Some(-4)) (Some 7),None);
(168%N,body(Some(-3)) (Some(-73)) (Some 7),None);
(169%N,body(Some(-92)) (Some 5) (Some 19),None);
(170%N,body(Some(-117)) (Some 1) (Some 7),None);
(171%N,body(Some(-98)) (Some(-29)) (Some 7),None);
(172%N,body(Some(-48))None None,None);
(173%N,body(Some(-48))None None,None);
(174%N,body(Some(-3))None(Some 7),None);
(175%N,body(Some(-4))None(Some 7),None);
(176%N,body(Some(-14))None(Some 7),None);
(177%N,body(Some(-3))None(Some 7),None);
(178%N,body(Some(-13))None(Some(-3)),None);
(179%N,body(Some(-35))None(Some 7),None);
(180%N,body(Some(-16))None(Some(-5)),None);
(181%N,body(Some(-4))None(Some 7),None);
(182%N,body(Some(-25)) (Some 25) (Some 39),None);
(183%N,body(Some(-57)) (Some 20) (Some 34),None);
(184%N,body(Some(-48))None None,None);
(185%N,body(Some(-45))None None,None);
(186%N,body(Some(-45))None(Some 15),None);
(187%N,body(Some(-46))None(Some 15),None);
(188%N,body(Some 2) (Some 12) (Some 26),None);
(189%N,body(Some(-76)) (Some 24) (Some 39),None);
(190%N,body(Some 25) (Some 24) (Some 38),None);
(191%N,body(Some(-340)) (Some 34) (Some 47),None);
(192%N,body(Some(-63)) (Some(-7)) (Some 20),None);
(193%N,body(Some(-40))None(Some 19),None);
(194%N,body(Some(-38))None(Some 7),None);
(195%N,body(Some 2)None None,None);
(196%N,body(Some 2)None None,None);
(197%N,body(Some(-46))None None,None);
(198%N,body(Some(-42)) (Some 32) (Some 45),None);
(199%N,body(Some(-480)) (Some 27) (Some 42),None);
(200%N,body(Some(-512)) (Some 22) (Some 37),None);
(201%N,body(Some 2)None None,None);
(202%N,body(Some(-47))None(Some 13),None);
(203%N,body(Some(-116))None(Some 21),None);
(204%N,body(Some(-42))None(Some 17),None);
(205%N,body(Some(-23))None(Some 26),Some(body(Some(-26))None(Some 23)));
(206%N,body(Some(-52))None(Some 7),None);
(207%N,body(Some(-15))None(Some 3),None);
(208%N,body(Some(-22))None(Some 7),None);
(209%N,body(Some(-25))None(Some 4),None);
(210%N,body(Some(-33))None(Some 21),None);
(211%N,body(Some(-23))None(Some 7),None);
(212%N,body(Some(-100))None(Some 25),None);
(213%N,body(Some(-36))None(Some 18),None);
(214%N,body(Some(-24))None(Some 5),None);
(215%N,body(Some 5) (Some(-78)) (Some 141),None);
(216%N,body(Some 7) (Some(-47)) (Some 114),None);
(217%N,body(Some(-22)) (Some(-80)) (Some 136),None);
(218%N,body(Some(-20)) (Some(-78)) (Some 138),None);
(219%N,body(Some(-31))None(Some 23),None);
(220%N,body(Some 28)None None,None);
(221%N,body(Some 20)None None,None);
(222%N,body(Some(-55))None None,None);
(223%N,body(Some(-98))None(Some 7),None);
(224%N,body(Some(-69))None(Some 7),None);
(225%N,body(Some(-40))None(Some 25),None);
(226%N,body(Some(-105))None(Some 74),None);
(227%N,body(Some(-165)) (Some(-124)) (Some 100),None);
(228%N,body(Some(-39))None(Some 23),None);
(229%N,body(Some(-95))None(Some 21),None);
(230%N,body(Some 6)None(Some 24),None);
(231%N,body(Some(-34)) (Some(-130)) (Some 28),None);
(232%N,body(Some(-16177)) (Some 27) (Some 42),None);
(233%N,body(Some(-15)) (Some 27) (Some 33),None);
(234%N,body(Some 2241) (Some(-1)) (Some 15),None);
(235%N,body(Some(-212)) (Some(-87)) (Some 18),None);
(236%N,body(Some(-108))None(Some 23),None);
(237%N,body(Some(-330)) (Some 27) (Some 43),None);
(238%N,body(Some(-430)) (Some 39) (Some 56),None);
(239%N,body(Some(-640)) (Some 50) (Some 63),None);
(240%N,body(Some(-502)) (Some 33) (Some 51),None);
(241%N,body(Some(-235)) (Some 28) (Some 42),None);
(242%N,body(Some(-241)) (Some 25) (Some 41),None);
(243%N,body(Some(-530)) (Some 49) (Some 64),None);
(244%N,body(Some(-232))None(Some 18),None);
(245%N,body None(Some(-1))None,None);
(246%N,body(Some(-3))None(Some 6),None);
(247%N,body(Some 8)None(Some 17),None);
(248%N,body(Some(-14)) (Some(-37)) (Some 7),None);
(249%N,body(Some(-262)) (Some 214) (Some 227),None);
(250%N,body(Some(-4)) (Some(-70)) (Some 7),None);
(251%N,body(Some(-2)) (Some(-22)) (Some 7),None);
(252%N,body(Some(-65)) (Some 11) (Some 26),None);
(253%N,body(Some 241) (Some 83) (Some 95),None);
(254%N,body(Some(-297)) (Some 1) (Some 7),None);
(255%N,body(Some(-38)) (Some(-6)) (Some 21),None);
(256%N,body(Some(-164)) (Some 312) (Some 325),Some(body(Some(-167)) (Some 309) (Some 322)));
(257%N,body(Some(-1132)) (Some 27) (Some 42),None);
(258%N,body(Some(-313)) (Some(-76)) (Some 30),None);
(259%N,body(Some(-5353)) (Some 29) (Some 44),None);
(260%N,body(Some(-1257)) (Some 30) (Some 47),None);
(261%N,body(Some(-911)) (Some 30) (Some 47),None);
(262%N,body(Some(-919)) (Some 30) (Some 47),None);
(263%N,body(Some(-1028)) (Some 30) (Some 47),None);
(264%N,body(Some(-682)) (Some 30) (Some 47),None);
(265%N,body(Some(-457)) (Some 40) (Some 48),None);
(266%N,body(Some(-2750)) (Some 47) (Some 56),None);
(267%N,body(Some(-8847)) (Some 33) (Some 49),None);
(268%N,body(Some(-92))None(Some 19),None);
(269%N,body(Some(-81)) (Some 17) (Some 22),None);
(270%N,body(Some(-146)) (Some 30) (Some 35),None);
(271%N,body(Some(-139)) (Some 24) (Some 32),None);
(272%N,body(Some(-62)) (Some 17) (Some 22),None);
(273%N,body(Some(-37)) (Some 15) (Some 21),None);
(274%N,body(Some(-2247)) (Some 19) (Some 28),None);
(275%N,body(Some(-146)) (Some 37) (Some 46),None);
(276%N,body(Some(-431)) (Some 23) (Some 38),None);
(277%N,body(Some(-16478)) (Some 39) (Some 56),None);
(278%N,body(Some(-132)) (Some 0) (Some 15),None);
(279%N,body(Some(-56)) (Some(-12)) (Some 79),None);
(280%N,body(Some(-46)) (Some 0) (Some 93),None);
(281%N,body(Some 3) (Some(-2)) (Some 94),None);
(282%N,body(Some(-18)) (Some 26) (Some 40),None);
(283%N,body(Some(-29)) (Some 51) (Some 68),None);
(284%N,body(Some(-1)) (Some(-1)) (Some 15),None);
(285%N,body(Some(-32919)) (Some 2) (Some 84),None);
(286%N,body None(Some(-1))None,None);
(287%N,body(Some(-32168)) (Some 20) (Some 36),None);
(288%N,body(Some(-100))None None,None);
(289%N,body(Some(-124)) (Some 14) (Some 24),None);
(290%N,body(Some(-63))None None,None);
(291%N,body(Some(-43))None(Some 19),None);
(292%N,body(Some(-238)) (Some 27) (Some 41),None);
(293%N,body(Some(-109)) (Some(-8)) (Some 7),None);
(294%N,body(Some(-47))None(Some 25),None);
(295%N,body(Some 6) (Some 24) (Some 38),None);
(296%N,body(Some 21) (Some 30) (Some 41),Some(body(Some 18) (Some 27) (Some 38)));
(297%N,body(Some 17) (Some 28) (Some 40),Some(body(Some 14) (Some 25) (Some 37)));
(298%N,body(Some(-126)) (Some 20) (Some 36),None);
(299%N,body(Some 11)None None,None);
(300%N,body(Some(-19)) (Some 36) (Some 38),None);
(301%N,body(Some(-43)) (Some 35) (Some 40),None);
(302%N,body(Some(-28)) (Some 27) (Some 23),None);
(303%N,body(Some(-23)) (Some 40) (Some 41),None);
(304%N,body(Some 1) (Some 63) (Some 64),None);
(305%N,body(Some(-20)) (Some(-37)) (Some 22),None);
(306%N,body(Some(-36)) (Some(-26)) (Some 7),Some(body(Some(-39)) (Some(-29)) (Some(-27))));
(307%N,body(Some(-131)) (Some(-121)) (Some 21),None);
(308%N,body(Some 1) (Some 26) (Some 39),Some(body(Some(-2)) (Some 23) (Some 36)));
(309%N,body(Some(-25)) (Some 0) (Some 33),None);
(310%N,body(Some(-124)) (Some 0) (Some 30),None);
(311%N,body(Some(-127)) (Some 22) (Some 52),None);
(312%N,body(Some(-78)) (Some 45) (Some 54),None);
(313%N,body(Some(-13)) (Some 18) (Some 27),None);
(314%N,body(Some(-116)) (Some 48) (Some 57),None);
(315%N,body(Some(-32)) (Some 43) (Some 33),None);
(316%N,body(Some(-65)) (Some(-54)) (Some 7),None);
(317%N,body(Some(-4)) (Some(-24)) (Some 7),None);
(318%N,body(Some(-76)) (Some(-28)) (Some 7),None);
(319%N,body(Some(-50)) (Some(-3)) (Some 30),None);
(320%N,body(Some(-177)) (Some 13) (Some 43),None);
(321%N,body(Some(-6)) (Some 23) (Some 36),None);
(322%N,body(Some(-93)) (Some(-21)) (Some 18),None);
(323%N,body(Some(-8))None None,None);
(324%N,body(Some(-51)) (Some 23) (Some 39),None);
(325%N,body(Some(-3)) (Some(-11)) (Some 7),None);
(326%N,body(Some(-68))None(Some(-26)),None);
(327%N,body(Some(-4)) (Some(-48)) (Some 7),None);
(328%N,body(Some(-4)) (Some(-23)) (Some 7),None);
(329%N,body(Some(-2)) (Some(-48)) (Some 7),None);
(330%N,body(Some(-4)) (Some 0) (Some 12),None);
(331%N,body(Some(-120)) (Some(-14)) (Some 9),None);
(332%N,body(Some(-144)) (Some 43) (Some 58),None);
(333%N,body(Some(-466)) (Some 45) (Some 51),None);
(334%N,body(Some(-28))None(Some 38),None);
(335%N,body(Some(-81)) (Some 17) (Some 22),None);
(336%N,body(Some(-152)) (Some 25) (Some 32),None);
(337%N,body(Some(-142)) (Some 33) (Some 36),None);
(338%N,body(Some(-37)) (Some 15) (Some 21),None);
(339%N,body(Some(-62)) (Some 17) (Some 22),None);
(340%N,body(Some(-49)) (Some 15) (Some 21),None);
(341%N,body(Some(-37)) (Some 15) (Some 21),None);
(342%N,body(Some(-139)) (Some 14) (Some 31),None);
(343%N,body(Some(-144)) (Some 14) (Some 31),None);
(344%N,body(Some(-139)) (Some 14) (Some 31),None);
(345%N,body(Some(-1610)) (Some 0) (Some 16),None);
(346%N,body(Some(-1606)) (Some 10) (Some 26),None);
(347%N,body(Some 2)None None,None);
(348%N,body(Some 6)None None,None);
(349%N,body(Some 2)None None,None);
(350%N,body(Some 6)None None,None);
(351%N,body(Some 4)None None,None);
(352%N,body(Some 6)None None,None);
(353%N,body(Some 6)None None,None);
(354%N,body(Some(-8))None None,None);
(355%N,body(Some 2)None None,None);
(356%N,body(Some 3)None None,None);
(357%N,body(Some(-146)) (Some 37) (Some 46),None);
(358%N,body(Some(-122))None(Some 28),None);
(359%N,body(Some(-7))None(Some(-27)),None);
(360%N,body(Some(-39))None(Some 7),None);
(361%N,body(Some(-82))None(Some 22),None);
(362%N,body(Some(-41))None(Some 24),None);
(363%N,body(Some(-341))None(Some 44),None);
(364%N,body(Some(-39))None(Some 27),None);
(365%N,body(Some(-82)) (Some(-367)) (Some 42),None);
(366%N,body(Some(-55))None(Some 21),None);
(367%N,body(Some(-675)) (Some(-33)) (Some 34),None);
(368%N,body(Some(-685)) (Some(-43)) (Some 24),None);
(369%N,body(Some(-16057))None(Some 38),None);
(370%N,body(Some(-16716)) (Some(-11)) (Some 56),None);
(371%N,body(Some(-16725)) (Some(-20)) (Some 47),None);
(372%N,body(Some(-16725)) (Some(-20)) (Some 47),None);
(373%N,body(Some(-16725)) (Some(-20)) (Some 47),None);
(374%N,body(Some(-16725)) (Some(-20)) (Some 47),None);
(375%N,body(Some(-16725)) (Some(-20)) (Some 47),None);
(376%N,body(Some(-16725)) (Some(-20)) (Some 47),None);
(377%N,body(Some(-2)) (Some(-77)) (Some 7),None);
(378%N,body(Some(-319)) (Some(-31)) (Some 35),None);
(379%N,body(Some(-355)) (Some 31) (Some 44),None);
(380%N,body(Some(-16177)) (Some 27) (Some 42),None);
(381%N,body(Some(-16525)) (Some 36) (Some 50),None);
(382%N,body(Some(-16516)) (Some 45) (Some 57),None);
(383%N,body(Some(-46))None None,None);
(384%N,body(Some(-99))None(Some 21),None);
(385%N,body(Some(-276)) (Some(-100)) (Some 32),None);
(386%N,body(Some(-162)) (Some 27) (Some 41),None);
(387%N,body(Some(-148)) (Some 27) (Some 44),None);
(388%N,body(Some(-225)) (Some(-36)) (Some 28),None);
(389%N,body(Some(-48)) (Some(-59)) (Some 27),None);
(390%N,body(Some 5)None None,None);
(391%N,body(Some(-39)) (Some(-32)) (Some 7),None);
(392%N,body(Some(-222))None(Some 21),None);
(393%N,body(Some 20) (Some 34) (Some 43),None);
(394%N,body(Some 35) (Some 51) (Some 62),None);
(395%N,body(Some(-124)) (Some 23) (Some 38),None);
(396%N,body(Some(-51)) (Some 8) (Some 37),None);
(397%N,body(Some(-16180)) (Some 26) (Some 41),None);
(398%N,body(Some(-16185)) (Some 34) (Some 51),None);
(399%N,body(Some(-16187)) (Some 42) (Some 61),None);
(400%N,body(Some(-41)) (Some(-69)) (Some 33),None);
(401%N,body(Some(-16208)) (Some 50) (Some 72),None);
(402%N,body(Some(-23)) (Some(-93)) (Some 19),None);
(403%N,body(Some(-16214)) (Some 49) (Some 71),None);
(404%N,body(Some(-100)) (Some 9) (Some 38),None);
(405%N,body(Some(-86)) (Some 16) (Some 48),None);
(406%N,body(Some(-100)) (Some 9) (Some 38),None);
(407%N,body(Some(-86)) (Some 16) (Some 48),None);
(408%N,body(Some(-21)) (Some(-379)) (Some 21),None);
(409%N,body(Some(-46))None(Some 26),None);
(410%N,body(Some(-318)) (Some(-214)) (Some 33),None);
(411%N,body(Some(-37)) (Some(-102)) (Some 34),None);
(412%N,body(Some(-265))None(Some 31),None);
(413%N,body(Some(-105)) (Some 17) (Some 48),None);
(414%N,body(Some(-52)) (Some(-102)) (Some 32),None);
(415%N,body(Some(-89)) (Some 25) (Some 59),None);
(416%N,body(Some(-3))None(Some 7),None);
(417%N,body(Some(-105)) (Some 17) (Some 48),None);
(418%N,body(Some(-105)) (Some 17) (Some 48),None);
(419%N,body(Some(-213)) (Some(-21)) (Some 45),None);
(420%N,body(Some(-402)) (Some 23) (Some 54),None);
(421%N,body(Some(-40)) (Some(-154)) (Some 33),None);
(422%N,body(Some(-247)) (Some(-52)) (Some 44),None);
(423%N,body(Some(-229)) (Some(-9)) (Some 57),None);
(424%N,body(Some(-466)) (Some(-16)) (Some 44),None);
(425%N,body(Some(-51)) (Some 8) (Some 37),None);
(426%N,body(Some(-306)) (Some(-260)) (Some 35),None);
(427%N,body(Some(-965)) (Some 33) (Some 64),None);
(428%N,body(Some(-429)) (Some 28) (Some 63),None);
(429%N,body(Some(-421)) (Some 28) (Some 63),None);
(430%N,body(Some(-431)) (Some 24) (Some 59),None);
(431%N,body(Some(-16544)) (Some 26) (Some 40),None);
(432%N,body(Some(-39)) (Some(-80)) (Some 7),None);
(433%N,body(Some(-209)) (Some(-66)) (Some 24),None);
(434%N,body(Some(-12))None None,None);
(435%N,body(Some(-5)) (Some 25) (Some 39),None);
(436%N,body(Some(-21)) (Some 20) (Some 34),None);
(437%N,body(Some(-21)) (Some 10) (Some 23),None);
(438%N,body(Some(-59)) (Some 34) (Some 51),None);
(439%N,body(Some(-44)) (Some(-43)) (Some 31),None);
(440%N,body(Some(-29)) (Some(-26)) (Some 7),None);
(441%N,body(Some(-111)) (Some(-29)) (Some 47),None);
(442%N,body(Some(-100)) (Some(-34)) (Some 42),None);
(443%N,body(Some(-46)) (Some(-24)) (Some 46),None);
(444%N,body(Some(-92)) (Some(-29)) (Some 44),None);
(445%N,body(Some(-55)) (Some(-30)) (Some 44),None);
(446%N,body(Some(-39)) (Some(-35)) (Some 41),None);
(447%N,body(Some(-42)) (Some(-44)) (Some 32),None);
(448%N,body(Some(-37)) (Some(-42)) (Some 45),None);
(449%N,body(Some(-152)) (Some(-193)) (Some 33),None);
(450%N,body(Some(-263)) (Some(-293)) (Some 35),None);
(451%N,body(Some(-38))None(Some 7),None);
(452%N,body(Some(-38))None(Some 34),None);
(453%N,body(Some(-41))None(Some 33),None);
(454%N,body(Some(-79)) (Some(-235)) (Some 7),None);
(455%N,body(Some(-286)) (Some(-140)) (Some 17),None);
(456%N,body(Some(-19))None None,None);
(457%N,body(Some(-4)) (Some 17) (Some 27),None);
(458%N,body(Some(-34)) (Some 41) (Some 56),None);
(459%N,body(Some(-1052)) (Some 57) (Some 73),None);
(460%N,body(Some(-250)) (Some(-55)) (Some 7),None);
(461%N,body(Some(-80)) (Some(-21)) (Some 7),None);
(462%N,body(Some(-6))None None,None);
(463%N,body(Some(-9))None None,None);
(464%N,body(Some(-5))None(Some 7),None);
(465%N,body(Some 1)None(Some 17),None);
(466%N,body(Some 12)None(Some 28),None);
(467%N,body(Some(-31))None(Some 18),None);
(468%N,body(Some(-8))None None,None);
(469%N,body(Some(-19)) (Some(-7))None,None);
(470%N,body(Some(-10)) (Some(-6))None,None);
(471%N,body(Some 3) (Some(-44)) (Some 7),None);
(472%N,body(Some 22)None(Some 20),None);
(473%N,body(Some 7)None None,None);
(474%N,body(Some 20)None None,None);
(475%N,body(Some(-21)) (Some(-20))None,None);
(476%N,body(Some(-21)) (Some(-13)) (Some 7),None);
(477%N,body(Some(-13)) (Some(-2)) (Some 20),None);
(478%N,body(Some(-35)) (Some(-12)) (Some 10),None);
(479%N,body(Some(-12))None(Some 27),None);
(480%N,body(Some(-30))None(Some 25),None);
(481%N,body(Some(-19))None(Some 43),None);
(482%N,body(Some(-4)) (Some(-24)) (Some 7),None);
(483%N,body(Some(-39)) (Some(-27)) (Some 44),None);
(484%N,body(Some(-137))None(Some 7),None);
(485%N,body(Some(-174)) (Some 22) (Some 37),None);
(486%N,body(Some(-6))None None,None);
(487%N,body(Some(-128)) (Some 20) (Some 36),None);
(488%N,body(Some(-136)) (Some 15) (Some 31),None);
(489%N,body(Some(-340)) (Some 24) (Some 40),None);
(490%N,body(Some 9)None None,None);
(491%N,body(Some 6)None None,None);
(492%N,body(Some(-17)) (Some(-5))None,None);
(493%N,body(Some(-34))None(Some 31),None);
(494%N,body(Some(-51)) (Some 8) (Some 37),None);
(495%N,body(Some(-39))None(Some 41),None);
(496%N,body(Some(-16)) (Some 6) (Some 37),None);
(497%N,body(Some(-66)) (Some(-13)) (Some 13),None);
(498%N,body(Some(-54)) (Some(-13)) (Some 13),None);
(499%N,body(Some(-146)) (Some(-13)) (Some 13),None);
(500%N,body(Some(-60)) (Some(-13)) (Some 60),None);
(501%N,body(Some(-5)) (Some(-2)) (Some 104),None);
(502%N,body(Some(-44)) (Some(-13)) (Some 74),None);
(503%N,body(Some 10) (Some 13) (Some 119),None);
(504%N,body(Some(-61)) (Some(-13)) (Some 66),None);
(505%N,body(Some(-35)) (Some(-13)) (Some 121),None);
(506%N,body(Some(-299)) (Some(-13)) (Some 13),None);
(507%N,body(Some(-53)) (Some(-13)) (Some 13),None);
(508%N,body(Some(-86)) (Some(-13)) (Some 13),None);
(509%N,body(Some(-86)) (Some(-13)) (Some 13),None);
(510%N,body(Some(-86)) (Some(-13)) (Some 13),None);
(511%N,body(Some(-86)) (Some(-13)) (Some 13),None);
(512%N,body(Some(-67)) (Some(-13)) (Some 13),None);
(513%N,body(Some(-98)) (Some(-13)) (Some 13),None);
(514%N,body(Some(-47)) (Some(-13)) (Some 13),None);
(515%N,body(Some(-47)) (Some(-13)) (Some 13),None);
(516%N,body(Some(-47)) (Some(-13)) (Some 13),None);
(517%N,body(Some(-32)) (Some(-13)) (Some 13),None);
(518%N,body(Some(-46)) (Some(-13)) (Some 13),None);
(519%N,body(Some(-54)) (Some(-13)) (Some 13),None);
(520%N,body(Some(-54)) (Some(-13)) (Some 13),None);
(521%N,body(Some(-60)) (Some(-13)) (Some 13),None);
(522%N,body(Some(-153)) (Some(-13)) (Some 13),None);
(523%N,body(Some(-16174)) (Some(-13)) (Some 13),None);
(524%N,body(Some 22)None(Some 21),None);
(525%N,body(Some(-44)) (Some(-13)) (Some 13),None);
(526%N,body(Some(-77)) (Some(-13)) (Some 13),None);
(527%N,body(Some(-8)) (Some 2) (Some 23),None);
(528%N,body(Some(-8)) (Some 2) (Some 23),None);
(529%N,body(Some 3) (Some 2) (Some 14),None);
(530%N,body(Some(-51)) (Some(-13)) (Some 32),None);
(531%N,body(Some(-49)) (Some(-13)) (Some 26),None);
(532%N,body(Some(-96)) (Some(-13)) (Some 44),None);
(533%N,body(Some(-8)) (Some 2) (Some 23),None);
(534%N,body(Some(-53)) (Some(-13)) (Some 18),None);
(535%N,body(Some(-21)) (Some(-13)) (Some 13),None);
(536%N,body(Some(-198)) (Some(-7)) (Some 7),None);
(537%N,body(Some(-29)) (Some 5) (Some 16),None);
(538%N,body(Some 31)None None,None);
(539%N,body(Some 14) (Some 5) (Some 16),None);
(540%N,body(Some 0)None None,None);
(541%N,body(Some(-23)) (Some(-40))None,None);
(542%N,body(Some(-59)) (Some 2) (Some 14),None);
(543%N,body(Some(-14)) (Some 2) (Some 14),None);
(544%N,body(Some(-72)) (Some 2) (Some 14),None);
(545%N,body(Some(-9)) (Some 23) (Some 37),None);
(546%N,body(Some(-415)) (Some(-12)) (Some 14),None);
(547%N,body(Some(-259))None(Some 31),None);
(548%N,body(Some(-276)) (Some(-217)) (Some 31),None);
(549%N,body(Some(-647)) (Some(-13)) (Some 17),None);
(550%N,body(Some(-1365)) (Some 2) (Some 13),None);
(551%N,body(Some(-305)) (Some(-13)) (Some 13),None);
(552%N,body(Some(-355)) (Some 2) (Some 13),None);
(553%N,body(Some(-47)) (Some 2) (Some 22),None);
(554%N,body(Some(-168)) (Some(-13)) (Some 41),None);
(555%N,body(Some(-46)) (Some 2) (Some 23),None);
(556%N,body(Some(-47)) (Some 2) (Some 22),None);
(557%N,body(Some(-12)) (Some 2) (Some 14),None);
(558%N,body(Some(-201)) (Some 1) (Some 13),None);
(559%N,body(Some(-7)) (Some 2) (Some 24),None);
(560%N,body(Some(-68)) (Some(-10)) (Some 16),None);
(561%N,body(Some(-55)) (Some 6) (Some 34),None);
(562%N,body(Some(-8)) (Some 2) (Some 23),None);
(563%N,body(Some(-56)) (Some 5) (Some 33),None);
(564%N,body(Some(-11)) (Some 2) (Some 15),None);
(565%N,body(Some(-100)) (Some 25) (Some 59),None);
(566%N,body(Some(-178)) (Some(-13)) (Some 41),None);
(567%N,body(Some(-229)) (Some(-13)) (Some 16),None);
(568%N,body(Some(-8)) (Some 2) (Some 23),None);
(569%N,body(Some(-107)) (Some(-13)) (Some 13),None);
(570%N,body(Some(-195)) (Some(-13)) (Some 41),None);
(571%N,body(Some(-99)) (Some 17) (Some 52),None);
(572%N,body(Some 7)None None,None);
(573%N,body(Some(-12)) (Some 2) (Some 14),None);
(574%N,body(Some(-52)) (Some(-13)) (Some 13),None);
(575%N,body(Some(-62)) (Some 2) (Some 97),None);
(576%N,body(Some(-61)) (Some(-13)) (Some 13),None);
(577%N,body(Some(-47)) (Some 2) (Some 22),None);
(578%N,body(Some(-7)) (Some 2) (Some 24),None);
(579%N,body(Some(-7)) (Some 2) (Some 24),None);
(580%N,body(Some(-7)) (Some 2) (Some 24),None);
(581%N,body(Some(-7)) (Some 2) (Some 24),None);
(582%N,body(Some(-53)) (Some 2) (Some 14),None);
(583%N,body(Some(-7)) (Some 2) (Some 24),None);
(584%N,body(Some(-16296)) (Some 120) (Some 135),None);
(585%N,body(Some(-42)) (Some(-41)) (Some 24),None);
(586%N,body(Some(-24)) (Some(-12)) (Some 14),None);
(587%N,body None(Some(-12)) (Some 14),None);
(588%N,body(Some(-1516)) (Some 3) (Some 15),None);
(589%N,body(Some(-10))None(Some 15),None);
(590%N,body(Some(-33)) (Some(-138)) (Some 7),None);
(591%N,body(Some(-108)) (Some 34) (Some 71),None);
(592%N,body(Some(-121)) (Some 30) (Some 62),None);
(593%N,body(Some(-198)) (Some 46) (Some 62),None);
(594%N,body(Some(-108)) (Some 20) (Some 55),None);
(595%N,body(Some(-4)) (Some(-36)) (Some 7),None);
(596%N,body(Some(-448)) (Some 39) (Some 58),None);
(597%N,body(Some 38)None(Some 24),None);
(598%N,body(Some 176) (Some 464) (Some 487),None);
(599%N,body(Some 461) (Some 476) (Some 500),None);
(600%N,body(Some(-12)) (Some(-27)) (Some 14),None);
(601%N,body(Some(-52)) (Some 47) (Some 57),None);
(602%N,body(Some(-42)) (Some(-29)) (Some 7),None);
(603%N,body(Some 18) (Some 36) (Some 62),None);
(604%N,body(Some 18)None None,None);
(605%N,body(Some(-118)) (Some 51) (Some 70),None);
(606%N,body(Some(-48)) (Some 35) (Some 56),None);
(607%N,body(Some(-16704)) (Some(-15)) (Some 7),None);
(608%N,body(Some(-574)) (Some(-12)) (Some 54),None);
(609%N,body(Some 23)None None,None);
(610%N,body(Some(-38)) (Some 45) (Some 56),None);
(611%N,body(Some(-65))None(Some 22),None);
(612%N,body(Some(-59)) (Some 65) (Some 65),None);
(613%N,body(Some 12) (Some(-4)) (Some 10),None);
(614%N,body(Some(-16206)) (Some 30) (Some 45),None);
(615%N,body(Some(-32470)) (Some 32) (Some 47),None);
(616%N,body(Some(-114)) (Some 40) (Some 71),None);
(617%N,body(Some(-16508)) (Some 3) (Some 14),None);
(618%N,body(Some(-32654)) (Some 3) (Some 14),None);
(619%N,body(Some 44) (Some 150) (Some 148),None);
(620%N,body(Some(-81))None(Some 18),None);
(621%N,body(Some(-479)) (Some(-12)) (Some 14),None);
(622%N,body(Some(-376)) (Some(-12)) (Some 14),None);
(623%N,body(Some(-242)) (Some(-12)) (Some 14),None);
(624%N,body(Some(-247)) (Some(-12)) (Some 14),None);
(625%N,body(Some(-177)) (Some 23) (Some 39),None);
(626%N,body(Some 130) (Some 0) (Some 16),None);
(627%N,body(Some(-91))None None,None);
(628%N,body(Some(-8))None None,None);
(629%N,body(Some(-7))None None,None);
(630%N,body(Some(-3))None(Some 7),None);
(631%N,body(Some(-297))None(Some 31),None);
(632%N,body(Some 120) (Some 0) (Some 16),None);
(633%N,body(Some(-26))None None,None);
(634%N,body(Some(-313))None(Some 27),None);
(635%N,body(Some(-98))None None,None);
(636%N,body(Some(-48))None None,None);
(637%N,body(Some(-96))None None,None);
(638%N,body(Some(-39))None(Some 7),None);
(639%N,body(Some(-88))None(Some 21),None);
(640%N,body(Some(-42))None(Some 7),None);
(641%N,body(Some(-240)) (Some 41) (Some 55),None);
(642%N,body(Some(-40))None(Some 14),None);
(643%N,body(Some(-114))None(Some 22),None);
(644%N,body(Some(-17))None(Some 32),Some(body(Some(-20))None(Some 29)));
(645%N,body(Some(-63))None(Some 61),None);
(646%N,body(Some 125)None(Some 249),None);
(647%N,body(Some(-31))None(Some 23),None);
(648%N,body(Some 28)None None,None);
(649%N,body(Some 20)None None,None);
(650%N,body(Some(-97))None(Some 237),None);
(651%N,body(Some(-67))None(Some 164),None);
(652%N,body(Some(-197))None(Some 100),None);
(653%N,body(Some(-38))None(Some 176),None);
(654%N,body(Some 53)None(Some 408),None);
(655%N,body(Some(-27)) (Some 6) (Some 236),None);
(656%N,body(Some(-9)) (Some 19) (Some 110),None);
(657%N,body(Some 703) (Some 331) (Some 346),None);
(658%N,body(Some(-22))None(Some 27),None);
(659%N,body(Some(-107))None(Some 22),None);
(660%N,body(Some(-41))None(Some 18),None);
(661%N,body(Some(-38))None(Some 11),Some(body(Some(-41))None(Some 8)));
(662%N,body(Some(-26))None(Some 23),None);
(663%N,body(Some(-46))None(Some 3),None);
(664%N,body(Some(-30))None(Some 56),None);
(665%N,body(Some(-145))None(Some 28),None);
(666%N,body(Some(-107))None(Some 58),None);
(667%N,body(Some(-41))None(Some 18),None);
(668%N,body(Some(-199)) (Some 31) (Some 45),None);
(669%N,body(Some(-201)) (Some 29) (Some 44),None);
(670%N,body(Some(-24)) (Some(-3)) (Some 42),None);
(671%N,body(Some(-39)) (Some 31) (Some 48),None);
(672%N,body(Some(-39))None(Some 24),None);
(673%N,body(Some(-39))None(Some 19),None);
(674%N,body(Some(-40))None(Some 7),None);
(675%N,body(Some(-39))None(Some 17),None);
(676%N,body(Some(-54))None None,None);
(677%N,body(Some(-34))None None,None);
(678%N,body(Some(-113))None(Some 17),None);
(679%N,body(Some(-83))None(Some 18),None);
(680%N,body(Some(-259))None(Some 33),None);
(681%N,body(Some(-63))None None,None);
(682%N,body(Some(-906)) (Some 41) (Some 56),None);
(683%N,body(Some(-159)) (Some(-97)) (Some 23),None);
(684%N,body(Some(-626)) (Some 44) (Some 59),None);
(685%N,body(Some(-281)) (Some 58) (Some 73),None);
(686%N,body(Some(-159))None(Some 18),None);
(687%N,body(Some(-84))None(Some 18),None);
(688%N,body(Some(-40))None(Some 31),None);
(689%N,body(Some(-41))None(Some 7),None);
(690%N,body(Some(-35))None(Some 13),None);
(691%N,body(Some(-728)) (Some 28) (Some 44),None);
(692%N,body(Some(-114)) (Some(-72)) (Some 36),None);
(693%N,body(Some(-2245)) (Some 30) (Some 46),None);
(694%N,body(Some 503) (Some 588) (Some 723),None);
(695%N,body(Some(-47))None(Some 22),None);
(696%N,body(Some(-35)) (Some(-54)) (Some 22),None);
(697%N,body(Some(-154))None(Some 26),None);
(698%N,body(Some(-55)) (Some 28) (Some 44),None);
(699%N,body(Some(-43)) (Some 29) (Some 44),None);
(700%N,body(Some 363) (Some 729) (Some 745),None);
(701%N,body(Some(-209)) (Some 16) (Some 32),None);
(702%N,body(Some(-196)) (Some 17) (Some 33),None);
(703%N,body(Some 184) (Some 696) (Some 715),None);
(704%N,body(Some 8828) (Some 2) (Some 17),None);
(705%N,body(Some(-4))None None,None);
(706%N,body(Some 2)None None,Some(body(Some 2)None None));
(707%N,body(Some(-21))None None,None);
(708%N,body(Some(-2))None None,None);
(709%N,body(Some(-10))None None,None);
(710%N,body(Some 4)None(Some 26),None);
(711%N,body(Some(-37))None(Some 7),None);
(712%N,body(Some 17)None(Some 34),None);
(713%N,body(Some(-2))None(Some 20),None);
(714%N,body(Some(-69))None(Some 7),Some(body(Some(-72))None(Some(-50))));
(715%N,body(Some(-75))None(Some 1),None);
(716%N,body(Some(-45))None(Some 31),None);
(717%N,body(Some(-75))None(Some 1),None);
(718%N,body(Some(-11))None None,Some(body(Some(-11))None None));
(719%N,body(Some(-22))None(Some 7),None);
(720%N,body(Some 22)None(Some 41),None);
(721%N,body(Some(-18))None(Some 70),None);
(722%N,body(Some 8)None(Some 43),None);
(723%N,body(Some(-68))None(Some 14),Some(body(Some(-71))None(Some 11)));
(724%N,body(Some(-49))None(Some 14),None);
(725%N,body(Some 133)None(Some 7),None);
(726%N,body(Some 15)None(Some 32),None);
(727%N,body(Some 95)None(Some 126),None);
(728%N,body(Some(-150))None(Some 23),None);
(729%N,body(Some(-114))None(Some 15),None);
(730%N,body(Some(-115))None(Some 15),None);
(731%N,body(Some(-13))None None,None);
(732%N,body(Some 14)None None,None);
(733%N,body(Some 16)None(Some 30),None);
(734%N,body(Some 20)None(Some 26),None);
(735%N,body(Some 22)None(Some 64),None);
(736%N,body(Some 99)None(Some 100),None);
(737%N,body(Some 9)None(Some 15),None);
(738%N,body(Some 65)None(Some 66),None);
(739%N,body(Some(-33))None(Some 52),None);
(740%N,body(Some(-11))None(Some 84),None);
(741%N,body(Some 4)None(Some 10),None);
(742%N,body(Some(-123))None(Some 7),None);
(743%N,body(Some(-121))None(Some 41),None);
(744%N,body(Some(-270)) (Some 30) (Some 46),None);
(745%N,body(Some(-50))None(Some 39),None);
(746%N,body(Some(-114))None(Some 15),None);
(747%N,body(Some(-115))None(Some 15),None);
(748%N,body(Some(-235))None(Some 15),None);
(749%N,body(Some 80)None(Some 91),None);
(750%N,body(Some 72)None(Some 119),None);
(751%N,body(Some 311)None(Some 317),None);
(752%N,body(Some(-68)) (Some 31) (Some 63),None);
(753%N,body(Some(-316)) (Some 29) (Some 44),None);
(754%N,body(Some(-229)) (Some 29) (Some 102),None);
(755%N,body(Some(-114))None(Some 15),None);
(756%N,body(Some(-343))None(Some 27),None);
(757%N,body(Some(-355)) (Some 27) (Some 43),None);
(758%N,body(Some(-69)) (Some 192) (Some 207),None);
(759%N,body(Some(-80)) (Some 181) (Some 196),None);
(760%N,body(Some 207)None(Some 218),None);
(761%N,body(Some(-389)) (Some 43) (Some 76),None);
(762%N,body(Some 286)None(Some 376),None);
(763%N,body(Some(-606)) (Some 28) (Some 44),None);
(764%N,body(Some(-392)) (Some 38) (Some 56),None);
(765%N,body(Some(-681)) (Some 552) (Some 568),None);
(766%N,body(Some 100)None None,None);
(767%N,body(Some(-9))None None,None);
(768%N,body(Some(-114))None(Some 15),None);
(769%N,body(Some 47)None(Some 55),None);
(770%N,body(Some(-239))None(Some 80),None);
(771%N,body(Some 38)None(Some 39),None);
(772%N,body(Some(-161)) (Some 30) (Some 46),None);
(773%N,body(Some(-41))None(Some 97),None);
(774%N,body(Some(-145))None(Some 26),Some(body(Some(-148))None(Some 23)));
(775%N,body(Some 173)None(Some 215),None);
(776%N,body(Some(-325)) (Some 29) (Some 104),None);
(777%N,body(Some(-153)) (Some 40) (Some 58),Some(body(Some(-156)) (Some 37) (Some 55)));
(778%N,body(Some(-133))None(Some 15),None);
(779%N,body(Some 3)None None,None);
(780%N,body(Some(-114))None(Some 15),None);
(781%N,body(Some 84)None(Some 90),None);
(782%N,body(Some(-138)) (Some 29) (Some 210),None);
(783%N,body(Some(-109)) (Some(-11)) (Some 132),None);
(784%N,body(Some(-274)) (Some 30) (Some 57),None);
(785%N,body(Some(-113)) (Some 29) (Some 44),None);
(786%N,body(Some(-4)) (Some 28) (Some 82),Some(body(Some(-7)) (Some 25) (Some 79)));
(787%N,body(Some 324) (Some 294) (Some 369),None);
(788%N,body(Some(-689)) (Some 35) (Some 51),None);
(789%N,body(Some(-254)) (Some 40) (Some 69),None);
(790%N,body(Some 474) (Some 29) (Some 535),None);
(791%N,body(Some 472) (Some 31) (Some 476),None);
(792%N,body(Some(-485)) (Some 40) (Some 56),None);
(793%N,body(Some(-396)) (Some 40) (Some 56),None);
(794%N,body(Some(-8)) (Some(-21)) (Some 39),None);
(795%N,body(Some(-309))None(Some 30),None);
(796%N,body(Some(-483))None(Some 67),None);
(797%N,body(Some 13)None(Some 88),None);
(798%N,body(Some 70) (Some 29) (Some 261),None);
(799%N,body(Some(-541)) (Some 43) (Some 88),None);
(800%N,body(Some(-653)) (Some 30) (Some 45),None);
(801%N,body(Some(-1195)) (Some 29) (Some 160),None);
(802%N,body(Some(-255)) (Some 31) (Some 47),None);
(803%N,body(Some(-1368)) (Some 28) (Some 44),None);
(804%N,body(Some(-2820)) (Some 34) (Some 167),None);
(805%N,body(Some 79) (Some 15) (Some 51),None);
(806%N,body(Some 57) (Some 36) (Some 54),None);
(807%N,body(Some(-52))None(Some 21),None);
(808%N,body(Some(-2559)) (Some 30) (Some 46),None);
(809%N,body(Some 8834) (Some 11) (Some 28),None);
(810%N,body(Some 323) (Some 374) (Some 451),None);
(811%N,body(Some 136) (Some 163) (Some 184),None);
(812%N,body(Some 625) (Some 613) (Some 740),None);
(813%N,body(Some 287) (Some 314) (Some 339),None);
(814%N,body(Some(-82)) (Some 148) (Some 164),None);
(815%N,body(Some 86) (Some 117) (Some 163),None);
(816%N,body(Some 174) (Some 192) (Some 324),None);
(817%N,body(Some(-223)) (Some 28) (Some 44),None);
(818%N,body(Some 9834) (Some 8834) (Some 8849),None);
(819%N,body(Some(-8))None None,None);
(820%N,body(Some(-8))None None,None);
(821%N,body(Some 276) (Some 344) (Some 422),None);
(822%N,body(Some 18) (Some 62) (Some 84),None);
(823%N,body(Some 578) (Some 583) (Some 711),None);
(824%N,body(Some 169) (Some 213) (Some 239),None);
(825%N,body(Some(-170)) (Some 77) (Some 94),None);
(826%N,body(Some 40) (Some 88) (Some 135),None);
(827%N,body(Some 128) (Some 163) (Some 296),None);
(828%N,body(Some(-269)) (Some(-1)) (Some 16),None);
(829%N,body(Some(-46))None(Some 16),None);
(830%N,body(Some 20) (Some 17) (Some 36),None);
(831%N,body(Some(-246)) (Some 23) (Some 42),None);
(832%N,body(Some(-225)) (Some 17) (Some 33),None);
(833%N,body(Some(-409)) (Some 21) (Some 37),None);
(834%N,body(Some(-418)) (Some 5) (Some 16),None);
(835%N,body(Some(-220))None(Some 19),None);
(836%N,body(Some(-742)) (Some(-173)) (Some 31),None);
(837%N,body(Some 276) (Some 547) (Some 568),None);
(838%N,body(Some(-16099)) (Some 31) (Some 45),None);
(839%N,body(Some(-157)) (Some(-93)) (Some 19),None);
(840%N,body(Some(-129))None(Some 19),None);
(841%N,body(Some(-45))None None,None);
(842%N,body(Some(-164))None(Some 7),None);
(843%N,body(Some(-530)) (Some(-18)) (Some 19),None);
(844%N,body(Some(-17))None(Some 8),None);
(845%N,body(Some(-43)) (Some 24) (Some 108),None);
(846%N,body(Some(-49)) (Some 24) (Some 39),None);
(847%N,body(Some(-281)) (Some 38) (Some 48),None);
(848%N,body(Some(-1343)) (Some(-7)) (Some 7),None);
(849%N,body(Some(-45)) (Some(-16)) (Some 27),None);
(850%N,body(Some(-751)) (Some 42) (Some 60),None);
(851%N,body(Some 4)None(Some 21),None);
(852%N,body(Some(-231)) (Some 21) (Some 37),None);
(853%N,body(Some(-525)) (Some 42) (Some 59),None);
(854%N,body(Some(-33407)) (Some 27) (Some 43),None);
(855%N,body(Some(-8))None None,None);
(856%N,body(Some(-8))None None,None);
(857%N,body(Some(-5))None(Some 25),None);
(858%N,body(Some(-42)) (Some 7) (Some 26),None);
(859%N,body(Some(-126)) (Some 21) (Some 37),None);
(860%N,body(Some(-950)) (Some 39) (Some 58),None);
(861%N,body(Some(-1251)) (Some 37) (Some 56),None);
(862%N,body(Some(-377)) (Some 12) (Some 40),None);
(863%N,body(Some(-37622)) (Some 39) (Some 57),None);
(864%N,body(Some(-12)) (Some 21) (Some 37),None);
(865%N,body(Some(-476)) (Some 37) (Some 56),None);
(866%N,body(Some(-97)) (Some 28) (Some 41),None);
(867%N,body(Some(-5142)) (Some 33) (Some 47),None);
(868%N,body(Some(-26327)) (Some 28) (Some 44),None);
(869%N,body(Some(-109910)) (Some 16) (Some 32),None);
(870%N,body(Some(-109904)) (Some 27) (Some 43),None);
(871%N,body(Some(-109898)) (Some 38) (Some 54),None);
(872%N,body(Some(-109892)) (Some 49) (Some 65),None);
(873%N,body(Some(-109886)) (Some 60) (Some 76),None);
(874%N,body(Some(-109880)) (Some 71) (Some 87),None);
(875%N,body(Some(-109874)) (Some 82) (Some 98),None);
(876%N,body(Some(-109868)) (Some 93) (Some 109),None);
(877%N,body(Some 77) (Some 106) (Some 122),None)
]None.

Theorem guest_wtable_checked : YbVO Ybsc(Z.of_N 14)guest_wdata Qa6k.metered=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem guest_wentry_checked : YcdK 14 guest_wdata 0 2810=true.
Proof. vm_compute;reflexivity. Qed.
End QdWb.

Module QdWc.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.

Import QaZx.

Import Qcfl.


Import QbVU QbgJ Qbr3 Qb4t Qck1 Qcv7 QbkK Qa6k QcAU QdWb.
Import ZArith.
Open Scope N_scope.


 
Lemma renamed_halts {c F} : halt_assum F c(fromAList metered).
Proof. eapply Ygch. rewrite lookup_fromAList. vm_compute. reflexivity. Qed.
Lemma word_flatten_finish {c F} (s:stackSem.state 64 c F)wr out :
code s=fromAList metered -> YSP wr out ->
let r:=OPTION_MAP gc.compile_result wr in
halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt(code s) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1).
Proof.
intros code_ok result. destruct wr as[[|ret v| | | | | |]|];cbn[YSP]in result;try contradiction.
all: lazymatch type of result with _ /\ _ => destruct result as[-> ->];right;exists 1;split; [reflexivity|];split;[reflexivity|rewrite code_ok;exact renamed_halts]
| _ => subst out;left;reflexivity end.
Qed.

Local Opaque metered.
Definition weighted_entry_rate(c F:Type) (cost:work 64->N) (R B:N) : Prop :=
forall(s1:stackSem.state 64 c F)r s2 t1 out,
code s1=fromAList metered ->
(forall i,FST(SND(compile_oracle s1 i))=[]) -> evaluate(Call None(inl 0)None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc 0 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt(code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ YHc cost(labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.

Theorem guest_weighted_entry_table {c F} W R d B :
YbVO W(Z.of_N R)d metered=true -> YcdK R d 0 B=true ->
weighted_entry_rate c F(YoC W)R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact(YhoU W R d metered B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.

 
Theorem guest_weighted_entry_tight {c F} : weighted_entry_rate c F(YoC Ybsc)14 2810.
Proof. exact(guest_weighted_entry_table Ybsc 14 guest_wdata 2810 guest_wtable_checked guest_wentry_checked). Qed.

Theorem stack_to_lab_at_weight {c F} cost R B(s:stackSem.state 64 c F) (t:labSem.state 64 c F)limit out :
weighted_entry_rate c F cost R B ->
code s=fromAList metered -> (forall i,FST(SND(compile_oracle s i))=[]) ->
state_rel s t -> loc_to_pc 0 0(labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit /\ evaluate(Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YSP wr out) ->
exists ticks u,labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
YHc cost(labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start(fuel & wr & v & bound & exec & result).
destruct(rate(set_clock fuel s)_ v(labSem.set_clock fuel t)out cod empty exec
(state_rel_with_clock fuel s t related)start(word_flatten_finish(set_clock fuel s)wr out cod result))
as(ticks & u & run & trace & total).
exists ticks,u. split;[exact run|].
change(YHc cost(labSem.set_clock ticks t)<=R*(fuel-clock v)+B)in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End QdWc.

Module QdWd.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA QbkL QaMa QaNI QaZx.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbkN QbBX Q0M QbmH QnM Qaj QfX Qbas Qbjd.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbFj QbDI.

Import QbTQ QbgJ Qbr3 Qb4t Qb4u Qc59 Qce1 QdWc QcRI.
Definition renamed_run input ms out fuel : Prop := exists wr v,
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YSP wr out.
Definition covered_starts(P:_ -> _ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> P input ms out.
Definition renamed_run_budget limit : Prop :=
covered_starts(fun input ms out=>exists fuel,fuel<=limit /\ renamed_run input ms out fuel).

 
Definition native_rate x y : Prop := forall input ms out fuel,
target_state_rel riscvTarget bootstrapEndpoint ms -> renamed_run input ms out fuel -> YbKr input ms(x*fuel+y).

Theorem certificate_at_native_rate x y limit : native_rate x y -> renamed_run_budget limit ->
Certificate(YT6 baselineSubmission(23077+(x*limit+y))) (finite(23077+(x*limit+y))).
Proof.
intros rate runs. apply YfYG;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct(runs input gas out events src covered ms R)as(fuel & bound & run).
apply(YdHg input ms(x*fuel+y));[|exact(rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.



 
Theorem weighted_native_rate cost R B : YbZ7 cost=true ->
weighted_entry_rate lab_to_target.config HostMemory cost R B -> native_rate R B.
Proof.
intros checked rate input ms out fuel Rel(wr & v & run & outcome).
destruct(stack_to_lab_at_weight cost R B(named_start input ms) (guest_lab_start input ms)fuel out rate eq_refl(fun _=>eq_refl)
(named_start_related input ms) (named_entry_location input ms)
(ex_intro _ fuel(ex_intro _ wr(ex_intro _ v(conj(N.le_refl _) (conj run outcome))))))
as(ticks & u & exec & total).
exact(YdHg input ms _ _ total(weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.

Theorem guest_native_rate : native_rate 14 2810.
Proof. exact(weighted_native_rate(YoC Ybsc)14 2810 Yf43 guest_weighted_entry_tight). Qed.

 
Definition weighted_score limit := 23077+(14*limit+2810).
Theorem weighted_run_certificate limit : renamed_run_budget limit ->
Certificate(YT6 baselineSubmission(weighted_score limit)) (finite(weighted_score limit)).
Proof. exact(certificate_at_native_rate 14 2810 limit guest_native_rate). Qed.
End QdWd.

Module QcRJ.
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



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import Qcpc Qcpd Qcpe.


Import QaNJ QbkK QcRD QbFd Qb1g.

Import Qa6k.
Lemma reachable_metered : YcyH 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F)oracle rename_oracle bm space fuel r u :
let removed := stack_namesProof.make_init YM4(fromAList measured_removed)rename_oracle s in
let before := make_init_any YGt YBK bm space oracle false(asm.addr_offset ac)YxY(fromAList allocated)removed in
discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location oracle allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList metered ->
compile_oracle s=(I ## (stack_names.compile YM4 ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None(inl bvl_to_bvi.InitGlobals_location)None,set_clock fuel before)=(r,u) -> r<>Some Error ->
exists v,evaluate(Call None(inl 0)None,set_clock(fuel+1)s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct(YeZN 6 YGt YBK bm space YxY bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac)allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate)empty run ok)
as(v & exec & trace).
rewrite <-renamed_eq in code_ok.
destruct(YeKL YM4 measured_removed rename_oracle s 0(fuel+1)r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec)as(w & named & events).
exists w;split; [exact named|now rewrite events].
Qed.
End QcRJ.

Module Qdgn.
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

Section Init.
Context {a:N} {c ffi_t:Type}.
Local Ltac stk_fields :=
cbn[regs fp_regs store stack stack_space memory mdomain sh_mdomain bitmaps compile
compile_oracle code_buffer data_buffer gc_fun use_stack use_store use_alloc clock code
ffi ffi_save_regs be
set_regs set_fp_regs set_store_fld set_stack set_stack_space set_memory set_mdomain
set_sh_mdomain set_bitmaps set_compile set_compile_oracle set_code_buffer
set_data_buffer set_gc_fun set_use_stack set_use_store set_use_alloc set_clock set_code
set_ffi set_ffi_save_regs set_be
set_var set_fp_var set_store empty_env dec_clock unset_var I fst snd]in *.
Lemma YjgB i(s : state a c ffi_t)k :
inst i(set_code k s) = OPTION_MAP(fun s => set_code k s) (inst i s).
Proof.
assert(W : forall e,word_exp(set_code k s)e = word_exp s e)by(apply word_exp_cong;reflexivity).
assert(V : forall xs,get_vars xs(set_code k s) = get_vars xs s).
{ induction xs as[|x0 xs IH];cbn; [reflexivity|]. rewrite IH;reflexivity. }
assert(M : forall x y,mem_store x y(set_code k s) = OPTION_MAP(fun s => set_code k s) (mem_store x y s)).
{ intros;unfold mem_store;stk_fields. destruct(classical_dec _);reflexivity. }
destruct i as[| | x | m r[ad w] | f]; [| | destruct x | destruct m | destruct f];
cbn[inst];unfold assign;rewrite ?W, ?V;try reflexivity;
unfold get_var,mem_load,get_fp_var;stk_fields;
repeat(rewrite ?M;cbn[option_map];
match goal with
| |- context[match ?x with _ => _ end] => destruct x eqn:?;cbn beta iota zeta
end);
first[reflexivity | cbn[option_map]in *;congruence].
Qed.
Fixpoint independent(p:prog a) :=
match p with
| Seq l r | If _ _ _ l r => independent l && independent r
| Inst _ | Skip => true
| LocValue _ i j => (i =? 1)%N && (j =? 0)%N
| _ => false end.
Lemma Yjbb : forall(prog0:prog a) (st:state a c ffi_t)t k,
evaluate(prog0,st)=(None,t) -> independent prog0=true ->
loc_check k(1%N,0%N) ->
evaluate(prog0,set_code k st)=(None,set_code k t).
Proof.
induction prog0;intros st t k H Hn L;cbn[independent]in Hn;try discriminate;
rewrite evaluate_eqn in H |- *;cbn[evaluate_body]in H |- *.
- injection H as <-;reflexivity.
- rewrite YjgB. destruct(inst i st); [injection H as <-;reflexivity|discriminate].
- apply andb_prop in Hn as[Hn1 Hn2]. rewrite !fix_clock_evaluate in *.
destruct(evaluate(prog0_1,st))as[[r|]s1]eqn:E1;[discriminate|].
rewrite(IHprog0_1 st s1 k E1 Hn1 L). now apply IHprog0_2.
- apply andb_prop in Hn as[Hn1 Hn2].
replace(get_var_imm r(set_code k st))with(get_var_imm r st)by(destruct r;reflexivity).
change(get_var n(set_code k st))with(get_var n st).
destruct(get_var n st), (get_var_imm r st);try discriminate.
destruct(wordSem.word_cmp c0 w w0)as[[]|];try discriminate.
+ now apply IHprog0_1.
+ now apply IHprog0_2.
- apply andb_prop in Hn as[E F]. apply N.eqb_eq in E,F;subst.
destruct(classical_dec _)in H;[|discriminate].
destruct(classical_dec _);[injection H as <-;reflexivity|contradiction].
Qed.
End Init.
End Qdgn.

Module QdWe.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QbkK Qce1 QbFd QaZv QcRJ Qa6k Qdgn.

Local Opaque metered ds measured_removed allocated.

Lemma YhZq :
EVERY(fun '(n,p) => andb(stackProps.reg_bound p YxY) (backend_common.stack_num_stubs <=? n+1)%N)allocated.
Proof. vm_compute;reflexivity. Qed.
End QdWe.

Module QdWf.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QbkK Qce1 QcRI QbFd QaZv QcRJ Qa6k Qdgn QdWe.

Local Opaque metered ds measured_removed allocated.
Definition removed_start input ms :=
stack_namesProof.make_init YM4(fromAList measured_removed)stack_oracle(named_start input ms).
Lemma YeZO input ms :
removed_start input ms = stackSem.set_code(fromAList measured_removed) (Qbox.removed_start input ms).
Proof.
unfold removed_start,Qbox.removed_start,named_start,QcAP.named_start.
unfold Qce1.guest_lab_start,Qb05.guest_lab_start.
generalize QcRH.measured_sections QcRE.measured_sections.
generalize(fromAList metered) (fromAList QbRd.metered)
(fromAList measured_removed) (fromAList Qbyo.measured_removed).
abstract(intros;reflexivity).
Qed.
Lemma YfUb : 1 IN sptree.domain(fromAList measured_removed).
Proof.
rewrite <-Qa6k.removed_eq. generalize allocated.
abstract(intros a;apply sptree.domain_lookup;eexists;rewrite sptree.lookup_fromAList;reflexivity).
Qed.
Lemma YiVu(s:stackSem.state 64 lab_to_target.config HostMemory) :
stack_removeProof.discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location stack_oracle Qbyo.allocated s ->
stack_removeProof.discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location stack_oracle allocated(stackSem.set_code(fromAList measured_removed)s).
Proof.
intros H. destruct H as
(_ & OR & CO & _ & SP & _ & SAVE & ST & STO & AL & LIMIT).
unfold stack_removeProof.discharge_these.
split;[exact YhZq|]. split;[exact OR|]. split;[exact CO|].
split;[rewrite Qa6k.removed_eq;reflexivity|]. split;[exact SP|].
split.
- exact YfUb.
- exact(conj SAVE(conj ST(conj STO(conj AL LIMIT)))).
Qed.
Lemma named_discharge input ms :
stack_removeProof.discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location stack_oracle allocated(removed_start input ms).
Proof.
rewrite YeZO. apply YiVu,Qbox.named_discharge.
Qed.
Import Qdgh.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these(removed_start input ms)bitmaps 0.
Proof.
intro R. rewrite YeZO. generalize(Qbox.removed_memory_setup input ms R).
generalize(Qbox.removed_start input ms). abstract(intros s H;exact H).
Qed.

Definition allocated_start input ms :=
stack_removeProof.make_init_any YGt YBK bitmaps 0 stack_oracle false(asm.addr_offset ac)
YxY(fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms := Qa2z.guest_raw_input stack_oracle(allocated_start input ms).

Lemma YkA1(t:stackSem.state 64 lab_to_target.config HostMemory)cd cd' k g off reg bm co :
stack_removeProof.init_reduce g false off reg cd bm 0 co(stackSem.set_code k t) =
stackSem.set_code cd(stack_removeProof.init_reduce g false off reg cd' bm 0 co t).
Proof.
unfold stack_removeProof.init_reduce.
assert(Eregs:stackSem.regs(stackSem.set_code k t)=stackSem.regs t)by reflexivity. rewrite Eregs.
assert(Efp_regs:stackSem.fp_regs(stackSem.set_code k t)=stackSem.fp_regs t)by reflexivity. rewrite Efp_regs.
assert(Ememory:stackSem.memory(stackSem.set_code k t)=stackSem.memory t)by reflexivity. rewrite Ememory.
assert(Esh_mdomain:stackSem.sh_mdomain(stackSem.set_code k t)=stackSem.sh_mdomain t)by reflexivity. rewrite Esh_mdomain.
assert(Ecompile:stackSem.compile(stackSem.set_code k t)=stackSem.compile t)by reflexivity. rewrite Ecompile.
assert(Ecode_buffer:stackSem.code_buffer(stackSem.set_code k t)=stackSem.code_buffer t)by reflexivity. rewrite Ecode_buffer.
assert(Egc_fun:stackSem.gc_fun(stackSem.set_code k t)=stackSem.gc_fun t)by reflexivity. rewrite Egc_fun.
assert(Eclock:stackSem.clock(stackSem.set_code k t)=stackSem.clock t)by reflexivity. rewrite Eclock.
assert(Effi:stackSem.ffi(stackSem.set_code k t)=stackSem.ffi t)by reflexivity. rewrite Effi.
assert(Effi_save_regs:stackSem.ffi_save_regs(stackSem.set_code k t)=stackSem.ffi_save_regs t)by reflexivity. rewrite Effi_save_regs.
assert(Ebe:stackSem.be(stackSem.set_code k t)=stackSem.be t)by reflexivity. rewrite Ebe.
cbv beta iota zeta delta[stackSem.set_code stackSem.regs stackSem.fp_regs stackSem.store stackSem.stack stackSem.stack_space stackSem.memory stackSem.mdomain stackSem.sh_mdomain stackSem.bitmaps stackSem.compile stackSem.compile_oracle stackSem.code_buffer stackSem.data_buffer stackSem.gc_fun stackSem.use_stack stackSem.use_store stackSem.use_alloc stackSem.clock stackSem.ffi stackSem.ffi_save_regs stackSem.be].
reflexivity.
Qed.
Lemma Yjfc(t:stackSem.state 64 lab_to_target.config HostMemory)k :
Qa2z.guest_raw_input stack_oracle(stackSem.set_code k t)=Qa2z.guest_raw_input stack_oracle t.
Proof. destruct t;reflexivity. Qed.
Lemma recover(t:stackSem.state 64 lab_to_target.config HostMemory)cd cd' k :
Qa2z.guest_raw_input stack_oracle(stack_removeProof.init_reduce YGt false(asm.addr_offset ac)YxY cd bitmaps 0 stack_oracle(stackSem.set_code k t)) =
Qa2z.guest_raw_input stack_oracle(stack_removeProof.init_reduce YGt false(asm.addr_offset ac)YxY cd' bitmaps 0 stack_oracle t).
Proof.
rewrite(YkA1 t cd cd' k). apply Yjfc.
Qed.
Lemma YkLH input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
compiled_stack_start input ms = Qbox.compiled_stack_start input ms.
Proof.
intros R.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v & opt & _).
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(Qbox.named_discharge input ms) (Qbox.removed_memory_setup input ms R)))as(w & old & _).
unfold compiled_stack_start,Qbox.compiled_stack_start,allocated_start,Qbox.allocated_start,stack_removeProof.make_init_any.
rewrite opt,old.
destruct(stackSem.evaluate(stack_remove.init_code YGt YBK YxY,Qbox.removed_start input ms))as[[r|]t]eqn:E.
{ unfold stack_removeProof.make_init_opt in old. rewrite E in old;discriminate. }
assert(L:stackSem.loc_check(fromAList measured_removed) (1,0)).
{ left. split;[reflexivity|exact YfUb]. }
pose proof(Yjbb _ _ _ _ E ltac:(vm_compute;reflexivity)L)as T.
rewrite <-YeZO in T.
rewrite(QbqA.YdQF _ _ _ _ _ _ _ _ _ _ _ _ T opt),
(QbqA.YdQF _ _ _ _ _ _ _ _ _ _ _ _ E old).
exact(recover t(fromAList allocated) (fromAList Qbyo.allocated) (fromAList measured_removed)).
Qed.
End QdWf.

Module Qdgo.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.

 
Definition C:N:=64.
Definition rates3:Type:=(N*N*N)%type.
Definition charge(z:rates3) (r e:N) :=
N.max(snd z) (N.max(fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Section Segments.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee(p:wordLang.prog a)(ret raise cont br post:N):N:=
match p with
| wordLang.Seq l r=>fee l ret raise cont br(fee r ret raise cont br post)
| wordLang.If _ _ _ l r=>N.max(fee l ret raise cont br post)(fee r ret raise cont br post)
| wordLang.Loop _ b _=>fee b ret raise 0 post 0
| wordLang.Call None d _ _=>charge(extra d)ret raise
| wordLang.Call(Some(_,(_, (q,_))))d _ h=>charge(extra d) (fee q ret raise cont br post) (match h with None=>raise|Some(_, (t,_))=>fee t ret raise cont br post end)
| wordLang.Tick=>post-1
| wordLang.Raise _ => raise+2
| wordLang.ShareInst _ _ _=>post+ 2
| wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret
| _=>post end.

Fixpoint checked(p:wordLang.prog a)(r e c b k:N):bool:=
match p with
|wordLang.Seq x y=>checked x r e c b(fee y r e c b k)&& checked y r e c b k
|wordLang.If _ _ _ x y=>checked x r e c b k && checked y r e c b k
|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v-1 in
(fee x r e l k l<=?v)&& checked x r e l k l
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>checked q r e c b k && match h with None=>true|Some(_, (t,_))=>checked t r e c b k end
|_=>true end.
Fixpoint supported(p:wordLang.prog a) : bool :=
match p with
| wordLang.Break n|wordLang.Continue n=>n=?0
| wordLang.Call _ None _ _=>false
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q && match h with None=>true|Some(_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match Yaxv p with Some _=>true|None=>false end end.
End Segments.


Definition pair {a} x(p:wordLang.prog a):=(fee x p C 0 0 0 0,fee x p 0 C 0 0 0,fee x p 0 0 0 0 0).
Definition improve(a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a(snd(snd t))))WordPipeline.optimized)in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Fixpoint rates(n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) | Datatypes.S k=>improve(rates k)end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a(snd(snd t))))WordPipeline.optimized).
Definition premium(d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t)in supported p && (bool_decide(pair premium p = premium(Some(fst t)))) &&
checked premium p C 0 0 0 0 && checked premium p 0 C 0 0 0 && checked premium p 0 0 0 0 0.
Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque final_table.
End Qdgo.

Module Qbvx.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qdgo.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition short(z:option(wordSem.result a)):=match z with
|Some(wordSem.Break n)|Some(wordSem.Continue n)=>n=0|_=>True end.
Definition due(nr ex co br post:N) (r:option(wordSem.result a)):=match r with
| None=>post | Some(wordSem.Exception _ _)=>ex
| Some(wordSem.Result _ _)=>nr | Some(wordSem.Break _)=>br |Some(wordSem.Continue _)=>co
| _=>0 end.
Definition paid ac p s nr ex co br post:Prop:=
exists k,Ytx k ac(p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) -> short r /\
2*k+due nr ex co br post r+wordSem.clock u<=fee premium p nr ex co br post+wordSem.clock s.
Variables nr ex co br:N.
Lemma seq_paid ac p q s post:
paid ac p s nr ex co br(fee premium q nr ex co br post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u nr ex co br post) ->
paid ac(wordLang.Seq p q)s nr ex co br post.
Proof.
intros(k & B & L)H.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- exists(YaD8 p s k(fun _=>0));split.
+ apply sequence_simulation;[exact B|intros ? X;congruence].
+ specialize(L _ _ eq_refl);unfold YaD8;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as <- <-.
cbn[fee];destruct z;cbn[due]in *;intuition lia.
- destruct(H _ eq_refl)as(j & D & J).
exists(YaD8 p s k(fun _=>j));split.
+ apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as <-;exact D].
+ specialize(L _ _ eq_refl);unfold YaD8;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn[fee due]in *;intuition lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s nr ex co br post -> paid ac q s nr ex co br post -> paid ac(wordLang.If cmp reg ri p q)s nr ex co br post.
Proof.
intros(k & B & L)(j & D & J).
exists(Ya2z cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold Ya2z;rewrite wordSem.evaluate_eqn in R;cbn[wordSem.evaluate_body]in R;cbn[fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as <- _;cbn[due short];split;[exact Logic.I|lia]].
- specialize(L _ _ R);intuition lia.
- specialize(J _ _ R);intuition lia.
Qed.
End Credit.
End Qbvx.

Module Qbyp.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition shift d s:=wordSem.set_clock(wordSem.clock s+d)(wordSem.set_code book s).
Definition good(r:option(wordSem.result 64)):=r<>Some wordSem.Error /\r<>Some wordSem.TimeOut.
Definition track ac p s r u d b:=forall pad,
wordSem.evaluate(p,shift(d+pad)s)=(r,shift pad u) /\ Ytx b ac(p,shift(d+pad)s).
Definition paid ac l p s nr ex co br post:Prop:=
forall r u,wordSem.evaluate(p,s)=(r,u) -> good r -> short r /\
exists d b,track ac(mark l p)s r u d b /\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=fee(2*N.of_nat l)premium p nr ex co br post+wordSem.clock s.
Lemma sequence ac p q s u v r d b e j:
track ac p s None u d b ->track ac q u r v e j ->
track ac(wordLang.Seq p q)s r v(d+e) (b+j).
Proof.
intros P Q pad;rewrite <-N.add_assoc;destruct(P(e+pad))as[A B];destruct(Q pad)as[D E].
split;[rewrite wev_seq,A;exact D|].
pose proof(sequence_simulation ac p q(shift(d+(e+pad))s)b(fun _=>j)B)as S.
unfold YaD8 in S;rewrite A in S;apply S;intros x H;injection H as <-;exact E.
Qed.
Lemma prefix ac p s u r d b n: track ac p s r u d b ->
track ac(wticks n p)s r u(N.of_nat n+d)b.
Proof.
intros T;induction n;[exact T|]. rewrite Nat2N.inj_succ.
replace(N.succ(N.of_nat n)+d)with(1+(N.of_nat n+d))by lia.
change b with(0+b). cbn[wticks];eapply sequence;[|exact IHn].
intro pad;split;[|apply YdcE]. rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body].
assert(Z:wordSem.clock(shift(1+pad)s)<>0)by(change(wordSem.clock s+(1+pad)<>0);lia).
rewrite(proj2(N.eqb_neq _ _)Z). unfold shift,wordSem.dec_clock;ws_fields.
replace(wordSem.clock s+(1+pad)-1)with(wordSem.clock s+pad)by lia;reflexivity.
Qed.
Variables nr ex co br post:N.
Lemma seq_paid ac l p q s:
paid ac l p s nr ex co br(fee(2*N.of_nat l)premium q nr ex co br post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac l q u nr ex co br post) ->
paid ac l(wordLang.Seq p q)s nr ex co br post.
Proof.
intros P Q r v R G;rewrite wev_seq in R.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- injection R as <- <-;destruct(P _ _ E G)as[H[d[b[T L]]]];split;[assumption|].
exists d,b;split;[|destruct z;exact L].
intro pad;destruct(T pad)as[A B];cbn[mark];split;[rewrite wev_seq,A;reflexivity|].
pose proof(sequence_simulation ac(mark l p)(mark l q)(shift(d+pad)s)b(fun _=>0)B)as S.
unfold YaD8 in S;rewrite A in S;apply S;intros;congruence.
- destruct(P _ _ E ltac:(split;discriminate))as[_[d[b[T L]]]].
destruct(Q _ eq_refl _ _ R G)as[H[e[j[U V]]]];split;[assumption|].
exists(d+e),(b+j);split;[exact(sequence _ _ _ _ _ _ _ _ _ _ _ T U)|cbn[fee due]in *;lia].
Qed.
End Credit.
End Qbyp.

Module QbRe.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma Yemo nm s x d:wordSem.cut_state nm s=Some x ->
wordSem.cut_state nm(shift d s)=Some(shift d x).
Proof.
unfold wordSem.cut_state. change(wordSem.locals(shift d s))with(wordSem.locals s).
destruct(wordSem.cut_env _ _);[intros[= <-];reflexivity|discriminate].
Qed.
Lemma Yc9x s d:wordSem.clock s<>0 ->
wordSem.dec_clock(shift d s)=shift d(wordSem.dec_clock s).
Proof.
intro H;unfold shift,wordSem.dec_clock;ws_fields.
replace(wordSem.clock s+d-1)with(wordSem.clock s-1+d)by lia;reflexivity.
Qed.
Lemma YgYP ac names p en s x r u b j:
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
Ytx b ac(p,x) ->
(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
Ytx j ac(wordLang.Loop names p en,wordSem.dec_clock u)) ->
Ytx(b+if wordSem.cont_loop r then if wordSem.clock u=?0 then 0 else j else 0)
ac(wordLang.Loop names p en,s).
Proof.
intros X U B J;pose proof(loop_step ac names p en s(fun _=>b)(fun _=>j))as H.
unfold Ybun in H;rewrite X in H;cbn beta iota in H;rewrite U in H.
apply H.
- intros y Y;injection Y as <-;exact B.
- intros y q v Y V;injection Y as <-;rewrite U in V;injection V as <- <-;exact J.
Qed.
Lemma another ac names p en s x r u z v d b e j:
wordSem.cut_state(names,LN)s=Some x ->track ac p x r u d b ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
track ac(wordLang.Loop names p en)(wordSem.dec_clock u)z v e j ->
track ac(wordLang.Loop names p en)s z v(d+e)(b+j).
Proof.
intros X T R N J pad;rewrite <-N.add_assoc.
destruct(T(e+pad))as[A B];destruct(J pad)as[E F1].
pose proof(Yemo _ _ _(d+(e+pad))X)as Y.
assert(Z:(wordSem.clock(shift(e+pad)u)=?0)=false)by(apply N.eqb_neq;change(wordSem.clock u+(e+pad)<>0);lia).
split.
- rewrite wev_loop,Y,A,R,Z,Yc9x by exact N;exact E.
- pose proof(YgYP ac names p en _ _ _ _ b j Y A B)as K;rewrite R,Z in K.
apply K;intros;rewrite Yc9x by exact N;exact F1.
Qed.
Lemma last ac names p en s x r u z v d b:
wordSem.cut_state(names,LN)s=Some x ->track ac p x r u d b ->wordSem.cont_loop r=false ->
(if bool_decide(r=Some(wordSem.Break 0))then wordSem.cut_state(en,LN)u=Some v /\z=None
else v=u /\ z=wordSem.exit_loop r) ->
track ac(wordLang.Loop names p en)s z v d b.
Proof.
intros X T R End0 pad;destruct(T pad)as[A B].
pose proof(Yemo _ _ _(d+pad)X)as Y.
split.
- rewrite wev_loop,Y,A,R. destruct(bool_decide _)eqn:D;destruct End0 as[L ->].
+ rewrite(Yemo _ _ _ pad L);reflexivity.
+ now rewrite L.
- pose proof(YgYP ac names p en _ _ _ _ b 0 Y A B)as K;rewrite R,N.add_0_r in K;apply K;discriminate.
Qed.
End Credit.
End QbRe.

Module QcAV.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QbRe.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition Yb9b l(ret:option(list N*(wordLang.cutsets*(wordLang.prog 64*(N*N))))) :=
match ret with None=>None|Some(v,(a,(q,b)))=>Some(v,(a,(mark l q,b)))end.
Definition Ybsg l(h:option(N*(wordLang.prog 64*(N*N)))) :=
match h with None=>None|Some(v,(q,b))=>Some(v,(mark l q,b))end.
Lemma YhTH l ret dest args h:
supported(wordLang.Call ret dest args h:wordLang.prog 64)=true ->
mark l(wordLang.Call ret dest args h)=wordLang.Call(Yb9b l ret)dest args(Ybsg l h).
Proof. destruct ret as[[v[a[q b]]]|];[reflexivity|destruct h,dest;first[reflexivity|discriminate]]. Qed.
Lemma YhTG ret dest args h s z v:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->good z ->
wordSem.clock s<>0 /\ exists p x r u,call_child ret dest args h s=Some(p,x) /\
wordSem.evaluate(p,x)=(r,u) /\ good r.
Proof.
intros E[G T];wev E;unfold call_child.
destruct(wordSem.get_vars args s);[|injection E as <- _;contradiction].
destruct(wordSem.bad_dest_args dest args);[injection E as <- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[p sz]]|];[|injection E as <- _;contradiction].
destruct ret as[[vs[live[q[a b]]]]|].
- destruct(_ || _)%bool;[injection E as <- _;contradiction|].
destruct(wordSem.cut_envs _ _);[|injection E as <- _;contradiction].
destruct(wordSem.clock s=?0)eqn:Z;[injection E as <- _;contradiction|].
split;[now apply N.eqb_neq|]. rewrite wordSem.fix_clock_evaluate in E.
match type of E with context[wordSem.evaluate(?a,?x)]=>destruct(wordSem.evaluate(a,x))as[r u]eqn:R;exists a,x,r,u end.
split;[reflexivity|];split;[exact R|];split;intro X;subst r;injection E as <- _;contradiction.
- destruct(bool_decide _);[|injection E as <- _;contradiction].
destruct(wordSem.clock s=?0)eqn:Z;[injection E as <- _;contradiction|].
split;[now apply N.eqb_neq|]. match type of E with context[wordSem.evaluate(?a,?x)]=>destruct(wordSem.evaluate(a,x))as[r u]eqn:R;exists a,x,r,u end.
split;[reflexivity|];split;[exact R|];split;intro X;subst r;injection E as <- _;contradiction.
Qed.
Lemma YgEk s d:wordSem.pop_env(shift d s)=option_map(shift d)(wordSem.pop_env s).
Proof.
unfold wordSem.pop_env;change(wordSem.stack(shift d s))with(wordSem.stack s).
destruct(wordSem.stack s)as[|[m a b[[n k]|]]xs];reflexivity.
Qed.
Lemma YfUj l h es ys sz s d:wordSem.clock s<>0 ->
wordSem.call_env ys sz(wordSem.push_env es(Ybsg l h)(wordSem.dec_clock(shift d s)))=
shift d(wordSem.call_env ys sz(wordSem.push_env es h(wordSem.dec_clock s))).
Proof.
intro Z;rewrite Yc9x by exact Z.
destruct h as[[v[q[a b]]]|];cbn[Ybsg];unfold wordSem.push_env;
change(wordSem.permute(shift d(wordSem.dec_clock s)))with(wordSem.permute(wordSem.dec_clock s));
destruct(wordSem.env_to_list _ _);reflexivity.
Qed.
End Credit.
End QcAV.

Module QcRK.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QcAV QbRe.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma YfX0 i xs ss ys p sz:
wordSem.find_code(Some i)xs(fromAList measured_words)ss=Some(ys,(p,sz)) ->
wordSem.find_code(Some i)xs book ss=Some(ys,(tag i p,sz)).
Proof.
unfold wordSem.find_code;destruct(lookup i(fromAList measured_words))as[[k q]|]eqn:E;[|discriminate].
rewrite(YhNp _ _ _ E);destruct(LENGTH xs=?k);[intros[= <- <- <-];reflexivity|discriminate].
Qed.
Lemma YhmL args d s:wordSem.get_vars args(shift d s)=wordSem.get_vars args s.
Proof. induction args;[reflexivity|cbn[wordSem.get_vars];rewrite IHargs;reflexivity]. Qed.
Lemma Yh1k l ret i args h s p x d:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
call_child ret(Some i)args h s=Some(p,x) ->
call_child(Yb9b l ret)(Some i)args(Ybsg l h)(shift d s)=Some(tag i p,shift d x).
Proof.
intros M Z E;unfold call_child in *.
rewrite YhmL.
destruct(wordSem.get_vars args s)as[xs|];[|discriminate].
change(wordSem.code(shift d s))with book.
change(wordSem.state_stack_size(shift d s))with(wordSem.state_stack_size s).
rewrite M in E.
destruct(wordSem.find_code _ _ _ _)as[[ys[q sz]]|]eqn:K;[|discriminate].
pose proof(YfX0 _ _ _ _ _ _ K)as U.
destruct ret as[[vs[live[a[b g]]]]|];cbn[Yb9b wordSem.add_ret_loc]in U|-*;rewrite U.
- change(wordSem.locals(shift d s))with(wordSem.locals s);destruct(wordSem.cut_envs _ _);[|discriminate].
injection E as <- <-;rewrite YfUj by exact Z;reflexivity.
- injection E as <- <-;rewrite Yc9x by exact Z;reflexivity.
Qed.
Lemma YiOA l ret h r u d:
YIn(Yb9b l ret)(Ybsg l h)r(shift d u)=
option_map(fun '(q,y)=>(mark l q,shift d y))(YIn ret h r u).
Proof.
destruct ret as[[vs[live[q lab]]]|],h as[[v[b labs]]|],r as[[| | | | | | |]|];
cbn[Yb9b Ybsg YIn];try reflexivity;
rewrite YgEk;destruct(wordSem.pop_env u);reflexivity.
Qed.
End Credit.
End QcRK.

Module QdWg.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QcAV QbRe QcRK.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma step_call l ret i args h s p x r u z v d e pad:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
call_child ret(Some i)args h s=Some(p,x) ->
wordSem.evaluate(p,x)=(r,u) ->
wordSem.evaluate(tag i p,shift d x)=(r,shift e u) ->
wordSem.evaluate(wordLang.Call ret(Some i)args h,s)=(z,v) ->good z ->
(YIn ret h r u=None -> e=pad) ->
(forall q y,YIn ret h r u=Some(q,y) ->
wordSem.evaluate(mark l q,shift e y)=(z,shift pad v)) ->
wordSem.evaluate(wordLang.Call(Yb9b l ret)(Some i)args(Ybsg l h),shift d s)=(z,shift pad v).
Proof.
intros M Z X E E1 P[G _]Eq K;unfold call_child in X;wev P;rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body].
rewrite YhmL. destruct(wordSem.get_vars args s)as[xs|];[|discriminate].
destruct(wordSem.bad_dest_args _ _);[injection P as <- _;contradiction|].
rewrite M in P,X.
destruct(wordSem.find_code _ _ _ _)as[[ys[q sz]]|]eqn:Y;[|discriminate].
pose proof(YfX0 _ _ _ _ _ _ Y)as U.
change(wordSem.code(shift d s))with book.
change(wordSem.state_stack_size(shift d s))with(wordSem.state_stack_size s).
assert(Z1:(wordSem.clock(shift d s)=?0)=false)by(apply N.eqb_neq;change(wordSem.clock s+d<>0);lia).
destruct ret as[[vs[live[a[b g]]]]|];cbn[Yb9b wordSem.add_ret_loc]in U|-*;rewrite U.
- destruct(_ || _)%bool;[injection P as <- _;contradiction|].
change(wordSem.locals(shift d s))with(wordSem.locals s).
destruct(wordSem.cut_envs _ _)as[envs|];[|discriminate].
injection X as <- <-.
rewrite(proj2(N.eqb_neq _ _)Z),wordSem.fix_clock_evaluate,E in P.
rewrite Z1,wordSem.fix_clock_evaluate,YfUj by exact Z;rewrite E1.
destruct r as[[loc vals|loc val| | | | | |]|];try solve[rewrite(Eq eq_refl);injection P as <- <-;first[contradiction|reflexivity]].
+ destruct(_ || _)%bool;[injection P as <- _;contradiction|].
rewrite YgEk;cbn[YIn]in K;destruct(wordSem.pop_env u)as[y|];[|injection P as <- _;contradiction].
cbn[option_map];change(wordSem.locals(shift e y))with(wordSem.locals y).
destruct(bool_decide _);[exact(K _ _ eq_refl)|injection P as <- _;contradiction].
+ destruct h as[[hv[handler[lab1 lab2]]]|];[|rewrite(Eq eq_refl);injection P as <- <-;reflexivity].
cbn[Ybsg];destruct(negb _);[injection P as <- _;contradiction|].
change(wordSem.locals(shift e u))with(wordSem.locals u).
destruct(bool_decide _);[exact(K _ _ eq_refl)|injection P as <- _;contradiction].
- destruct(bool_decide(h=None))eqn:H;[|injection P as <- _;contradiction].
apply bool_decide_spec in H;subst h;cbn[Ybsg];rewrite bool_decide_eq_true_2 by reflexivity.
injection X as <- <-.
rewrite(proj2(N.eqb_neq _ _)Z),E in P.
rewrite Z1,Yc9x by exact Z.
change(wordSem.call_env ys sz(shift d(wordSem.dec_clock s)))with(shift d(wordSem.call_env ys sz(wordSem.dec_clock s))).
rewrite E1,(Eq eq_refl).
destruct(wordSem.bad_fun_return r);injection P as <- <-;first[contradiction|reflexivity].
Qed.
End Credit.
End QdWg.

Module QdWh.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QcAV QbRe QcRK QdWg.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma YhiC ac l ret i args h s p x r u z v d b e j:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
supported(wordLang.Call ret(Some i)args h)=true ->
call_child ret(Some i)args h s=Some(p,x) ->
wordSem.evaluate(p,x)=(r,u) ->track ac(tag i p)x r u d b ->
wordSem.evaluate(wordLang.Call ret(Some i)args h,s)=(z,v) ->good z ->
(YIn ret h r u=None -> e=0) ->
(forall q y,YIn ret h r u=Some(q,y) ->track ac(mark l q)y z v e j) ->
track ac(mark l(wordLang.Call ret(Some i)args h))s z v(d+e)(b+j).
Proof.
intros M Z S X E T P G Eq K pad;rewrite YhTH by exact S;rewrite <-N.add_assoc.
destruct(T(e+pad))as[A B].
split.
- eapply step_call;[exact M|exact Z|exact X|exact E|exact A|exact P|exact G| |].
+ intro H;now rewrite(Eq H).
+ intros q y H;exact(proj1(K q y H pad)).
- pose proof(Yh1k l _ _ _ _ _ _ _(d+(e+pad))M Z X)as U.
apply YaTF.
+ intros q y F1 _;rewrite U in F1;injection F1 as <- <-;exact B.
+ intros q y r1 u1 w t F1 _ F2 F3;rewrite U in F1;injection F1 as <- <-.
rewrite A in F2;injection F2 as <- <-;rewrite YiOA in F3.
destruct(YIn ret h r u)as[[w1 t1]|]eqn:Y;[|discriminate].
injection F3 as <- <-;exact(proj2(K _ _ eq_refl pad)).
Qed.
End Credit.
End QdWh.

Module QdWi.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qdgo.
Import Qbvx.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Variables nr ex co br post:N.
Lemma call_path_credit ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match YIn ret h r u with
| None=>v=u /\ short z /\ due nr ex co br post z<=
match r with
| Some(wordSem.Result _ _)=>match ret with None=>nr|Some _=>0 end
| Some(wordSem.Exception _ _)=>match ret,h with Some _,Some _=>0|_,_=>ex end
| _=>0 end
| Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct(wordSem.get_vars args s)as[xs|]; [|discriminate C0].
destruct(wordSem.bad_dest_args dest args); [injection parent as <- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[q ss]]|]; [|discriminate C0].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_ || _)%bool; [injection parent as <- _;contradiction|].
destruct(wordSem.cut_envs live(wordSem.locals s))as[envs|]; [|discriminate C0].
injection C0 as <- <-. rewrite(proj2(N.eqb_neq _ _)nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as[[loc vals|loc val| | | | | |]|];cbn[YIn];try(injection parent as <- <-;first[contradiction|repeat split;try reflexivity;exact Logic.I]).
+ destruct(_ || _)%bool; [injection parent as <- _;contradiction|].
destruct(wordSem.pop_env u)as[y|]; [|injection parent as <- _;contradiction].
destruct(bool_decide _); [exact parent|injection parent as <- _;contradiction].
+ destruct h as[[hv[handler[lab1 lab2]]]|]; [|injection parent as <- <-;repeat split;try reflexivity;exact Logic.I].
destruct(negb _); [injection parent as <- _;contradiction|].
destruct(bool_decide _); [exact parent|injection parent as <- _;contradiction].
- injection C0 as <- <-. destruct(bool_decide _); [|injection parent as <- _;contradiction].
rewrite(proj2(N.eqb_neq _ _)nz),body in parent.
destruct r as[[| | | | | | |]|];injection parent as <- <-;try contradiction;repeat split;try reflexivity;exact Logic.I.
Qed.

Lemma miss ret dest args h s z v:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->short z /\ due nr ex co br post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct(wordSem.get_vars args s);[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct(wordSem.bad_dest_args dest args);[injection R as <- _;split;[exact Logic.I|reflexivity]|].
destruct(wordSem.find_code _ _ _)as[[ys[q ss]]|];[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_ || _)%bool;[injection R as <- _;split;[exact Logic.I|reflexivity]|].
destruct(wordSem.cut_envs live(wordSem.locals s));[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;split;[exact Logic.I|reflexivity]|discriminate].
- destruct(bool_decide _);[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;split;[exact Logic.I|reflexivity]|discriminate].
Qed.
End Credit.
End QdWi.

Module QcoT.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QcAV QbRe QcRK QdWh QdWi.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition YbVX(d:option N) (r:option(wordSem.result 64)) (b c:N) :=
match r with
|Some(wordSem.Result _ _)=>b+C<=fst(fst(premium d))+c
|Some(wordSem.Exception _ _)=>b+C<=snd(fst(premium d))+c
|_=>b<=snd(premium d)+c end.
Lemma YhYV ac p x i r u:
pair premium i p=premium(Some i) ->
paid ac(rounds i)p x C 0 0 0 0 ->paid ac(rounds i)p x 0 C 0 0 0 ->paid ac(rounds i)p x 0 0 0 0 0 ->
wordSem.evaluate(p,x)=(r,u) ->good r ->
exists d k,track ac(tag i p)x r u d k /\ YbVX(Some i)r(2*(d+k)+wordSem.clock u) (wordSem.clock x).
Proof.
intros P A B D E G.
destruct(A _ _ E G)as[_[a1[k1[T1 L1]]]];destruct(B _ _ E G)as[_[a2[k2[T2 L2]]]];destruct(D _ _ E G)as[_[a3[k3[T3 L3]]]].
unfold YbVX;rewrite <-P;unfold pair;rewrite YgY2.
destruct r as[[| | | | | | |]|];cbn[due fst snd]in *.
1:exists(N.of_nat(N.to_nat(levy i))+a1),k1;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
1:exists(N.of_nat(N.to_nat(levy i))+a2),k2;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
all:exists(N.of_nat(N.to_nat(levy i))+a3),k3;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
Qed.
Variable l:nat.
Variables nr ex co br post:N.
Lemma cont_fee ret dest args h r u q y b ck :
YIn ret h r u=Some(q,y) ->YbVX dest r b ck ->
b+fee(2*N.of_nat l)premium q nr ex co br post<=fee(2*N.of_nat l)premium(wordLang.Call ret dest args h)nr ex co br post+1+ck.
Proof.
unfold YIn. destruct ret as[[vs[live[k labels]]]|],r as[[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros[= <- _];cbn[fee YbVX];unfold charge;lia.
- destruct h as[[v[p lab]]|];[|discriminate];intros[= <- _];cbn[fee YbVX];unfold charge;lia.
Qed.
Lemma paid_call ac ret i args h s:
wordSem.code s=fromAList measured_words ->supported(wordLang.Call ret(Some i)args h)=true ->
(forall p x r u,call_child ret(Some i)args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->good r ->
exists d k,track ac(tag i p)x r u d k /\ YbVX(Some i)r(2*(d+k)+wordSem.clock u) (wordSem.clock x)) ->
(forall p x r u q y,call_child ret(Some i)args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->YIn ret h r u=Some(q,y) ->paid ac l q y nr ex co br post) ->
paid ac l(wordLang.Call ret(Some i)args h)s nr ex co br post.
Proof.
intros M S Body Next z v D G.
destruct(YhTG _ _ _ _ _ _ _ D G)as[NZ[p[x[r[u[X[U H]]]]]]].
destruct(Body _ _ _ _ X NZ U H)as[d[k[K L]]].
pose proof(proj1(proj2(YauV _ _ _ _ _ _ _ X)))as T.
pose proof(call_path_credit nr ex co br post _ _ _ _ _ _ _ _ _ _ _ X NZ U D(proj1 G))as Path.
destruct(YIn ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ X NZ U Y _ _ Path G)as[Sh[e[j[J B]]]].
split;[exact Sh|];exists(d+e),(k+j);split.
+ eapply YhiC;[exact M|exact NZ|exact S|exact X|exact U|exact K|exact D|exact G|congruence|].
intros q1 y1 E;rewrite Y in E;injection E as <- <-;exact J.
+ pose proof(proj2(YbG2 _ _ _ _ _ _ Y)).
pose proof(cont_fee ret(Some i)args h r u q y _ _ Y L);lia.
- destruct Path as[-> [Sh Le]];split;[exact Sh|];exists(d+0),(k+0);split.
+ eapply YhiC;[exact M|exact NZ|exact S|exact X|exact U|exact K|exact D|exact G|auto|congruence].
+ destruct ret as[[vs[live[pr labels]]]|];destruct r as[[| | | | | | |]|];cbn[fee YbVX]in *;unfold charge;try lia;destruct h as[[v0[p0 lab]]|];lia.
Qed.
End Credit.
End QcoT.

Module QdWj.
 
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

Import Qa3I Qbi7 QaZv.
Section Marks.
Context {c F:Type}.
Implicit Types(s t:state 64(N*c)F) (p:prog 64).
Lemma YjDj:domain(fromAList measured_words)=domain book.
Proof.
apply set_ext;intro i;rewrite !domain_lookup;unfold book,stamped;rewrite !lookup_fromAList.
generalize measured_words;induction l as[|[j[n q]]l IH];[reflexivity|].
cbn[List.map ALOOKUP];destruct(decide(j=i));[split;intros;eexists;reflexivity|auto].
Qed.
Ltac cs_const :=
unfold set_var,set_vars,unset_var,set_store,flush_state,dec_clock,set_fp_var in *;
cbn[code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer
set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];
first[reflexivity
| match goal with
| E : inst _ _ = SOME _ |- _ => pose proof(inst_const_full _ _ _ E)
| E : mem_store _ _ _ = SOME _ |- _ => pose proof(mem_store_const _ _ _ _ E)
| E : jump_exc _ = SOME _ |- _ => pose proof(jump_exc_const _ _ _ E)
| E : alloc _ _ _ = _ |- _ => pose proof(alloc_code_gc_fun_const _ _ _ _ _ E)
| E : share_inst _ _ _ _ = _ |- _ => pose proof(share_inst_const _ _ _ _ _ _ E)
end;tauto].

Lemma YkgW p s r t b:Yaxv p=Some b ->code s=fromAList measured_words ->
evaluate(p,s)=(r,t) ->evaluate(p,set_code book s)=(r,set_code book t).
Proof.
intros P Code E;rewrite <-Qce0.tgo_self.
destruct p;try discriminate P;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
autorewrite with tgo_db;
repeat match goal with
| H:context[match ?x with _=>_ end] |- _=>
lazymatch x with context[match _ with _=>_ end]=>fail | _=>let X:=fresh in destruct x eqn:X;cbn[PAIR_MAP OPTION_MAP I]in *;autorewrite with tgo_db end
end;try solve[injection E as <- <-;rewrite ?Qce0.tgo_self;reflexivity].
4,5:rewrite <-YjDj,<-Code;repeat match goal with H:classical_dec _=_ |- _=>rewrite H end;injection E as <- <-;reflexivity.
4:rewrite E;change((r,tgo(compile s)book(compile_oracle s)t)=(r,set_code book t)).
all:try injection E as <- <-.
all:match goal with |-context[tgo _ _ _ ?y]=>assert(A:compile y=compile s)by cs_const;
assert(B:compile_oracle y=compile_oracle s)by cs_const;rewrite <-A,<-B,Qce0.tgo_self;reflexivity end.

Qed.
End Marks.
End QdWj.

Module QcRL.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import clock.
Import QdWj.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition toll p b:=match p with wordLang.Tick=>0|_=>b end.
Lemma YhG3 p b s l nr ex co br post:Yaxv p=Some b ->supported p=true ->
forall r t,wordSem.evaluate(p,s)=(r,t) ->short r /\
2*toll p b+due nr ex co br post r+wordSem.clock t<=fee l premium p nr ex co br post+wordSem.clock s.
Proof.
intros P S;destruct p;try discriminate P;cbn[toll];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as <-;cbn[fee];cbn[supported]in S;try apply N.eqb_eq in S;wev E.
all: repeat match type of E with
| context[if ?d then _ else _]=>destruct d eqn:?
| context[match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as <- _;cbn[due short];intuition lia].
all:try solve[injection E as <- <-;cbn[due short];split;[auto|];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as <- <-;cbn[due short];split;[auto|];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
| context[if ?d then _ else _]=>destruct d eqn:?
| context[match ?v with _=>_ end]=>destruct v eqn:?
| context[wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
| context[wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
| context[wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
| context[wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as <- _;cbn[due short];intuition lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due short];intuition lia.
Qed.

Lemma basic_paid ac l p b s nr ex co br post:Yaxv p=Some b ->supported p=true ->
wordSem.code s=fromAList measured_words ->paid ac l p s nr ex co br post.
Proof.
intros P S D r t E G.
destruct(YhG3 _ _ _(2*N.of_nat l)nr ex co br post P S _ _ E)as[H L].
split;[exact H|];exists 0,(toll p b);split;[|exact L].
intros pad. assert(M:mark l p=p)by(destruct p;try discriminate;reflexivity).
rewrite M;split.
- exact(evaluate_add_clock pad p(wordSem.set_code book s)r(wordSem.set_code book t)
(conj(YkgW _ _ _ _ _ P D E)(proj2 G))).
- destruct p;try discriminate P;try apply YdcE;apply Yc2B;exact P.
Qed.
End Credit.
End QcRL.

Module QcRM.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QbRe.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma loop_paid ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in let h:=v+a-1 in
fee a premium p nr ex h post h<=v ->
(forall x,wordSem.cut_state(names,LN)s=Some x ->paid ac l p x nr ex h post h) ->
(forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac l(wordLang.Loop names p en) (wordSem.dec_clock u)nr ex co br post) ->
paid ac l(wordLang.Loop names p en)s nr ex co br post.
Proof.
intros a v h P B H z y Run G;rewrite wev_loop in Run.
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity].
destruct(wordSem.evaluate(p,x))as[r u]eqn:E.
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as <- _;destruct G;contradiction).
destruct(B _ eq_refl _ _ E G1)as[Sh[d[b[T L]]]].
pose proof(prefix _ _ _ _ _ _ _(lcount l)T)as A.
assert(Min:N.of_nat(lcount l)<=N.of_nat l)by(unfold lcount;lia).
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx.
change(2*(d+b)+due nr ex h post h r+wordSem.clock u<=fee a premium p nr ex h post h+wordSem.clock x)in L.
cbn[mark fee];fold a v.
destruct(wordSem.cont_loop r)eqn:Cont.
- destruct(wordSem.clock u=?0)eqn:Z;[injection Run as <- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
destruct(H _ _ _ eq_refl E Cont Z _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat(lcount l)+d+e),(b+j);split.
+ exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A Cont Z U).
+ assert(Q:due nr ex h post h r=h)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
cbn[fee]in V;fold a v in V;change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;
unfold h,a in *;lia.
- destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
+ apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity].
injection Run as <- <-;split;[exact Logic.I|];exists(N.of_nat(lcount l)+d),b;split.
* eapply QbRe.last;[exact X|exact A|exact Cont|];cbn;auto.
* pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in *;unfold a in *;lia.
+ injection Run as <- <-.
assert(Q:short(wordSem.exit_loop r) /\due nr ex co br post(wordSem.exit_loop r)=due nr ex h post h r).
{ destruct r as[[| |bn|cn| | | |]|];try discriminate;cbn[short]in Sh;try subst bn;try subst cn;try discriminate;cbn[short due];auto. }
split;[exact(proj1 Q)|];exists(N.of_nat(lcount l)+d),b;split.
* eapply QbRe.last;[exact X|exact A|exact Cont|];rewrite D;auto.
* rewrite(proj2 Q);unfold a in *;lia.
Qed.
End Credit.
End QcRM.

Module Qdgp.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QaYo.
Import Qa2C.
Section Branch.
Context {a : N} {c ffi_t : Type}.
Implicit Types(s : wordSem.state a(N*c)ffi_t) (t : stackSem.state a c ffi_t).
Lemma priced_branch left right ac c1 c2 s k f f' lens(T : stackSem.state a c ffi_t)bs n bs1 n1 bs2 n2 q1 q2(b : bool)res s1 :
(b=true ->Ytx left ac(c1,s)) -> (b=false ->Ytx right ac(c2,s)) ->
wordSem.evaluate(if b then c1 else c2,s) = (res,s1) -> res <> SOME wordSem.Error ->
state_rel ac k f f' s T lens 0 ->
is_true(post_alloc_conventions k c1) -> is_true(post_alloc_conventions k c2) ->
is_true(flat_exp_conventions c1) -> is_true(flat_exp_conventions c2) ->
comp ac false c1(bs,n) (k, (f,f')) = (q1, (bs1,n1)) ->
comp ac false c2(bs1,n1) (k, (f,f')) = (q2, (bs2,n2)) ->
LENGTH(append bs) <= n -> n - LENGTH(append bs) <= LENGTH(bitmaps T) ->
is_true(isPREFIX(append bs2) (DROP(n - LENGTH(append bs)) (bitmaps T))) ->
get_labels q1 SUBSET loc_check(code T) -> get_labels q2 SUBSET loc_check(code T) ->
wordLang.max_var c1 < 2 * f' + 2 * k -> wordLang.max_var c2 < 2 * f' + 2 * k ->
exists ck(t1 : stackSem.state a c ffi_t)res1,
ck<=(if b then left else right) /\ evaluate(if b then q1 else q2,set_clock(clock T + ck)T) = (res1,t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Proof.
intros IH1 IH2 Hev Hres H Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hb1 Hb2 Hpre Hl1 Hl2 Hm1 Hm2.
pose proof(comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2)as Hp. cbn[FST fst]in Hp.
destruct(comp_IMP_LENGTH _ _ _ _ _ _ _(conj Ec1 Hb1))as[HL1 HE1]. cbn[FST SND fst snd]in HL1,HE1.
destruct b.
- apply(IH1 eq_refl k f f' res s1 T bs n bs1 n1 q1 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp1|]. split; [exact Hf1|].
split; [exact Ec1|]. split; [exact Hb1|]. split; [exact Hb2|].
split; [eapply isPREFIX_TRANS;split;eassumption|]. split; [exact Hl1|exact Hm1].
- apply(IH2 eq_refl k f f' res s1 T bs1 n1 bs2 n2 q2 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp2|]. split; [exact Hf2|].
split; [exact Ec2|]. split; [exact HL1|]. split; [lia|].
split; [rewrite <- HE1;exact Hpre|]. split; [exact Hl2|exact Hm2].
Qed.


Definition choice cmp r ri s : option bool :=
match wordSem.get_var r s,wordSem.get_var_imm ri s with
| Some x,Some y=>wordSem.word_cmp cmp x y
| _,_=>None end.
Lemma branch_simulation ac cmp r1 ri c1 c2 s left right :
(choice cmp r1 ri s=Some true ->Ytx left ac(c1,s)) -> (choice cmp r1 ri s=Some false ->Ytx right ac(c2,s)) ->
Ytx(Ya2z cmp r1 ri s left right)ac(wordLang.If cmp r1 ri c1 c2,s).
Proof.
intros IH1 IH2. goal_intro. unfold Ya2z.
wev Hev.
destruct(wordSem.get_var r1 s)as[x|]eqn:Ex; [|injection Hev as <- _;congruence].
destruct(wordSem.get_var_imm ri s)as[y|]eqn:Ey; [|injection Hev as <- _;congruence].
destruct(wordSem.word_cmp cmp x y)as[b|]eqn:Ecmp; [|injection Hev as <- _;congruence].
unfold choice in IH1,IH2;rewrite Ex,Ey,Ecmp in IH1,IH2.
pose proof(fun(E:b=true)=> IH1(f_equal(@Some bool)E))as Left.
pose proof(fun(E:b=false)=> IH2(f_equal(@Some bool)E))as Right.
assert(Hevb : wordSem.evaluate(if b then c1 else c2,s) = (res,s1))by(destruct b;exact Hev).
destruct(pac_if _ _ _ _ _ _ Hpac)as(He1 & Hei & Hp1 & Hp2).
cbn[flat_exp_conventions]in Hflat. apply andb_prop in Hflat as[Hf1 Hf2].
cbn[wordLang.max_var]in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as(Hmr & Hm1 & Hm2).
cbn[comp]in Hcomp.
destruct(wReg1 r1(k, (f,f')))as[x1 r']eqn:Ew1.
destruct(comp ac false c1(bs,n) (k, (f,f')))as[q1[bs1 n1]]eqn:Ec1.
destruct(comp ac false c2(bs1,n1) (k, (f,f')))as[q2[bs2 n2]]eqn:Ec2.
assert(Hlab' : forall X : prog a,get_labels X SUBSET loc_check(code t) ->
forall t',is_true(sptree.subspt(code t) (code t')) -> get_labels X SUBSET loc_check(code t'))
by(intros X HX t' Hs z Hz;apply(loc_check_SUBSET _ _ Hs),HX,Hz).
destruct ri as[r|imm].
- destruct(wReg2 r(k, (f,f')))as[x2 nn]eqn:Ew2. injection Hcomp as <- <- <-.
cbn[wordSem.get_var_imm]in Ey.
destruct(evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x)as(T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|];split; [exact He1|];split; [exact Ex|exact H]|].
destruct(evaluate_wStackLoad_wReg2 ac k f f' r x2 nn s T1 lens y)as(T2 & E2 & Hc2 & HB2 & HT2 & HL2 & HS2 & HR2 & _ & G2);
[split; [exact Ew2|];split; [apply Hei;reflexivity|];split; [exact Ey|exact HT1]|].
rewrite get_labels_wStackLoad in Hlab. cbn[get_labels]in Hlab.
pose proof(evaluate_mono _ _ _ _ E1)as[_ Hcd1]. pose proof(evaluate_mono _ _ _ _ E2)as[_ Hcd2].
edestruct(priced_branch left right ac c1 c2 s k f f' lens T2 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT2 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as(ck & t1 & res1 & bound & Eq & HR).
+ rewrite <- HB2,HB1. exact Hbs2.
+ rewrite <- HB2,HB1. exact Hpre.
+ apply(Hlab' _(fun x0 Hx0 => Hlab x0(or_introl Hx0))). apply(subspt_trans _ _ _(conj Hcd1 Hcd2)).
+ apply(Hlab' _(fun x0 Hx0 => Hlab x0(or_intror Hx0))). apply(subspt_trans _ _ _(conj Hcd1 Hcd2)).
+ exact Hm1.
+ exact Hm2.
+ exists ck,t1,res1. split; [exact bound|]. split; [|exact HR].
rewrite wStackLoad_append, (load_clock _ _ _ _ _ E1), (load_clock _ _ _ _ _ E2),ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite(HR2 r' Hr'k),G1. cbn[get_var_imm]. unfold stackSem.get_var. stk_fields.
rewrite G2,Ecmp. rewrite Hc1,Hc2 in *. destruct b;exact Eq.
- cbn[wordSem.get_var_imm]in Ey. injection Ey as <-.
destruct(valid_imm ac(inr cmp)imm)eqn:Ev;injection Hcomp as <- <- <-.
+ destruct(evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x)as(T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|];split; [exact He1|];split; [exact Ex|exact H]|].
rewrite get_labels_wStackLoad in Hlab. cbn[get_labels]in Hlab.
pose proof(evaluate_mono _ _ _ _ E1)as[_ Hcd1].
edestruct(priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as(ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1. exact Hbs2.
* rewrite HB1. exact Hpre.
* apply(Hlab' _(fun x0 Hx0 => Hlab x0(or_introl Hx0))). exact Hcd1.
* apply(Hlab' _(fun x0 Hx0 => Hlab x0(or_intror Hx0))). exact Hcd1.
* exact Hm1.
* exact Hm2.
* exists ck,t1,res1. split; [exact bound|]. split; [|exact HR].
rewrite(load_clock _ _ _ _ _ E1),ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn[get_var_imm].
rewrite Ecmp. rewrite Hc1 in *. destruct b;exact Eq.
+ cbn[fst]in *.
destruct(evaluate_const_inst ac k f f' s t lens 0 imm H)as(T0 & E0 & Hc0 & HT0 & HL0 & HS0' & G0).
destruct(evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s T0 lens x)as(T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|];split; [exact He1|];split; [exact Ex|exact HT0]|].
cbn[get_labels]in Hlab. rewrite get_labels_wStackLoad in Hlab. cbn[get_labels]in Hlab.
pose proof(evaluate_mono _ _ _ _ E0)as[HB0 Hcd0]. pose proof(evaluate_mono _ _ _ _ E1)as[_ Hcd1].
assert(HB0' : bitmaps T0 = bitmaps t)by(rewrite ev_inst,inst_const in E0;injection E0 as <-;reflexivity).
edestruct(priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as(ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1,HB0'. exact Hbs2.
* rewrite HB1,HB0'. exact Hpre.
* apply(Hlab' _(fun x0 Hx0 => Hlab x0(or_intror(or_introl Hx0)))). apply(subspt_trans _ _ _(conj Hcd0 Hcd1)).
* apply(Hlab' _(fun x0 Hx0 => Hlab x0(or_intror(or_intror Hx0)))). apply(subspt_trans _ _ _(conj Hcd0 Hcd1)).
* exact Hm1.
* exact Hm2.
* exists ck,t1,res1. split; [exact bound|]. split; [|exact HR].
rewrite ev_seq,evaluate_const_inst_clock,E0. cbn[PAIR_MAP I FST SND fst snd].
rewrite(load_clock _ _ _ _ _ E1),ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn[get_var_imm]. unfold stackSem.get_var. stk_fields.
pose proof(HR1(k + 1)ltac:(lia))as G0'. unfold stackSem.get_var in G0'. rewrite G0',G0.
rewrite Ecmp. rewrite Hc0,Hc1 in *. destruct b;exact Eq.
Qed.

End Branch.
End Qdgp.

Module QcRN.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import Qdgp.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma if_paid ac l cmp reg ri p q s nr ex co br post:
paid ac l p s nr ex co br post ->paid ac l q s nr ex co br post ->
paid ac l(wordLang.If cmp reg ri p q)s nr ex co br post.
Proof.
intros P Q r u R G;wev R.
destruct(wordSem.get_var reg s)as[x|]eqn:X;[destruct(wordSem.get_var_imm ri s)as[y|]eqn:Y|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|]eqn:Z;
try solve[injection R as <- _;exfalso;apply(proj1 G);reflexivity].
all:first[destruct(P _ _ R G)as[H[d[b[T L]]]]|destruct(Q _ _ R G)as[H[d[b[T L]]]]];
split;[exact H|];exists d,b;split;[|cbn[fee];lia];intro pad;destruct(T pad)as[A B].
all:assert(A1:wordSem.get_var reg(shift(d+pad)s)=Some x)by exact X;
assert(A2:wordSem.get_var_imm ri(shift(d+pad)s)=Some y)by exact Y;
cbn[mark];split;[rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body];rewrite A1,A2,Z;exact A|].
all:pose proof(Qdgp.branch_simulation ac cmp reg ri(mark l p)(mark l q)(shift(d+pad)s)b b)as U;
unfold Ya2z,choice in U;rewrite A1,A2,Z in U;apply U;intro;first[exact B|discriminate].
Qed.
End Credit.
End QcRN.

Module Qdgq.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QcoT QcRL QcRM QcRN.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition valid(code:num_map(N*wordLang.prog 64)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true /\ pair premium i q=premium(Some i) /\ passes i q C 0=true /\ passes i q 0 C=true /\ passes i q 0 0=true.
Lemma rows:valid(fromAList measured_words).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff in H;destruct H as[[[[A B]D]E]G];apply bool_decide_spec in B;tauto.
Qed.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported Yaxv]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o0;try discriminate;destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];try discriminate.
all:try apply Bool.andb_true_iff in B as[L R];repeat split;try discriminate;first[apply IH;assumption|exact Logic.I].
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply IH;exact B.
Qed.
Lemma stable p s r u:valid(wordSem.code s) ->supported p=true ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros tab P Run;symmetry;eapply no_install_evaluate_const_code;split;[exact Run|].
split;[apply support_no_install;exact P|].
intros i n q L;apply support_no_install;exact(proj1(tab i n q L)).
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as <-;reflexivity. Qed.
Variable l:nat.
Variables nr ex co br post:N.
Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->checked(2*N.of_nat l)premium(wordLang.Call ret dest args h)nr ex co br post=true ->
YIn ret h r u=Some(q,y) ->supported q=true /\ checked(2*N.of_nat l)premium q nr ex co br post=true.
Proof.
destruct dest;[|destruct ret as[[vs[live[ql labels]]]|];discriminate].
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler lab]]|],r as[[| | | | | | |]|];
cbn[YIn supported checked];try solve[intros;discriminate].
all:repeat match goal with |-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u)end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];apply Bool.andb_true_iff in L;injection E as <- _;tauto.
Qed.
End Credit.
End Qdgq.

Module Qdgr.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QcoS.
Import QcRG QcAS QcAT.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition counter i s:=wordSem.get_var 2 s=Some(Word(n2w i)).
Lemma YfIm a i s:agrees a s ->knows a i=true ->counter i s.
Proof.
intros A K;unfold knows in K;destruct(read a 2)as[w|]eqn:R;[|discriminate].
apply N.eqb_eq in K;subst i;unfold counter;rewrite n2w_w2n;apply A;exact R.
Qed.
Lemma Yjnz i s:counter i s ->agrees(Yebd i)s.
Proof.
intros C j w R;unfold Yebd,update,read in R;rewrite lookup_insert in R.
destruct(decide(j=2))as[->|N];[injection R as <-;exact C|rewrite lookup_LN in R;discriminate].
Qed.
Lemma Yilb i s x(names:num_map unit):
lookup 2 names<>None ->counter i s ->wordSem.cut_state(names,LN)s=Some x ->counter i x.
Proof.
intros L H E;unfold wordSem.cut_state,wordSem.cut_env,wordSem.cut_envs,wordSem.cut_names in E.
cbn[FST SND]in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;[|discriminate]end.
injection E as <-;unfold counter,wordSem.get_var in *;change(lookup 2(union(inter(wordSem.locals s)(@LN unit))(inter(wordSem.locals s)names))=Some(Word(n2w i))).
rewrite lookup_union,!lookup_inter,H,lookup_LN;destruct(lookup 2 names);congruence.
Qed.
Lemma Yib5 names p i s x r u:
ready names p=true ->i<=24 ->counter i s ->
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->
(r=Some(wordSem.Continue 0) /\ i<24 /\ counter(i+1)u) \/ (r=Some(wordSem.Break 0) /\ i=24).
Proof.
intros R I C X E NE NT.
unfold ready in R;destruct(lookup 2 names)eqn:L;[|discriminate].
pose proof(Yjnz _ _(Yilb i s x names ltac:(congruence)C X))as A.
rewrite List.forallb_forall in R;specialize(R(N.to_nat i)ltac:(apply List.in_seq;lia)).
rewrite N2Nat.id in R;unfold advances in R.
destruct(follow _ _)as[[[v|]m]|]eqn:T;try discriminate.
destruct(follows _ _ _ _ _ _ _ T A E NE NT)as[-> U].
destruct v as[| |[|bn]|[|cn]| | | |];try discriminate.
- right;apply N.eqb_eq in R;auto.
- left;apply Bool.andb_true_iff in R as[B H];apply N.ltb_lt in B;exact(conj eq_refl(conj B(YfIm _ _ _ U H))).
Qed.
End Count.
End Qdgr.

Module QdWk.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import QbRe.
Import QcAT Qdgr.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as <-;reflexivity. Qed.
Definition bounded ac l names p en s nr ex co br post credit:Prop:=
forall r u,wordSem.evaluate(wordLang.Loop names p en,s)=(r,u) -> good r -> short r /\
exists d b,track ac(wordLang.Loop names(wticks 22(mark l p))en)s r u d b /\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=credit+wordSem.clock s.
Lemma YkVa ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in
ready names p=true ->fee a premium p nr ex v post v<=v ->
(forall x,wordSem.clock x<=wordSem.clock s ->wordSem.code x=wordSem.code s ->paid ac l p x nr ex v post v) ->
(forall x r u,wordSem.evaluate(p,x)=(r,u) ->wordSem.code x=wordSem.code s ->wordSem.code u=wordSem.code s) ->
counter 0 s ->bounded ac l names p en s nr ex co br post(1100+v).
Proof.
intros a v Ready Price Body Stable C.
assert(H:forall n i st,(N.of_nat n+i=24) ->wordSem.clock st<=wordSem.clock s ->wordSem.code st=wordSem.code s ->
counter i st ->bounded ac l names p en st nr ex co br post(44*(25-i)+v)).
{ induction n as[|n IH];intros i st N L K I z y Run G;rewrite wev_loop in Run.
all:destruct(wordSem.cut_state(names,LN)st)as[x|]eqn:X;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity];
destruct(wordSem.evaluate(p,x))as[r u]eqn:E;
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as <- _;destruct G;contradiction);
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx;
assert(Kx:wordSem.code x=wordSem.code s)by(rewrite <-K;eapply cut_code;exact X);
destruct(Body x ltac:(lia)Kx _ _ E G1)as[Sh[d[b[T Cost]]]];
pose proof(prefix _ _ _ _ _ _ _ 22%nat T)as A;
change(2*(d+b)+due nr ex v post v r+wordSem.clock u<=fee a premium p nr ex v post v+wordSem.clock x)in Cost;
destruct(Yib5 names p i st x r u Ready ltac:(lia)I X E(proj1 G1)(proj2 G1))as[(-> & Less & Next)|(-> & Last)];try lia.
all:try solve[
cbn[wordSem.cont_loop]in Run;rewrite bool_decide_eq_true_2 in Run by reflexivity;
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity];
injection Run as <- <-;split;[exact Logic.I|];exists(N.of_nat 22+d),b;split;
[eapply QbRe.last;[exact X|exact A|reflexivity|];cbn;auto|
pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in *;lia]].
cbn[wordSem.cont_loop]in Run.
destruct(wordSem.clock u=?0)eqn:Z;[injection Run as <- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
destruct(IH(i+1) (wordSem.dec_clock u)ltac:(lia)ltac:(change(wordSem.clock u-1<=wordSem.clock s);lia)
(Stable _ _ _ E Kx)Next _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat 22+d+e),(b+j);split.
- exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A eq_refl Z U).
- change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;cbn[due]in Cost;lia. }
exact(H 24%nat 0 s eq_refl(N.le_refl _)eq_refl C).
Qed.
End Credit.
End QdWk.

Module QdWl.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import Qdgq QcoT QcRL QcRM QcRN.
Import QcoS QcAS QcAT Qdgr QdWk.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).


Lemma Yjzz p names q en:YeHI p=Some(names,q,en)->p=wordLang.Loop names q en.
Proof. destruct p;try discriminate;intros[= -> -> ->];reflexivity. Qed.
Variable ac:asm.asm_config 64.
Variable cap:N.
Hypothesis ordinary:forall p l s nr ex co br post,
wordSem.clock s<=cap -> wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Lemma Yj6E p:forall a s r e c0 b k,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
agrees a s ->checked_path a p r e c0 b k=true ->paid ac 550 p s r e c0 b k.
Proof.
revert p;fix IH 1;intros p fa st r e c0 b k L K S A P;destruct p;try discriminate P.
cbn[checked_path]in P;cbn[supported]in S;apply Bool.andb_true_iff in S as[X Y].
assert(T:valid(wordSem.code st))by(rewrite K;exact rows).
destruct(YeHI p1)as[[[names q]en]|]eqn:V.
- apply Yjzz in V;subst p1;cbn[supported]in X.
repeat rewrite Bool.andb_true_iff in P;destruct P as[[[[Z R]H]Q]D];apply N.leb_le in H.
apply seq_paid.
+ eapply(YkVa ac 550 names q en st r e c0 b(fee 1100 premium p2 r e c0 b k));[exact R|exact H| | |eapply YfIm;eassumption].
* intros x U W;apply ordinary;[lia|congruence|exact X|exact Q].
* intros x z u E W;rewrite(stable _ _ _ _ ltac:(rewrite W;exact T)X E);exact W.
+ intros u E;apply ordinary;[pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E));lia| |exact Y|exact D].
rewrite(stable(wordLang.Loop names q en)_ _ _ T X E);exact K.
- apply Bool.andb_true_iff in P as[Q D].
destruct(follow fa p1)as[[[z|]m]|]eqn:F1;try discriminate.
apply seq_paid;[apply ordinary;[exact L|exact K|exact X|exact Q]|].
intros u E;apply(IH p2 m);[pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E));lia|now rewrite(stable _ _ _ _ T X E)|exact Y| |exact D].
exact(proj2(follows _ _ _ _ _ _ _ F1 A E ltac:(discriminate)ltac:(discriminate))).
Qed.
Lemma YiSQ i p s r e:wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
passes i p r e=true ->paid ac(rounds i)p s r e 0 0 0.
Proof.
intros L K S;unfold passes;destruct(i=?156)eqn:B.
- unfold rounds;rewrite B;apply Yj6E;try assumption.
intros j w;unfold read;rewrite lookup_LN;discriminate.
- rewrite YgY2;apply ordinary;assumption.
Qed.
End Credit.
End QdWl.

Module QdWm.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa3I Qa2D Qa2C Qa2B Qa4Y Qa6l QaYo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa86.
Import code.
Import Qbvx QaZv Qbs6 Qbi7.
Import Qbyp.
Import Qdgq QcoT QcRL QcRM QcRN.
Import QdWl.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma child_credit ret dest args h s p x :
supported(wordLang.Call ret dest args h)=true ->call_child ret dest args h s=Some(p,x) ->
exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ Some idx=dest.
Proof.
intros Supp C. destruct(YauV _ _ _ _ _ _ _ C)as(_ & _ & i & n & L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _ =? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+ destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m;split; [exact E|reflexivity].
+ injection C as <- _. exists d,m;split; [exact E|reflexivity].
- destruct ret as[[vs[live[ql labels]]]|];discriminate.
Qed.
Theorem word_credit ac cap:forall p l s nr ex co br post,
wordSem.clock s<=cap -> wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros lev st nr ex co br post Lim Code Supp Loop;
assert(Tab:valid(wordSem.code st))by(rewrite Code;exact rows);
try solve[eapply basic_paid;[reflexivity|exact Supp|exact Code]|discriminate Supp].
- destruct dest as[idx|];[|destruct ret as[[vs[live[ql labels]]]|];discriminate]. apply paid_call;[exact Code|exact Supp| |].
+ intros q x r u Call NZ Run Good;destruct(YauV _ _ _ _ _ _ _ Call)as(E & T & _).
destruct(child_credit _ _ _ _ _ _ _ Supp Call)as(i & n & Look & Le).
destruct(Tab _ _ _ Look)as(Q & Price & Q1 & Q2 & Q3).
injection Le as <-.
eapply YhYV;[exact Price| | | |exact Run|exact Good];
apply(YiSQ ac(wordSem.clock x) (lower(wordSem.clock x)ltac:(lia)));try lia;try assumption;now rewrite E.
+ intros b x r u q y Call NZ Run Follow.
destruct(YauV _ _ _ _ _ _ _ Call)as(E & T & i & n & Look).
destruct(continuation lev nr ex co br post _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(YbG2 _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(lower(wordSem.clock y));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U(proj1(Tab _ _ _ Look))Run),E.
- cbn[supported checked]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Loop as[X1 X2].
apply seq_paid;[apply IHp1;try assumption;lia|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;try assumption;try lia;now rewrite(stable _ _ _ _ Tab A E).
- cbn[supported checked]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Loop as[X1 X2].
apply if_paid;[apply IHp1|apply IHp2];try assumption;lia.
- cbn[supported]in Supp;pose proof Loop as L;cbn[checked]in L;apply Bool.andb_true_iff in L as[L1 L2];apply N.leb_le in L1;apply loop_paid;[exact L1| |].
+ intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+ intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(lower(wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(wordSem.code u=fromAList measured_words);now rewrite(stable _ _ _ _ T Supp E),(cut_code _ _ _ X).
Qed.
End Credit.
End QdWm.

Module Qdgs.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import Qbvx QaZv Qbs6 Qbyp QdWm.
Section Run.
Context {c ffi_t:Type}.
Theorem priced_entry : forall ac start(s : wordSem.state 64(N * c)ffi_t)k res s1(t : stackSem.state 64 c ffi_t)lens,
wordSem.code s=fromAList measured_words -> charge(premium(Some start))0 0<=8192 ->
wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\
good res /\ (forall d,state_rel ac k 0 0(shift d s) (set_clock(clock t+d)t)lens 0) ->
exists ck(t1 : stackSem.state 64 c ffi_t)res1,
2*ck<=wordSem.clock s+8192 /\
evaluate(Call NONE(inl start)NONE,set_clock(clock t + ck)t) = (res1,t1) /\
(n2w 1 : word 64) <> n2w 0 /\ (n2w 2 : word 64) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME(Halt(Word(n2w 2))) /\
isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\
the(wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero(Hev & Hres & H).

destruct(word_credit ac(wordSem.clock s) (wordLang.Call None(Some start) [0]None)O s 0 0 0 0 0(N.le_refl _)price eq_refl eq_refl _ _ Hev Hres)as(_ & d & b & T & L).
specialize(T 0);rewrite N.add_0_r in T;destruct T as[Run B].
specialize(H d);pose proof H as HS;sr_destr HS.
cbn[fee]in L.
assert(Bound:2*(d+b)<=wordSem.clock s+8192)by lia.
destruct(B k 0 0 res(shift 0 s1) (set_clock(clock t+d)t)Nil(LENGTH(bitmaps t))Nil
(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Run|]. split; [exact(proj1 Hres)|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[Qbi7.mark wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists(d+ck),t1,res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [rewrite N.add_assoc;exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res = res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
replace(wordSem.clock s1)with(wordSem.clock(shift 0 s1))by(change(wordSem.clock s1+0=wordSem.clock s1);lia).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];
first[exact HR
| exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR))
| destruct HR as(l0 & l & HR0 & _);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qdgs.

Module QdWn.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qbqy QaNI.



Import FrontendWords.
Import QaZx Qboy.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qbas QbvB.



Import Qbyq Qbyr.

Import stackSem.
Import QbBQ QbBR QbvC ExactAllocation.

Import QbFg QaNJ QbFh AllocationInit QbFi.



Import QaUh QbII.



Import Qbjd.
 
Import Qbs8 QceX QceY.
Import QbkK QbFd Qbyo QaZv.
Import Qbi7 Qa6k Qdgs.
Lemma YjHH : YdhQ Qa6k.raw=true.
Proof. vm_compute;reflexivity. Qed.
Theorem stack_run_word {c} ac regs lens(w : wordSem.state 64(N*c)HostMemory) (t : stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList measured_words)w in
state_rel.state_rel ac regs 0 0(wordSem.set_code book w)t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,2*fuel<=3*n+8192 /\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as(k & r & u & bound & run & answer & obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok : r<>Some wordSem.Error)by(intros ->;exact answer).
assert(good : Qbyp.good r)by(split;[exact ok|intros ->;exact answer]).
destruct(safe _ _ _ run)as(mx & depth & fits).
destruct(Qdgs.priced_entry ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens
eq_refl ltac:(vm_compute;discriminate) (conj run(conj good(fun d:N=>comp_semantics.state_rel_with_clock _ _ _ _ _ _(k+d)related))))
as(extra & v & z & cost & exec & nz1 & nz2 & post).
change(2*extra<=k+8192)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_ & _ & over). rewrite depth in over;cbn in over;lia.
Qed.
End QdWn.

Module QcRO.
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
Import Qb7A.
Import QcAR.
Definition finished {a}(r:option(result a)):=r<>Some TimeOut /\r<>Some(Halt(Word(n2w 2))).
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Definition allowance(b:bool)(r:option(result a)):N:=if b && negb(bad_fun_return r)then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct(_ && _);lia. Qed.
Lemma known_regs(s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N(word_loc a))p:valid sizes s -> find_code d rr(code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(Ybgw sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(Ybgw sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space(t : state a c ffi_t) : set_stack_space(stack_space t)t=t.
Proof. destruct t;reflexivity. Qed.
Lemma related_clock i s t : state_rel i s t -> clock t=clock s.
Proof. intros(cd & _ & -> & _);reflexivity. Qed.
Ltac raw_bound := lia.
Definition raw_post(b:bool) (i : spt N) (r : option(result a)) (s1 t : state a c ffi_t) (q : prog a) : Prop :=
exists ck t1 k1,
ck=0 /\ state_rel i s1 t1 /\
evaluate(q,set_clock(clock t + ck)t) = (r,set_stack_space k1 t1) /\
(r <> SOME TimeOut /\ r <> SOME(Halt(Word(n2w 2))) -> k1 = stack_space t1).

Lemma simple_price b i(p : prog a)s t r s1 :
simple p = true -> evaluate(p,s) = (r,s1) -> state_rel i s t -> raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct(state_rel_inv _ _ _ Hr)as(c0 & -> & Hr').
destruct(evaluate_simple_set_code p s r s1 c0 Hs He)as[Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r,set_clock_clock,E. f_equal.
- intros _;reflexivity.
Qed.
Lemma same_code_price b i(q : prog a)s s1 c0 r :
state_rel i s(set_code c0 s) -> code s1 = code s ->
evaluate(q,set_code c0 s) = (r,set_code c0 s1) ->
raw_post b i r s1(set_code c0 s)q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r,set_clock_clock,E. reflexivity.
- intros _;reflexivity.
Qed.
Theorem raw_simulation : forall(x : prog a * state a c ffi_t)t i r s1,
evaluate x = (r,s1) -> r <> SOME Error -> finished r -> state_rel i(snd x)t -> forall b,valid sizes(snd x) -> legal sizes b(fst x)=true ->
raw_post b i r s1 t(comp_top i(fst x)) /\ raw_post b i r s1 t(comp i(fst x)).
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Clean Hrel b V Legal;cbn[fst snd]in *.
destruct(simple p)eqn:Hs.
{ destruct(simple_comp i p Hs)as[E1 E2];rewrite E1,E2;split;eapply simple_price;eauto. }
destruct p;try discriminate Hs;cbn[legal]in Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct o as[[rh[lr[l1 l2]]]|].
2: {  
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (Call NONE s0 o0))by(split;exact G).
destruct(find_code s0(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as <- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' & Oi' & Ef').
destruct(negb(bool_decide(o0 = NONE)))eqn:Eh; [injection He as <- <-;congruence|].
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Eh,Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hlt : eval_lt(prog0,dec_clock s) (Call NONE s0 o0,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Clean Hd true V(known_regs s _ _ _ V Ef))as[(ck & t1 & k1 & Bk1 & R & E & K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+ cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',Eh,clock_set_clock'.
replace(clock s + ck =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate,E,Eb. reflexivity. }
set(h' := match o0 with None => None | Some(p2, (k1,k2)) => Some(comp i p2, (k1,k2))end).
enough(G : raw_post b i r s1(set_code cd s) (Call(Some(comp i rh, (lr, (l1,l2))))s0 h'))
by(assert(Hc : comp i(Call(Some(rh, (lr, (l1,l2))))s0 o0) =
Call(Some(comp i rh, (lr, (l1,l2))))s0 h')
by(subst h';destruct o0 as[[? [? ?]]|];reflexivity);
cbn[comp_top];rewrite Hc;split;exact G).
destruct(find_code s0(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as <- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' & Oi' & Ef').
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock(set_var lr(Loc l1 l2)s)))as[res s2]eqn:Ev.
assert(Hres : res <> SOME Error)by(intros ->;injection He as <- <-;congruence).
assert(Hcs : clock(dec_clock(set_var lr(Loc l1 l2)s)) < clock s)
by(unfold dec_clock;rewrite clock_set_clock';change(clock(set_var lr(Loc l1 l2)s))with(clock s);lia).
assert(Hlt : eval_lt(prog0,dec_clock(set_var lr(Loc l1 l2)s)) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))
by(apply eval_lt_clock;exact Hcs).
assert(Hd : state_rel i' (dec_clock(set_var lr(Loc l1 l2)s)) (set_code cd(dec_clock(set_var lr(Loc l1 l2)s))))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s2 Ev Hres ltac:(split;intros ->;injection He as <- <-;destruct Clean;congruence)Hd true V(known_regs s _ _ _ V Ef))as[(ck & t1 & k1 & Bk1 & R & E & K)_].
cbn[fst FST]in E;autorewrite with stkcode in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(O2 : state_ok i(code s2))
by(apply(state_ok_mono _(code(dec_clock(set_var lr(Loc l1 l2)s)))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))]).
assert(R' : state_rel i s2 t1)by(apply(state_rel_reindex i'); [exact R|exact O2]).
 
assert(Tcall : forall ck',evaluate(Call(Some(comp i rh, (lr, (l1,l2))))s0 h',
set_clock(clock(set_code cd s) + ck') (set_code cd s)) =
match evaluate(comp_top i' prog0,set_code cd(set_clock(clock(dec_clock(set_var lr(Loc l1 l2)s)) + ck')
(dec_clock(set_var lr(Loc l1 l2)s))))with
| (SOME(Result x),s3) =>
if negb(bool_decide(x = Loc l1 l2))then(SOME Error,s3)else evaluate(comp i rh,s3)
| (SOME(Exception x),s3) =>
match h' with
| NONE => (SOME(Exception x),s3)
| SOME(h, (l1,l2)) => if negb(bool_decide(x = Loc l1 l2))then(SOME Error,s3)else evaluate(h,s3)
end
| (NONE,s3) => (SOME Error,s3)
| (SOME(Break _),s3) => (SOME Error,s3)
| (SOME(Continue _),s3) => (SOME Error,s3)
| (res,s3) => (res,s3)
end).
{ intros ck'. rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',clock_set_clock'.
replace(clock s + ck' =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as[[x|x|n|n|w| |f|]|];try(injection He as <- <-;congruence);try congruence.
+  
destruct(bool_decide(x = Loc l1 l2))eqn:Ex;cbn[negb]in He; [|injection He as <- <-;congruence].
assert(Hk : k1 = stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2 : eval_lt(rh,s2) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr Clean R' b(YbSc sizes _ _ _ _ Ev V) (proj1(andb_prop _ _ Legal)))as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[fst FST]in E2.
exists(ck + ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : SOME(Result x) <> SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3,Ex. exact E2.
+  
subst h'. destruct o0 as[[h[k1' k2']]|];cbn beta iota in He |- *.
* destruct(bool_decide(x = Loc k1' k2'))eqn:Ex;cbn[negb]in He; [|injection He as <- <-;congruence].
assert(Hk : k1 = stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2 : eval_lt(h,s2) (Call(Some(rh, (lr, (l1,l2))))s0(Some(h, (k1',k2'))),s))
by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr Clean R' b(YbSc sizes _ _ _ _ Ev V) (proj2(andb_prop _ _ Legal)))as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[fst FST]in E2.
exists(ck + ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : SOME(Exception x) <> SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3. cbn beta iota. rewrite Ex. exact E2.
* injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+   injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+   injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+   injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
-  
pose proof(andb_prop _ _(proj2(andb_prop _ _ Legal)))as[LeftP RightP].
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p1,s))as[res s']eqn:Ev.
assert(Hlt1 : eval_lt(p1,s) (Seq p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(GA : raw_post b i r s1(set_code cd s) (Seq(comp i p1) (comp i p2))).
{ destruct res as[res0|].
- injection He as <- <-.
destruct(IH _ Hlt1 _ i _ _ Ev Hr Clean Hr' b V LeftP)as[_(ck & t1 & k1 & Bk1 & R & E & K)].
exists ck,t1,k1;split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn[FST fst]in E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E. reflexivity.
- destruct(IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate)ltac:(split;discriminate)Hr' b V LeftP)as[_(ck & t1 & k1 & Bk1 & R & E & K)].
assert(Hk : k1 = stack_space t1)by(apply K;split;discriminate). subst k1.
cbn[FST fst]in E;rewrite with_stack_space in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(Hlt2 : eval_lt(p2,s') (Seq p1 p2,s)).
{ destruct(N.eq_dec(clock s') (clock s))as[Ec|Ec];
[right;split; [exact Ec|cbn[psize fst];lia]|left;cbn[snd];lia]. }
destruct(IH _ Hlt2 _ i r s1 He Hr Clean R b(YbSc sizes _ _ _ _ Ev V)RightP)as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[FST fst]in E2.
exists(ck + ck2),t2,k2;split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : @NONE(result a) <> SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3. exact E2. }
split; [cbn[comp_top];exact GA|].
cbn[comp];unfold comp_seq.
destruct(dest_case p1 p2)as[[k dest]|]eqn:Edc; [|exact GA].
destruct(sptree.lookup dest i)as[l|]eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as[-> ->]. clear GA Hlt1.
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(O _ _ Eli)as[q Eq].
destruct(L _ _ Eq)as(i' & Oi' & Eq'). cbn[comp_top comp]in Eq'.
 
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(use_stack s)eqn:Eus;cbn[negb]in Ev; [|injection Ev as <- <-;injection He as <- <-;congruence].
destruct(LENGTH(stack s) <? stack_space s + k)eqn:Elen;
[injection Ev as <- <-;injection He as <- <-;congruence|].
injection Ev as <- <-. apply N.ltb_ge in Elen.
 
rewrite evaluate_eqn in He;cbn[evaluate_body find_code]in He.
change(code(set_stack_space(stack_space s + k)s))with(code s)in He.
rewrite Eq, (proj2(bool_decide_spec(@NONE(prog a * (N * N)) = NONE))eq_refl)in He. cbn[negb]in He.
change(clock(set_stack_space(stack_space s + k)s))with(clock s)in He.
set(s'' := set_stack_space(stack_space s + k)s)in He.
assert(Hcd : forall X : state a c ffi_t,code X = cd -> sptree.lookup dest(code X) = SOME(Seq(StackAlloc l) (comp i' q)))
by(intros X ->;exact Eq').
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-;destruct Clean;congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite(evaluate_eqn(Seq(StackAlloc l)q))in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
rewrite(ev_stackalloc l(dec_clock s'')Eus)in He.
replace(stack_space(dec_clock s''))with(stack_space s + k)in He by reflexivity.
destruct(stack_space s + k <? l)eqn:Ea.
{ cbn beta iota in He;cbn[bad_fun_return]in He;injection He as <- <-;destruct Clean;congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set(s3 := set_stack_space(stack_space s + k - l) (dec_clock s''))in He.
destruct(evaluate(q,s3))as[res2 s4]eqn:Eq3.
destruct(bad_fun_return res2)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hc3 : clock s3 = clock s - 1)by reflexivity.
assert(Hlt3 : eval_lt(q,s3) (Seq(StackFree k) (Call NONE(inl dest)NONE),s))
by(apply eval_lt_clock;rewrite Hc3;lia).
assert(Hd3 : state_rel i' s3(set_code cd s3))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
pose proof(proj1 V _ _ Eq)as Safe.
unfold Ybo1 in Safe;cbn[legal]in Safe.
assert(BodyOk:legal sizes(negb(receives dest))q=true).
{ destruct(receives dest);cbn in Safe|-*;repeat rewrite Bool.andb_true_iff in Safe;tauto. }
destruct(IH _ Hlt3 _ i' res2 s4 Eq3 Hr Clean Hd3(negb(receives dest))V BodyOk)as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[FST fst]in E2. autorewrite with stkcode in E2.
assert(R2' : state_rel i s4 t2).
{ apply(state_rel_reindex i'); [exact R2|].
apply(state_ok_mono _(code s3)); [exact O|exact(proj2(evaluate_mono _ _ _ _ Eq3))]. }
destruct(l =? k)eqn:E1; [apply N.eqb_eq in E1;subst l|destruct(l <? k)eqn:E2'].
+ exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by(apply Hcd;reflexivity).
replace(clock(set_clock(clock(set_code cd s) + ck2) (set_code cd s)) =? 0)with false
by(symmetry;apply N.eqb_neq;stk_fields;lia).
replace(dec_clock(set_clock(clock(set_code cd s) + ck2) (set_code cd s)))
with(set_code cd(set_clock(clock s3 + ck2)s3)).
* rewrite E2,Eb;reflexivity.
* subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+ apply N.ltb_lt in E2'.
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context[evaluate(Seq(StackFree ?n) ?p2, ?X)] =>
rewrite(ev_seq_none _ p2 X _(ev_stackfree n X Eus
ltac:(unfold set_clock,set_code;cbn[stack_space stack];lia)))end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with |- context[(clock ?X =? 0)] =>
replace(clock X =? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with |- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3 + ck2)s3))end.
* rewrite E2,Eb;reflexivity.
* subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+ apply N.ltb_ge in E2'. assert(Hlk : k < l)by(apply N.eqb_neq in E1;lia).
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context[evaluate(Seq(StackAlloc ?n)_, ?X)] =>
rewrite(ev_seq_none _ _ _(set_stack_space(stack_space X - n)X))
by(rewrite ev_stackalloc by exact Eus;
replace(stack_space X <? n)with false by(symmetry;apply N.ltb_ge;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[stack_space];lia);
reflexivity)end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with |- context[(clock ?X =? 0)] =>
replace(clock X =? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with |- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3 + ck2)s3))end.
* rewrite E2,Eb;reflexivity.
* subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[x|]eqn:Ex; [|injection He as <- <-;congruence].
destruct(get_var_imm r0 s)as[y|]eqn:Ey; [|injection He as <- <-;congruence].
cbn[comp_top comp].
destruct(wordSem.word_cmp c0 x y)as[[|]|]eqn:Ec; [| |injection He as <- <-;congruence];
[assert(Hlt : eval_lt(p1,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)
|assert(Hlt : eval_lt(p2,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)];
(destruct(IH _ Hlt(set_code cd s)i r s1 He Hr Clean Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto))as[_(ck & t1 & k1 & Bk1 & R & E & K)];
enough(G : raw_post b i r s1(set_code cd s) (If c0 n r0(comp i p1) (comp i p2)))by(split;exact G);
exists ck,t1,k1;split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn;cbn[evaluate_body];
rewrite get_var_set_clock,get_var_imm_set_clock,get_var_set_code,get_var_imm_set_code,Ex,Ey,Ec;
exact E).
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (Loop(comp i p)))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p,s))as[res s']eqn:Ev.
assert(Hlt : eval_lt(p,s) (Loop p,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(Hres : res <> SOME Error)by(intros ->;cbn in He;injection He as <- <-;congruence).
destruct(IH _ Hlt _ i res s' Ev Hres ltac:(split;intros ->;injection He as <- <-;destruct Clean;congruence)Hr' b V Legal)as[_(ck & t1 & k1 & Bk1 & R & E & K)].
cbn[fst FST]in E.
assert(Ax:allowance b(exit_loop res)=allowance b res).
{ destruct res as[[| |n| | | | |]|];try reflexivity;cbn[exit_loop];destruct(n=?0);reflexivity. }
destruct(cont_loop res)eqn:Ecl.
2: { injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl;reflexivity.
- intros[H1 H2];apply K;split;intros ->; [apply H1|apply H2];reflexivity. }
assert(NoPay:allowance b res=0)by(destruct(cont_loop_IMP res Ecl)as[->| ->];destruct b;reflexivity).
assert(Hk : k1 = stack_space t1)
by(apply K;destruct(cont_loop_IMP res Ecl)as[->| ->];split;discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as(cd1 & D1 & Et1 & O1 & L1).
destruct(clock s' =? 0)eqn:Ez.
{ injection He as <- <-. exists ck, (empty_env t1), (stack_space(empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1;rewrite empty_env_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl.
replace(clock t1)with(clock s')by(subst t1;reflexivity). rewrite Ez,with_stack_space;reflexivity.
- intros[H _];congruence. }
apply N.eqb_neq in Ez.
assert(Hcl : clock s' <= clock s)by exact(evaluate_clock _ _ _ _ Ev).
assert(Hlt2 : eval_lt(STOP(Loop p),dec_clock s') (Loop p,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i(dec_clock s') (dec_clock t1))
by(subst t1;rewrite dec_clock_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity).
destruct(IH _ Hlt2 _ i r s1 He Hr Clean Hd b(YbSc sizes _ _ _ _ Ev V)Legal)as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[fst FST]in E2;unfold STOP in E2;cbn[comp]in E2.
exists(ck + ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : res <> SOME TimeOut)by(destruct(cont_loop_IMP res Ecl)as[->| ->];discriminate).
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3,Ecl,clock_set_clock'.
assert(Hc1 : clock t1 = clock s')by(subst t1;reflexivity).
replace(clock t1 + ck2 =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by lia. unfold STOP;exact E2.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (JumpLower n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[[x|]|]eqn:Ex;try(injection He as <- <-;congruence).
destruct(get_var n0 s)as[[y|]|]eqn:Ey;try(injection He as <- <-;congruence).
destruct(word_cmp Lower x y)eqn:Ec.
2: { injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;
rewrite Ex,Ey,Ec;reflexivity. }
cbn[find_code]in He.
destruct(sptree.lookup n1(code s))as[prog0|]eqn:El; [|injection He as <- <-;congruence].
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' & Oi' & El').
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite Ex,Ey,Ec.
cbn[find_code];rewrite El',Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hlt : eval_lt(prog0,dec_clock s) (JumpLower n n0 n1,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Clean Hd true V(Ybgw sizes s _ _ V El))as[(ck & t1 & k1 & Bk1 & R & E & K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+ cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite ?get_var_set_clock,Ex,Ey,Ec.
cbn[find_code];rewrite El',clock_set_clock'.
replace(clock s + ck =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (StoreConsts n n0 o))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(negb(use_store s))eqn:E1; [injection He as <- <-;congruence|].
destruct(negb(use_alloc s) && IS_SOME o)%bool eqn:E2; [injection He as <- <-;congruence|].
destruct(check_store_consts_opt n n0 o(code s))eqn:E3;cbn[negb]in He; [|injection He as <- <-;congruence].
destruct(store_const_sem n n0 s)as[r' s']eqn:E4;injection He as -> ->.
apply same_code_price; [exact Hr'|apply(store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite E1,E2.
replace(check_store_consts_opt n n0 o cd)with true.
+ cbn[negb];rewrite E4;reflexivity.
+ symmetry;destruct o as[m|]; [|reflexivity]. cbn[check_store_consts_opt]in E3 |- *.
apply bool_decide_spec in E3;apply bool_decide_spec.
destruct Hr' as(c1 & _ & Ec1 & _ & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ E3)as(i' & _ & ->). reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (LocValue n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(classical_dec(loc_check(code s) (n0,n1)))as[Hl|]; [|injection He as <- <-;congruence].
injection He as <- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
destruct(classical_dec(loc_check cd(n0,n1)))as[_|Hn]; [reflexivity|exfalso;apply Hn].
destruct Hr' as(c1 & D & Ec1 & _ & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct Hl as[[-> Hd]|(m & e & Hm & Hin)]; [left;split; [reflexivity|rewrite D;exact Hd]|].
right. destruct(L _ _ Hm)as(i' & _ & Hm'). exists m, (comp_top i' e);split; [exact Hm'|].
rewrite(proj2(get_labels_comp i' e));exact Hin.
-   discriminate Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (RawCall n))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(sptree.lookup n(code s))as[prog0|]eqn:El; [|injection He as <- <-;congruence].
destruct(dest_Seq prog0)as[[x body]|]eqn:Eds; [|injection He as <- <-;congruence].
assert(prog0 = Seq x body)as -> by(destruct prog0;cbn in Eds;congruence).
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' & Oi' & El'). cbn[comp_top]in El'.
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hlt : eval_lt(body,dec_clock s) (RawCall n,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Clean Hd true V(proj2(andb_prop _ _(proj2(andb_prop _ _(Ybgw sizes s _ _ V El))))))as[_(ck & t1 & k1 & Bk1 & R & E & K)].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+ cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite clock_set_clock'.
replace(clock s + ck =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds(s : state a c F)start k r u :
ALL_DISTINCT(MAP FST ds) -> code s=fromAList ds ->
valid(collect_info ds LN)s ->
evaluate(Call None(inl start)None,set_clock k s)=(r,u) -> r<>Some Error ->finished r ->
exists fuel v,fuel<=k /\
evaluate(Call None(inl start)None,set_clock fuel(set_code(fromAList(compile ds))s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc V E Hr Good.
set(i := collect_info ds LN).
assert(Hrel : state_rel i(set_clock k s) (set_clock k(set_code(fromAList(compile ds))s))).
{ exists(fromAList(compile ds)). split; [|split; [reflexivity|split]].
- change(code(set_clock k s))with(code s);rewrite Hc;apply domain_fromAList_compile.
- change(code(set_clock k s))with(code s);rewrite Hc;apply state_ok_collect_info;exact HD.
- change(code(set_clock k s))with(code s);rewrite Hc. intros n b Hn.
exists i;split; [apply state_ok_collect_info;exact HD|].
rewrite sptree.lookup_fromAList in Hn |- *. unfold compile;fold i.
rewrite ALOOKUP_MAP;cbv beta;rewrite Hn;reflexivity. }
destruct(raw_simulation i(Call NONE(inl start)NONE,set_clock k s)_ i r u E Hr Good Hrel false V eq_refl)
as[(ck & t1 & k1 & B & R & run & _)_].
exists(k+ck),(set_stack_space k1 t1). split; [lia|].
split; [exact run|]. destruct R as(cd & _ & -> & _);reflexivity.
Qed.
End QcRO.

Module QdWo.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qbqy QaNI.



Import FrontendWords.
Import QaZx Qboy.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qbas QbvB.



Import Qbyq Qbyr.

Import stackSem.
Import QbBQ QbBR QbvC ExactAllocation.

Import QbFg QaNJ QbFh AllocationInit QbFi.



Import QaUh QbII.



Import Qbjd.
 
Import Qbs8 QceX QceY.
Import QbkK QbFd Qbyo QaZv.
Import Qbi7.
Import QdWn QcRJ Qa6k.


Definition Yeeb {c F} co(s:stackSem.state 64 c F) :=
stack_allocProof.make_init YRX(fromAList ds)co s.
Definition approved:=List.forallb(fun t=>Qb7A.Ybo1(stack_rawcall.collect_info ds LN) (fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f))Qa6k.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList Qa6k.raw ->
(forall i,fst(snd(stackSem.compile_oracle s i))=[]) -> YaVu s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with(x:=(idx,p))in approved; [exact approved|exact L].
- intros i k p H;rewrite oracle in H;discriminate.
Qed.

Theorem guest_half_entry {c} (t : stackSem.state 64 c HostMemory)k r u :
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error -> QcRO.finished r ->
exists fuel v,fuel<=k /\ stackSem.evaluate(stackLang.Call None(inl first_name)None,
stackSem.set_clock fuel(stackSem.set_code(fromAList Qa6k.raw)t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok good. rewrite <- Qa6k.raw_eq.
eapply QcRO.raw_entry; [|exact code| |exact E|exact ok|exact good].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof approved_ok as G.
unfold approved in G;rewrite List.forallb_forall in G.
exact(G(d,p)H).
Qed.
Theorem raw_run_word {c} ac regs lens(w : wordSem.state 64(N*c)HostMemory) (t : stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList measured_words)w in
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0(wordSem.set_code book w)t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=(3*n+8192)/2 /\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList Qa6k.raw)t))=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)
as(k & wr & u & bound & run & answer & obs).
assert(ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
assert(good:QcRO.finished(OPTION_MAP gc.compile_result wr)).
{ clear -answer. destruct wr as[[| | | | | | |]|];try(split;discriminate);exact(False_rect _ answer). }
destruct(guest_half_entry t k _ u codeT Empty run ok good)as(fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w : wordSem.state 64(N*c)HostMemory) (t : stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList measured_words)w in
stackSem.code t=fromAList ds ->
let raw:=stackSem.set_code(fromAList Qa6k.raw)t in
stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0(wordSem.set_code book w)t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=(3*n+8192)/2 /\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)
as(k & wr & u & bound & run & answer & obs).
assert(ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(Yeaq rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v & exec & trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList measured_words)w in
let oracle := (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init YM4(fromAList measured_removed)rename_oracle s in
let before := stack_removeProof.make_init_any YGt YBK bm space oracle false(asm.addr_offset ac)YxY(fromAList Qa6k.allocated)removed in
let t:=Yeeb co before in
stack_removeProof.discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location oracle Qa6k.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList metered -> compile_oracle s=(I ## (stack_names.compile YM4 ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0(wordSem.set_code book w)t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=(3*n+8192)/2+1 /\
stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YRX(fromAList Qa6k.raw)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YRX raw).
{ apply Yeat;[apply Yeap,YjHH|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply YeAz;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YRX(regs raw)raw=before).
{ apply Yeau; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold YRX;rewrite Qa6k.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList Qa6k.raw)t=raw).
{ unfold t,raw,Yeeb,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YRX(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)
as(k & wr & u & bound & exec & ans & obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as(v & run & trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QdWo.

Module QdWp.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.



Import QbkK QaZv QbFd.
Import Qbi7 Qa6k.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false stamped=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY(fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)stamped.
Proof. vm_compute;reflexivity. Qed.
End QdWp.

Module Qdgt.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbFd QaZv Qbox Qdgl.
Import Qdgi QcoR Qbi7 Qa6k QdWp.
Definition startup input ms:=stackSem.set_code(fromAList ds) (compiled_stack_start input ms).
Definition sizes(code:num_map(N*wordLang.prog 64)):=mapi
(fun(_:N) '(arg_count,prog0)=>FST(SND(word_to_stack.compile_prog ac false prog0 arg_count CompilerConfig.regs(Nil,0))))code.
Lemma Yldh:sizes(fromAList measured_words)=sizes book.
Proof. vm_cast_no_check(eq_refl(sizes book)). Qed.
Local Opaque ds measured_words stamped compiled_stack_start.
Lemma restamp(t:stackSem.state 64 _ HostMemory) :
wordSem.set_code book(comp_semantics.make_init ac CompilerConfig.regs t(fromAList measured_words)word_oracle)=
comp_semantics.make_init ac CompilerConfig.regs(stackSem.set_code(fromAList ds)t) (fromAList stamped)word_oracle.
Proof.
unfold comp_semantics.make_init,wordSem.set_code.
pose proof Yldh as E;unfold sizes in E;rewrite E;reflexivity.
Qed.
Lemma Yja2(t:stackSem.state 64 _ HostMemory) (m:num_map(stackLang.prog 64)):
comp_semantics.init_state_ok ac CompilerConfig.regs t word_oracle ->
comp_semantics.init_state_ok ac CompilerConfig.regs(stackSem.set_code m t)word_oracle.
Proof. exact(fun h=>h). Qed.
Lemma YhKk {c F} (t:stackSem.state 64 c F)m:
stackSem.bitmaps(stackSem.set_code m t)=stackSem.bitmaps t.
Proof. reflexivity. Qed.
Lemma relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0(wordSem.set_code book(compiled_word_start input ms)) (startup input ms) []0.
Proof.
unfold compiled_word_start;rewrite restamp.
unfold startup. apply Yei6.
rewrite stack_result_eq. split;[reflexivity|]. split;[reflexivity|].
split;[apply Yja2;exact(initial_word_invariant input ms R)|].
Local Transparent stamped measured_words.
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[|exact optimized_conventions].
rewrite YhKk.
change(isPREFIX(fst Stack.stackResult) (stackSem.bitmaps(compiled_stack_start input ms))).
rewrite(installed_stack_bitmaps input ms R).
assert(E:fst Stack.stackResult=Artifacts.bitmaps)by(vm_compute;reflexivity).
rewrite E;apply isPREFIX_REFL.
Qed.
End Qdgt.

Module QbRf.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA QbkL QaMa QaNI QaZx.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbkN QbBX Q0M QbmH QnM Qaj QfX Qbas Qbjd.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import Qbs8.

Import QbFj QbVV QbDI QbTQ QbvD.


 
Import Qce1 QcRI QdWd QdWf QcoR Qdgm QaZv Qbi7 Qa6k QdWo Qdgt.
Local Transparent stack_allocProof.make_init.
Lemma YhNq {c F} co(s:stackSem.state 64 c F):
Yeeb co s=stackSem.set_code(fromAList Qa6k.ds) (Qa2z.guest_raw_input co s).
Proof. reflexivity. Qed.
Local Opaque stack_allocProof.make_init.
Definition word_inputs n : Prop := forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->
YaIO(compiled_word_start input ms)out events n.
Theorem word_renamed_runs : forall n,word_inputs n -> renamed_run_budget((3*n+8192)/2+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=compiled_word_start input ms).
assert(restored:wordSem.set_code(fromAList measured_words)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k & r & u & bound & E & outcome & trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=(3*n+8192)/2+1 /\
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v)).
2:{ destruct goal as(fuel & wr & v & B & E1 & O & _);exists fuel;split;[exact B|exists wr,v;exact(conj E1 O)]. }
apply(renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs[]w
(named_start input ms)out events n).
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- rewrite YhNq. change(state_rel.state_rel ac CompilerConfig.regs 0 0(wordSem.set_code book w)
(stackSem.set_code(fromAList Qa6k.ds) (compiled_stack_start input ms)) []0).
rewrite(YkLH input ms R). exact(Qdgt.relation input ms R).
- exact(eq_ind_r(fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location)safe restored).
- rewrite restored. exact cost.
Qed.

Definition Yfj6 n:=23077+(14*((3*n+8192)/2+1)+2810).
Theorem YjHP n:word_inputs n ->
Certificate(YT6 baselineSubmission(Yfj6 n))(finite(Yfj6 n)).
Proof. intro H;exact(weighted_run_certificate _(word_renamed_runs _ H)). Qed.
End QbRf.

Module Qce2.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA QbkL QaMa QaNI QaZx.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbkN QcoQ Qbyn QaZv Qb05 Qbox QcAQ QcoR Qdgj.
Import QcbW QcbX Qck2 Qbr2.
Import QdV9 QceZ Qdgk Qdgm QbRf.
Import crep_to_loopProof.
Import Qboy QbBX QbmH Q0M.
Import Challenge NatE.
Import BaselineCertificate.
Import crep_to_loop.
Import Qbas.
Import SourceDeclarations Observations SubmissionModel.
Import pan_to_wordProof.
Definition metered_initial input mem k target_mem :=
let s:=Yam8 input mem k target_mem in
@loopSem.mk_state 64 HostMemory(loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s)k(fromAList YbVL)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList YbVL)(fromAList YavU).
Proof.
intros i args p L;split.
- rewrite <-YhYX;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY(fun f => ALL_DISTINCT(fst(snd f)))YbVL)by(vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem(w : wordSem.state 64 c HostMemory)len :
let s:=metered_initial input mem(wordSem.clock w) (wordSem.memory w)in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP(wordSem.store w)stackLang.CurrHeap=Some(Word(loopSem.base_addr s)) ->
FLOOKUP(wordSem.store w)stackLang.HeapLength=Some(Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList YavU -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad;discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code(fromAList YavU) (compiled_word_start input ms).
Lemma initial_fields {c F} co(s:stackSem.state 64 c F) :
let t:=Qa2z.guest_raw_input co s in
stackSem.mdomain t=stackSem.mdomain s /\ stackSem.sh_mdomain t=stackSem.sh_mdomain s /\
stackSem.memory t=stackSem.memory s /\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
crep_to_loopProof.mem_rel Y1f(wordSem.memory(unoptimized_word_start input ms))
(crepSem.memaddrs(YCJ input Y1f)).
Proof.
destruct(installed_heap input ms R)as(_ & _ & _ & M).
intros a H;rewrite <- YcpP in H.
change(packedWordMemory installedMemory a=stackSem.memory(Qa2z.guest_raw_input stack_oracle(allocated_start input ms))a).
rewrite(proj1(proj2(proj2(initial_fields stack_oracle(allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel
(metered_initial input Y1f(wordSem.clock w) (wordSem.memory w))w.
Proof.
intros w;apply(guest_word_state_rel _ _ _(n2w 1944059904*bytes_in_word)%w).
all: pose proof(initial_fields stack_oracle(allocated_start input ms))as(Md & Sd & Sm & St).
- change(stackSem.mdomain(Qa2z.guest_raw_input stack_oracle(allocated_start input ms))=crepSem.memaddrs(YCJ input Y1f)).
rewrite Md,(proj1(proj2(installed_heap input ms R)));apply YcpP.
- change(stackSem.sh_mdomain(Qa2z.guest_raw_input stack_oracle(allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1(proj2(proj2(installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change(stackSem.be(compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof(pan_to_targetProof.full_make_init_be(backend.stack_conf baselineBackendConfig)YRX YBK YxY(addr_offset ac)bitmaps Qbyn.ds(guest_lab_start input ms)YacW 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(stackSem.ffi(compiled_stack_start input ms)=sourceFfi input).
pose proof(stack_to_labProof.full_make_init_ffi(backend.stack_conf baselineBackendConfig)YRX YBK YxY
(addr_offset ac)bitmaps Qbyn.ds(guest_lab_start input ms)YacW 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(FLOOKUP(stackSem.store(Qa2z.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_heap input ms R)).
- change(FLOOKUP(stackSem.store(Qa2z.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_limits input ms R)).
- change((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
Import GasLimit.
Import Submission.
Import QnM.
Definition YeHw input mem target_mem out events cap:Prop:=forall start_clock:N,
exists fuel r u,fuel<=cap /\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,loopSem.set_clock fuel(metered_initial input mem start_clock target_mem))=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Theorem word_run_at_clock {c} input mem(w : wordSem.state 64 c HostMemory)out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YCJ input mem)) ->
loop_to_wordProof.state_rel(metered_initial input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
YeHw input mem(wordSem.memory w)out events cap ->
exists k r u,k<=cap /\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\
YSP r out /\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price.
destruct(price(wordSem.clock w))as(k & r & u & B & E & O & obs).
set(s:=metered_initial input mem(wordSem.clock w) (wordSem.memory w))in *.
assert(ok : r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok : loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)
r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v & wr & run & ff & post).
{ split. { exact E. } split. { exact ok. } split. { apply loop_to_wordProof.state_rel_with_clock,R. }
split. { exact locals_ok. } split. { exact ret. } split. { vm_compute;intuition congruence. }
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Ya54]in O.
- destruct post as(_ & -> & _);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem(w : wordSem.state 64 c HostMemory)out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YCJ input mem)) ->
loop_to_wordProof.state_rel(metered_initial input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
wordSem.code w=fromAList YavU -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->
YeHw input mem(wordSem.memory w)out events cap ->
exists k r u,k<=cap /\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,
wordSem.set_clock k(wordSem.set_code(fromAList measured_words)w))=(r,u) /\
YSP r out /\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced)
as(k & r & u & budget & run & answer & events_ok).
assert(ok : r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(Qdgk.optimized_word_run _ _ _ _ w first_name k r u WordPipeline.word_pipeline_eq(proj1 YeIP) (proj2 YeIP)code stack gc run ok)
as(v & compiled & clk & trace & depth).
exists k,r,v;split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.

Definition YeHB cap:=forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall target_mem,
mem_rel Y1f target_mem(crepSem.memaddrs(YCJ input Y1f)) ->
YeHw input Y1f target_mem out events cap.
Theorem clock_word_inputs C : YeHB C -> word_inputs C.
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YRX));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList measured_words)w=compiled_word_start input ms)by reflexivity.
rewrite <- restored. exact(optimized_run_at_clock input Y1f w out events C Yb1G
(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc(cost _(installed_memory_relation input ms R))).
Qed.
End Qce2.

Module Qce3.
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

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QaQT.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import Qbi6.
Lemma expression_clock_witness {a F} ps price(s : crepSem.state a F)t ctxt l ck st :
YaCb ps=Some price -> rels s t ctxt l ->
evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->
crepSem.clock s=clock st -> ck=price.
Proof. exact(QaGM.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a : N} {F : Type}.

Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n :
simulation_within c1 s m ->
(forall u,crepSem.evaluate(c1,s)=(None,u) -> simulation_within c2 u(n u)) ->
simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H.
rewrite crepSem.fcl_evaluate in H.
destruct(crepSem.evaluate(c1,s))as[r1 st]eqn:E1.
assert(ok : r1<>Some crepSem.Error)by(intros ->;injection H as <- _;exact(Hne eq_refl)).
destruct(first r1 st t ctxt l E1 ok Hr)as(ck1 & t1 & B1 & T1 & R1 & R2 & R3 & R4 & P1).
destruct r1 as[r|].
- injection H as <- <-. exists ck1,t1;split; [exact B1|]. split.
+ cbn[compile];rewrite ev_Seq,T1. destruct r;reflexivity.
+ repeat(split; [assumption|]);exact P1.
- cbn[nc_res nc_post]in T1,P1.
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))
as(ck2 & t2 & B2 & T2 & S1 & S2 & S3 & S4 & P2).
exists(ck1+ck2),t2;split; [lia|]. split.
+ assert(ok1 : (None : option(result a))<>Some TimeOut)by discriminate.
pose proof(evaluate_add_clock_eq _ _ _ _ ck2(conj T1 ok1))as T.
rewrite set_clock_set_clock in T;cbn[clock set_clock]in T;rewrite <-N.add_assoc in T.
cbn[compile];rewrite ev_Seq,T;exact T2.
+ repeat(split; [assumption|]);exact P2.
Qed.
End Grades.
Section Grades.
Context {a : N} {F : Type}.
 
Definition YbF2(s:crepSem.state a F)e(x y:crepLang.prog a) (yes no:N):=
match crepSem.eval s e with
| Some(panSem.Word w)=>let t:=negb(bool_decide(w=n2w 0))in
comparison_cost e+(if t then yes else no)+
match crepSem.evaluate((if t then x else y),s)with(None,_)=>1 | _=>0 end
| _=>0 end.
Theorem branch_simulation(s : crepSem.state a F)e c1 c2 m n :
simulation_within c1 s m -> simulation_within c2 s n ->
simulation_within(crepLang.If e c1 c2)s(YbF2 s e c1 c2 m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold YbF2.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as <- _;congruence].
set(c := if negb(bool_decide(w = n2w 0))then c1 else c2)in H|-*. rewrite H.
pose proof Hr as before. destruct Hr as(R1 & R2 & R3 & R4 & R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt + 1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok & Le & El).
assert(Hv : vmax ctxt < vmax ctxt + 1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt + 1)l np le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' := set_var tmp(Word w)st).
assert(Hr' : rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose : simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')
as(ck2 & t1 & B & T & Q1 & Q2 & Q3 & Q4 & P).
assert(Hbr : forall k,evaluate(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),
set_clock(clock t + (ck1 + k))t) =
let '(r,s0) := cut_res l(evaluate(compile ctxt l c,set_clock(clock st + k)st'))
in match r with NONE => evaluate(Skip,s0) | _ => (r,s0)end).
{ intros k. assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
rewrite(ev_nested_app _ _ _ _(ev_add1 _ _ _ _ _ E Hnt k)). cbn[nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _(Word w))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn;cbn[evaluate_body].
cbn[set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct(decide(tmp = tmp))as[_|]; [|congruence]. cbv beta iota zeta.
cbn[word_cmp]. unfold c. destruct(negb _);reflexivity. }
destruct res as[r|].
- exists(ck1 + ck2),t1. split; [lia|]. split.
+ rewrite Hbr. change(clock st)with(clock st'). rewrite T.
destruct r;reflexivity.
+ repeat(split; [assumption|]). exact P.
- cbn[nc_res nc_post]in T,P.
assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T Hnt 1)as T1.
exists(ck1 + (ck2 + 1)),
(dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1 + 1)t1))).
split; [lia|]. split.
+ rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with false
by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. apply ev_Skip.
+ split.
{ destruct Q1 as(A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold state_rel. loop_cbn.
repeat split;try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a : N} {F : Type}.
Theorem declaration_simulation(s : crepSem.state a F)v e prog b :
(forall w,crepSem.eval s e=Some w ->
let u:=crepSem.set_locals(crepSem.locals s |+ (v,w))s in simulation_within prog u(b u)) ->
simulation_within(crepLang.Dec v e prog)s(Yaji s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold Yaji.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as <- _;congruence].
set(sv := crepSem.set_locals(crepSem.locals s |+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as <- <-.
pose proof Hr as before. destruct Hr as(R1 & R2 & R3 & R4 & R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt + 1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok & Le & El).
assert(Hv : vmax ctxt < vmax ctxt + 1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt + 1)l p le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1 := set_var tmp(wlab_wloc value)st).
assert(Hvt : vmax ctxt < tmp)by lia.
assert(Hr1 : rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)
as(ck2 & t1 & bound & T & Q1 & Q2 & Q3 & Q4 & P).
exists(ck1 + ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].

assert(Hpost : (r0 = NONE \/ (exists n,r0 = SOME(crepSem.Break n)) \/
(exists n,r0 = SOME(crepSem.Continue n))) ->
locals_rel ctxt l(crepSem.res_var(crepSem.locals st0)
(v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' : locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0 & Hn0 & Hn0d & _).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t : n0 <> tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog)
(set_clock(clock st1 + ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0 = tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res];
[left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
split.
{ cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0 = tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn[dec_ctxt vmax];pose proof(proj1(proj2 R5)_ _ Hn0);lia].
intros v' m Hf. cbn[dec_ctxt vars]in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct(decide(v = v'))as[->|Hne'].
- injection Hf as <-. exact Hn0t.
- intros Heq. apply Hne'. rewrite <- Heq in Hf.
exact(proj1 R5 v v' n0 n0(conj Hn0(conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in *. rewrite domain_insert.
right;exact Hn0d. }
destruct r0 as[[]|];cbn[nc_post];try exact Logic.I.
- congruence.
- apply Hpost;right;left;eexists;reflexivity.
- apply Hpost;right;right;eexists;reflexivity.
- apply Hpost;left;reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a : N} {F : Type}.
Variable e : crepLang.exp a.
Variable c : crepLang.prog a.
Variables budget body : crepSem.state a F -> N.
Theorem while_step s limit :
(forall w,crepSem.eval s e=Some(panSem.Word w) -> w<>n2w 0 -> crepSem.clock s<>0 ->
simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) ->
(crepSem.eval s e=Some(panSem.Word(n2w 0)) -> comparison_cost e+2<=limit) ->
(forall w r st,crepSem.eval s e=Some(panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body(crepSem.dec_clock s)+YHf r(budget st)<=limit /\
((r=None \/ r=Some(crepSem.Continue 0)) -> simulation_within(crepLang.While e c)st(budget st))) ->
simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price Yagh.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as <- _;congruence].
assert(Hk : crepSem.clock s = clock t)by apply(rels_clock _ _ _ _ Hr).
assert(Hsub : domain l SUBSET domain(locals t))by apply Hr.
destruct Hr as(R1 & R2 & R3 & R4 & R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt + 1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok & Le & El).
assert(Hv : vmax ctxt < vmax ctxt + 1)by lia.
destruct(negb(bool_decide(w = n2w 0)))eqn:Ew.
- destruct(crepSem.clock s =? 0)eqn:Ec.
+  
injection H as <- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+  
apply N.eqb_neq in Ec.
set(u := dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru : rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' : crepSem.eval(crepSem.dec_clock s)e = SOME(panSem.Word w))
by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1 & U2 & U3 & U4 & U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt + 1)l np le tmp nl
(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' := set_var tmp(Word w)st).
assert(Hr' : rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne : r <> SOME crepSem.Error)
by(intros ->;cbn in H;injection H as <- _;congruence).
assert(nw : w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(Yagh _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')
as(ck2 & t2 & B2 & T & Q1 & Q2 & Q3 & Q4 & P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop : forall K,evaluate(Loop l(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,set_clock(clock t + (ck1 + K))t) =
match(let '(r,s0) := cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),
set_clock(clock st' + K)st'))in
match r with NONE => evaluate(Skip,s0) | _ => (r,s0)end)with
| (NONE,s) => evaluate(Loop l(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Continue 0),s) => evaluate(Loop l(nested_seq(np ++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Break 0),s) => cut_res l(NONE,s)
| (res,s) => (exit_loop res,s)
end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite <- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt : forall r',q = SOME r' -> r' <> TimeOut ->
forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2 + j))st') =
(q,set_clock(clock t2 + j)t2))
by(intros r' -> Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | | k | k | vs | eid | f]|];subst q.
* congruence.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct k as[|k].
-- injection H as <- <-.
exists(ck1 + (ck2 + 1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' + ck2)with(clock st' + (ck2 + 0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne
(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists(ck1 + (ck2 + ck3)),t3. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' + ck2)with(clock st' + (ck2 + 0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists(ck1 + ck2),t2. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists(ck1 + (ck2 + ck3)),t3. split; [cbn[YHf]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0 : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-  
injection H as <- <-.
set(u := set_locals(inter(locals t)l)t).
assert(Hru : rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1 & U2 & U3 & U4 & U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt + 1)l np le tmp nl
(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert(fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yamt e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' := set_var tmp(Word w)st).
assert(Hl2 : locals_rel ctxt l(crepSem.locals s) (locals st'))
by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
assert(wz : w=n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
pose proof Ee as zero_guard;rewrite wz in zero_guard;pose proof(exit_price ltac:(congruence))as exit_bound.
exists(ck1 + 2), (set_locals(inter(locals st')l)st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace(clock t + (ck1 + 2))with(clock t + ((ck1 + 1) + 1))by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change(set_locals(inter(locals t)l)t)with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn[cut_res IS_SOME]. cbv beta iota.
change(set_clock(clock st + 1) (set_var tmp(Word w)st))with(set_clock(clock st' + 1)st').
apply cut_exit. apply Hl2. }
split; [unfold st';srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut;exact Hl2.
Qed.
Hypothesis priced_body : forall s,simulation_within c s(body s).
Hypothesis exit_price : forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->
comparison_cost e + 2 <= budget s.
Hypothesis Yagh : forall s w r st,crepSem.eval s e=Some(panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e + body(crepSem.dec_clock s) + YHf r(budget st) <= budget s.
End WhilePrice.
End Qce3.

Module QdWq.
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

Import QaGM.

Import QaIc.
Import Qbi8.
Local Open Scope fmap_scope.
Import Qbjc Qbi6.
Section Calls.
Context {a : N} {F : Type}.
Definition priced_execution p(s : crepSem.state a F)budget :=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck q u,ck<=budget /\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\
state_rel s1 u /\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
q=nc_res res /\ nc_post ctxt l res s1 u.
Lemma execution_price p s b : priced_execution p s b <-> simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q & u & B & E & S & M & G & C & -> & P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u & B & E & S & M & G & C & P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:
evaluate(compile ctx live p,set_clock n t)=(q,u) ->
evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s : crepSem.state a F)caltyp fname argexps callee handler :
(forall p st,call_entry s fname argexps p st -> simulation_within p st callee) ->
(forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) -> call_entry s fname argexps p st ->
crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->
simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->
simulation_within(crepLang.Call caltyp fname argexps)s
(comparisons argexps + (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) + callee + YzP caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea;
[|injection H as <- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))
as[[prog0 newlocals]|]eqn:Elc; [|injection H as <- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns =? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as <- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE => false | SOME(rts,_) => negb(ALL_DISTINCT rts)end)
eqn:Ert; [injection H as <- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1 & R2 & R3 & R4 & R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc & len & Hf & Hlen & _).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt + 1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)
as(ck1 & st2 & Eargs & Hgv & S1 & S2 & S3 & S4 & S5 & Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee : ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta : YaGT(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite <-(N.add_0_r(comparisons argexps));apply YclL; [apply Yctr;eapply YclM; [apply Forall_forall;intros;apply Yamt|exact C]|apply YdG6]. }
pose proof(YdFb _ _ delta _ _ _ E).
assert(same : clock t=clock st2)by(rewrite <- (rels_clock _ _ _ _ Hr0);apply S1).
cbn[clock set_clock]in *;lia. }
assert(Hdest : find_lab ctxt fname = loc)by(unfold find_lab;rewrite Hf;reflexivity).
rewrite Hdest.
set(lns := GENLIST I len)in *.
set(nargs := gen_temps tmp(LENGTH les))in *.
set(env := fromAList(ZIP(lns,MAP wlab_wloc args))).
set(nctxt := ctxt_fc(target ctxt) (funcs ctxt)ns lns).
set(body := ocompile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert(Hlns : LENGTH lns = len)by(unfold lns;apply LENGTH_GENLIST_c).
assert(Hcode2 : lookup loc(code st2) = SOME(lns,body)).
{ destruct(proj2 S4 fname ns _ Ebill)as(loc' & len' & Hf' & Hlen' & Hlook').
rewrite Hf in Hf'. injection Hf' as <- <-. exact Hlook'. }
assert(Hfind : forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =
SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' : forall k,get_vars nargs(set_clock k st2) = SOME(MAP wlab_wloc args))
by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk : crepSem.clock s = clock st2)by apply S1.
assert(Hsub : domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq : forall extra rt1 rt2,
evaluate(nested_seq(p ++ MAP2 Assign nargs les ++ [Call rt1(SOME loc)nargs rt2]),
set_clock(clock t + (ck1 + extra))t) =
let '(r,s0) := evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2 + extra)st2)in
match r with NONE => evaluate(Skip,s0) | _ => (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd : forall rts,ALL_DISTINCT rts = true ->
ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt + 1)) = true)
by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s =? 0)eqn:Eck.
{  
injection H as <- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YzP];lia|]. split.
+ replace ck1 with(ck1 + 0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+ split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YzP];lia|]. split.
+ replace ck1 with(ck1 + 0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+ split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>
destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb := sb0)in * end.
set(tb := set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb : rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl : ALL_DISTINCT lns = true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_ & _ & Hm). exact Hm. }
assert(Hm : MAP(crepSem.eval s)argexps = MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' : FLOOKUP(funcs ctxt)fname = SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1 : LENGTH ns = LENGTH lns)by lia.
assert(HL2 : LENGTH args = LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc
(conj Edn(conj Hdl(conj HL1(conj HL2
(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))
as(C1 & C2 & C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne : rb <> SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as <- _. congruence. }
assert(entered : call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)
Eb Hrbne Hrb)as(raw & q & t1 & B2 & T0 & Q1 & Q2 & Q3 & Q4 & Eq & P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),
set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq : forall j,q <> NONE -> (forall n,q <> SOME(Break n)) ->
(forall n,q <> SOME(Continue n)) -> q <> SOME TimeOut ->
evaluate(body,set_clock(clock st2 - 1 + (ck2 + j)) (set_locals env st2)) =
(q,set_clock(clock t1 + j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0 : q <> NONE -> (forall n,q <> SOME(Break n)) -> (forall n,q <> SOME(Continue n)) ->
evaluate(body,set_clock(clock st2 - 1 + ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | | k | k | retvs | eid | f]|];cbv beta iota in H;subst q.
- congruence.
-  
injection H as <- <-. exists(ck1 + ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
+ destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
* cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+ split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as <- _. congruence.
- cbn in H. injection H as <- _. congruence.
-  
destruct caltyp as[[rts hdl]|].
+ cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs =? LENGTH rts)eqn:Elr;cbn[negb]in H;
[|injection H as <- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers;
[|injection H as <- _;congruence].
injection H as <- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)
as(nl' & Enl & Lnl & Hdom & Hdist).
assert(Hrv : rt_vars(vars ctxt)rts(vmax ctxt + 1) = nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)
ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X := set_vars nl' (MAP wlab_wloc retvs)
(set_locals(inter(locals st2)l) (set_clock(clock t1 + 1)t1))).
assert(HX : domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in *. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1 + (ck2 + 1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2 + 1)_ env body _ _(Hgv' _) (Hfind _)
ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true
by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with |- context[(clock ?x =? 0)] =>
replace(clock x =? 0)with false
by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
* split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite <- Elr. reflexivity.
+ injection H as <- <-. exists(ck1 + ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
destruct caltyp as[[rts[[eid' ph]|]]|].
+ cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en := vmax ctxt + 1).
set(cpe := compile ctxt l ph).
set(L2 := inter(locals st2)l).
assert(Hlook : forall k,lookup en(locals(set_var en(Word eid)
(set_locals L2(set_clock k t1)))) = SOME(Word eid)).
{ intros k. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide(en = en)); [reflexivity|congruence]. }
destruct(bool_decide(eid = eid'))eqn:Eeq.
* apply bool_decide_spec in Eeq. subst eid'.
set(sh := crepSem.set_locals(crepSem.locals s)stb).
set(th := set_var en(Word eid) (set_locals L2 t1)).
assert(Hrh : rels sh th ctxt l).
{ split; [unfold th,sh;pose proof Q1 as Q1';srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut;exact S5|unfold en;lia]. }
assert(Hlth : crepSem.eval_lt(ph,sh) (crepLang.Call(SOME(rts,SOME(eid,ph)))fname argexps,s)).
{ pose proof(crepSem.evaluate_clock _ _ _ _ Eb)as Hcb.
unfold crepSem.eval_lt. cbn[fst snd]. left. unfold sh,sb in *.
cbn[crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock]in *. lia. }
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)
as(ck3 & q3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & Eq3 & P3).
assert(Hev : forall E3,evaluate(Seq Tick cpe,
set_var en(Word eid) (set_locals L2(set_clock(clock t1 + (1 + ck3 + E3))t1))) =
evaluate(cpe,set_clock(clock th + (ck3 + E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with |- context[(?x =? 0)] =>
replace(x =? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with |- evaluate(?p, ?x) = evaluate(?p, ?y) =>
replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1 + (ck2 + (1 + ck3 + 0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
++ cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1 + ck3 + 0))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid = eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. replace(ck3 + 0)with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++ repeat(split; [assumption|]). exact P3.
-- assert(Hres : res = NONE)by(destruct res as[[]|];cbn in Eq3;congruence).
subst res. cbn[nc_post]in P3.
assert(Hnt : (NONE : option(result a)) <> SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T3 Hnt 2)as T3'.
set(Y := set_locals(inter(locals t3)l)t3).
exists(ck1 + (ck2 + (1 + ck3 + 2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
++ cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1 + ck3 + 2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid = eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3 : domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3 + 2)t3)with(set_clock(clock(set_clock(clock t3 + 1)t3) + 1)
(set_clock(clock t3 + 1)t3))
by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3 + 1)t3))l) (set_clock(clock t3 + 1)t3))
with(set_clock(clock Y + 1)Y)
by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in *. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++ split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
* injection H as <- <-.
exists(ck1 + ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1 + 0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
-- cbv beta iota zeta. replace(ck1 + ck2)with(ck1 + (ck2 + 0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+ cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as <- <-.
exists(ck1 + ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var(vmax ctxt + 1) (Word eid)
(set_locals(inter(locals st2)l) (set_clock(clock t1 + 0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. replace(ck1 + ck2)with(ck1 + (ck2 + 0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
* split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+ injection H as <- <-. exists(ck1 + ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
* cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
injection H as <- <-. exists(ck1 + ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YzP];lia|]. split.
+ destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
* cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
* rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+ split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as <- _. congruence.
Qed.
End Calls.
End QdWq.

Module Qbs7.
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

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import Qbi6 Qce3 QdWq.
Section ExecutionGrade.
Context {a : N} {F : Type}.
Definition grader := crepLang.prog a -> crepSem.state a F -> N.
Definition call_parts(child : grader) (s : crepSem.state a F) (kind : option(list N * option(word a * crepLang.prog a)))name es :=
match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with
| Some args,Some(ns,p) =>
if crepSem.clock s =? 0 then(0,0)else
let st:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)in
(child p st,match kind with
| Some(_,Some(eid,h)) =>
match crepSem.evaluate(p,st)with
| (Some(crepSem.Exception ex),u) => if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0
| _=>0 end
| _=>0 end)
| _,_ => (0,0)end.
Definition loop_grade(body more : crepSem.state a F -> N)e c(s : crepSem.state a F) :=
match crepSem.eval s e with
| Some(panSem.Word w) =>
if negb(bool_decide(w=n2w 0))then
if crepSem.clock s =? 0 then 0 else
let st:=crepSem.dec_clock s in
let '(r,u):=crepSem.evaluate(c,st)in
comparison_cost e + body st + YHf r(more u)
else comparison_cost e+2
| _ => 0 end.
Fixpoint grade_layer(lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => Yaji s v e(grade_layer lower q)
| crepLang.Seq q r => sequence_price q s(grade_layer lower q s) (grade_layer lower r)
| crepLang.If e q r => YbF2 s e q r(grade_layer lower q s) (grade_layer lower r s)
| crepLang.While e q => loop_grade(grade_layer lower q) (lower p)e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YzP k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel : nat) : grader :=
match fuel with
| Datatypes.O => grade_layer(fun _ _=>0)
| Datatypes.S n => grade_layer(execution_grade n)end.
Definition crep_steps p(s : crepSem.state a F) := execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower : grader)s k name es :
(forall p st,crepSem.clock st<crepSem.clock s -> simulation_within p st(lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YzP k hc).
Proof.
intros small. destruct(call_parts lower s k name es)as[bc hc]eqn:parts.
apply reachable_call_simulation.
- intros p st(args & ns & A & L & fuel & ->).
unfold call_parts in parts;rewrite A,L in parts.
pose proof fuel as positive;apply N.eqb_neq in fuel;rewrite fuel in parts;injection parts as <- _.
apply small;cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals];lia.
- intros rts eid h p st u -> (args & ns & A & L & fuel & ->)run.
unfold call_parts in parts;rewrite A,L in parts;pose proof fuel as positive;apply N.eqb_neq in fuel.
rewrite fuel,run in parts;unfold bool_decide in parts;destruct(decide(eid=eid)); [|congruence].
injection parts as _ <-. apply small. pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]in *;lia.
Qed.
Lemma layer_sound(lower : grader)cap :
(forall p st,crepSem.clock st<cap -> simulation_within p st(lower p st)) ->
forall p s,crepSem.clock s<=cap -> simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;
try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;
pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply branch_simulation; [apply IHp1|apply IHp2];assumption.
- apply(while_step e p(lower(crepLang.While e p)) (grade_layer lower p)).
+ intros;apply IHp;cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock];lia.
+ intros guard. unfold loop_grade;rewrite guard;unfold bool_decide;destruct(decide(n2w 0=n2w 0)); [cbn;lia|congruence].
+ intros w r st guard nw fuel run;split.
* unfold loop_grade;rewrite guard. unfold bool_decide;destruct(decide(w=n2w 0)); [congruence|].
pose proof fuel as positive;apply N.eqb_neq in fuel;cbn[negb];rewrite fuel,run;lia.
* intros _;apply small;pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock]in *;lia.
- pose proof(call_grade_sound lower s o f es ltac:(intros;apply small;lia))as K. destruct(call_parts lower s o f es);exact K.
Qed.
Lemma execution_grade_sound fuel p s : (N.to_nat(crepSem.clock s)<=fuel)%nat ->
simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s : simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End Qbs7.

Module QdWr.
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

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import Qbi6 Qce3 QcoT.
Import Qbs7.
Section Free.
Context {a:N} {F:Type}.
Definition rebate(p:crepLang.prog a):N:=match p with crepLang.Tick|crepLang.Seq crepLang.Tick crepLang.Tick=>1|_=>0 end.
Fixpoint free_layer(lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => Yaji s v e(free_layer lower q)
| crepLang.Seq q r => sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r)
| crepLang.If e q r => YbF2 s e q r(free_layer lower q s) (free_layer lower r s)
| crepLang.While e q => loop_grade(free_layer lower q) (lower p)e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YzP k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel : nat) : grader :=
match fuel with
| Datatypes.O => free_layer(fun _ _=>0)
| Datatypes.S n => free_layer(free_grade n)end.
Definition free_steps p(s : crepSem.state a F) := free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End QdWr.

Module QdWs.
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

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import Qbi6 Qce3 Qbs7.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import QdWr.
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg(p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q(seg r post)-rebate q
| crepLang.If e q r => comparison_cost e + N.max(seg q(post+1)) (seg r(post+1))
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some(_,None)=>(1+fee name+(post-rate)-rate) | Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with
|crepLang.Tick=>true |crepLang.Seq x y=>ticks_only x && ticks_only y |_=>false end.
Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with
|crepLang.Tick=>rate-post
|crepLang.Seq x y=>surplus x(seg y post)+(if ticks_only x then surplus y post else 0)
|crepLang.Dec _ _ x=>surplus x post
|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max(cycles q) (cycles r)
| crepLang.While e q => N.max(comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call(Some(_,Some(_,h)))_ _ => cycles h
| _=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
| Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname(list N * crepLang.prog a).
Definition table_rate := forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
invoice name p<=fee name /\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->
crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+ injection E as <- <-;exact(IHp1 _ _ _ L A G).
+ exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as <- _;congruence.
Qed.
Definition segment_bound(g : @grader a F)cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
g p s + due r post + surplus p post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate(crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower(crepLang.Call k name es)s + due r post <= seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn[free_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as <- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as <- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as <- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as <- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as <- <-;congruence. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s))in *.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok : br<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b : crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok ltac:(intros ->;injection E as <- _;congruence))as bound.
unfold invoice in base_p.
assert(paid : N.of_nat(entry_fee name)+lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | | n | n | vs | eid | f]|];try(injection E as <- _;congruence).
all: destruct k as[[rts[[tag h]|]]|];cbn[YzP due]in *.
all: repeat match type of E with context[if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] => destruct(OPT_MMAP f xs)eqn:? in E |- * end.
all: try solve[injection E as <- _;congruence].
all: try solve[injection E as <- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in *.
assert(Cmid : crepSem.code sh=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok nt)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in *.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Ykx8 lower p(s:crepSem.state a F)o st :
crepSem.evaluate(p,s)=(o,st) ->
rebate p<=free_layer lower p s \/ o=Some crepSem.TimeOut.
Proof.
destruct p;try solve[intros;left;apply N.le_0_l|intros;left;apply N.le_refl].
destruct p1;try solve[intros;left;apply N.le_0_l].
destruct p2;try solve[intros;left;apply N.le_0_l].
intro A;cbn[free_layer];unfold sequence_price.
rewrite crepSem.evaluate_eqn in A;cbn[crepSem.evaluate_body]in A;rewrite crepSem.fcl_evaluate in A.
rewrite crepSem.evaluate_eqn in A|-*;cbn[crepSem.evaluate_body]in A|-*.
destruct(crepSem.clock s=?0);[right;injection A;auto|left;apply N.le_refl].
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower p s + due r post + surplus p post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;
try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all: cbn[surplus seg free_layer cycles]in *;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yaji. destruct(crepSem.eval s e)as[w|]; [|injection E as <- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as <- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay : o<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
pose proof(Ykx8 lower _ _ _ _ A)as Disc.
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay ltac:(intros ->;injection E as <- _;congruence))as left.
destruct o as[o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros[= ->];injection E as <- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as <- <-;cbn[due]in *;destruct Disc;try congruence;lia. }
destruct(ticks_only p1).
all: destruct Disc;[|discriminate];cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold YbF2. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:T;rewrite E;
[specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];
destruct outcome as[[| | | | | | ]|];cbn[due]in *;lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:guard; [|injection E as <- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as <- <-;reflexivity || (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in *.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok : x<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
assert(entry_clock : crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok ltac:(intros ->;injection E as <- _;congruence))as body_bound.
assert(paid : comparison_cost e+free_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHf due]in *;try solve[injection E as <- <-;cbn[due];lia].
all: pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as <- <-;cbn[due crep_block_ticks].
+ congruence.
+ apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound : table_rate -> forall p(s : crepSem.state a F)r u,crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all : forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End QdWs.

Module QcoU.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbi6 Qbs7 QdWs.
Definition guest_entry_grade input mem k := crep_steps(crepLang.Call None(strlit "main") [])
(YHR(crepSem.set_clock k(YCJ input mem))).
End QcoU.

Module QdWt.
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

Import QaGM.

Import QaIc.
Import Qbi8 Qbhn Qbi9 Qbja Qbjb Qbjc.
Local Open Scope fmap_scope.
Import QaQT.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg(p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q(seg r post)
| crepLang.If e q r => comparison_cost e + N.max(seg q post) (seg r post) + 1
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some(_,None)=>1+(fee name+(post-rate)-rate) | Some(_,Some(_,h))=>3+(fee name+N.max(post-rate) (seg h post)-rate)end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max(cycles q) (cycles r)
| crepLang.While e q => N.max(comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call(Some(_,Some(_,h)))_ _ => cycles h
| _=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
| Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname(list N * crepLang.prog a).
Definition table_rate := forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
seg p 0<=fee name /\ cycles p<=rate.
Definition segment_bound(g : @grader a F)cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s + due r post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate(crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower(crepLang.Call k name es)s + due r post <= seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as <- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as <- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as <- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as <- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as <- <-;destruct k as[[vs[[eid h]|]]|];cbn[YzP due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s))in *.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok : br<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b : crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid : lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | | n | n | vs | eid | f]|];try(injection E as <- _;congruence).
all: destruct k as[[rts[[tag h]|]]|];cbn[YzP due]in *.
all: repeat match type of E with context[if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] => destruct(OPT_MMAP f xs)eqn:? in E |- * end.
all: try solve[injection E as <- _;congruence].
all: try solve[injection E as <- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in *.
assert(Cmid : crepSem.code sh=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in *.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s + due r post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;
try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[eapply call_segment;eassumption].
all: cbn[seg grade_layer cycles]in *;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yaji. destruct(crepSem.eval s e)as[w|]; [|injection E as <- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as <- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay : o<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o as[o|]; [destruct o;injection E as <- <-;cbn[due]in *;lia|]. cbn[due]in left.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok). replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ post C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ post C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:guard; [|injection E as <- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as <- <-;reflexivity || (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in *.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok : x<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
assert(entry_clock : crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid : comparison_cost e+grade_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHf due]in *;try solve[injection E as <- <-;cbn[due];lia].
all: pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p(s : crepSem.state a F)r u,crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all : forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End QdWt.

Module QdWu.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI QdWt.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))FrontendCrep.crep.
Definition fee_step r(f:funname->N):=
let m:=alist_to_fmap(List.map(fun p=>(fst p,seg f r(snd p)0))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r(fees r k)end.
Definition fee28:=fees 28 8.
Definition entry_ok(f:funname->N) (p:funname * crepLang.prog 64):=
andb(N.leb(seg f 28(snd p)0) (f(fst p))) (N.leb(cycles f 28(snd p))28).
Lemma checked_table:List.forallb(entry_ok fee28)prgs=true /\ fee28(strlit "main")<=28.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate28 : table_rate fee28 28(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP FrontendCrep.crep name)as[[args body]|]eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YCJ input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=28*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YCJ input mem))in *.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in run.
pose proof(crep_steps_bound fee28 28 _ rate28(crepLang.Call None(strlit "main") []) (YHR s)r(YHR u))as B.
assert(C:crepSem.code(YHR s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold YHR;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YCJ input mem)).
rewrite Ybsb;reflexivity. }
specialize(B C(N.le_0_l _)run ok).
assert(Z:seg fee28 28(crepLang.Call(a:=64)None(strlit "main") [])0 = 0).
{ change(0+(fee28(strlit "main")-28)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QdWu.

Module QdWv.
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
Import Qb7A.
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Definition allowance(b:bool)(r:option(result a)):N:=if b && negb(bad_fun_return r)then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct(_ && _);lia. Qed.
Lemma known_regs(s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N(word_loc a))p:valid sizes s -> find_code d rr(code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(Ybgw sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(Ybgw sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space(t : state a c ffi_t) : set_stack_space(stack_space t)t=t.
Proof. destruct t;reflexivity. Qed.
Lemma related_clock i s t : state_rel i s t -> clock t=clock s.
Proof. intros(cd & _ & -> & _);reflexivity. Qed.
Ltac raw_bound :=
try solve[apply N.le_0_l];
try match goal with H:2*_<=_+allowance true ?r|-_=>pose proof(allowance_cap true r)end;
try match goal with H:2*_<=_+allowance(negb ?d) ?r|-_=>pose proof(allowance_cap(negb d)r)end;
try match goal with H:2*_<=_+allowance ?z NONE|-_=>replace(allowance z NONE)with 0 in H by(destruct z;reflexivity)end;
repeat match goal with H : state_rel ?i ?u ?v |- _ =>
let X:=fresh in pose proof(related_clock i u v H)as X;clear H end;
repeat match goal with H:evaluate(_,?u)=(_,?v) |- _ =>
let X:=fresh in pose proof(evaluate_clock _ _ _ _ H)as X;clear H end;
unfold dec_clock,empty_env in *;stk_fields;cbn[clock set_code set_clock set_stack_space set_var set_regs]in *;lia.
Definition raw_post(b:bool) (i : spt N) (r : option(result a)) (s1 t : state a c ffi_t) (q : prog a) : Prop :=
exists ck t1 k1,
2*ck<=clock t-clock s1+allowance b r /\ state_rel i s1 t1 /\
evaluate(q,set_clock(clock t + ck)t) = (r,set_stack_space k1 t1) /\
(r <> SOME TimeOut /\ r <> SOME(Halt(Word(n2w 2))) -> k1 = stack_space t1).

Lemma simple_price b i(p : prog a)s t r s1 :
simple p = true -> evaluate(p,s) = (r,s1) -> state_rel i s t -> raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct(state_rel_inv _ _ _ Hr)as(c0 & -> & Hr').
destruct(evaluate_simple_set_code p s r s1 c0 Hs He)as[Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r,set_clock_clock,E. f_equal.
- intros _;reflexivity.
Qed.
Lemma same_code_price b i(q : prog a)s s1 c0 r :
state_rel i s(set_code c0 s) -> code s1 = code s ->
evaluate(q,set_code c0 s) = (r,set_code c0 s1) ->
raw_post b i r s1(set_code c0 s)q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r,set_clock_clock,E. reflexivity.
- intros _;reflexivity.
Qed.
Theorem raw_simulation : forall(x : prog a * state a c ffi_t)t i r s1,
evaluate x = (r,s1) -> r <> SOME Error -> state_rel i(snd x)t -> forall b,valid sizes(snd x) -> legal sizes b(fst x)=true ->
raw_post b i r s1 t(comp_top i(fst x)) /\ raw_post b i r s1 t(comp i(fst x)).
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Hrel b V Legal;cbn[fst snd]in *.
destruct(simple p)eqn:Hs.
{ destruct(simple_comp i p Hs)as[E1 E2];rewrite E1,E2;split;eapply simple_price;eauto. }
destruct p;try discriminate Hs;cbn[legal]in Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct o as[[rh[lr[l1 l2]]]|].
2: {  
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (Call NONE s0 o0))by(split;exact G).
destruct(find_code s0(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as <- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' & Oi' & Ef').
destruct(negb(bool_decide(o0 = NONE)))eqn:Eh; [injection He as <- <-;congruence|].
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Eh,Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hlt : eval_lt(prog0,dec_clock s) (Call NONE s0 o0,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(known_regs s _ _ _ V Ef))as[(ck & t1 & k1 & Bk1 & R & E & K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+ cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',Eh,clock_set_clock'.
replace(clock s + ck =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate,E,Eb. reflexivity. }
set(h' := match o0 with None => None | Some(p2, (k1,k2)) => Some(comp i p2, (k1,k2))end).
enough(G : raw_post b i r s1(set_code cd s) (Call(Some(comp i rh, (lr, (l1,l2))))s0 h'))
by(assert(Hc : comp i(Call(Some(rh, (lr, (l1,l2))))s0 o0) =
Call(Some(comp i rh, (lr, (l1,l2))))s0 h')
by(subst h';destruct o0 as[[? [? ?]]|];reflexivity);
cbn[comp_top];rewrite Hc;split;exact G).
destruct(find_code s0(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as <- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' & Oi' & Ef').
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock(set_var lr(Loc l1 l2)s)))as[res s2]eqn:Ev.
assert(Hres : res <> SOME Error)by(intros ->;injection He as <- <-;congruence).
assert(Hcs : clock(dec_clock(set_var lr(Loc l1 l2)s)) < clock s)
by(unfold dec_clock;rewrite clock_set_clock';change(clock(set_var lr(Loc l1 l2)s))with(clock s);lia).
assert(Hlt : eval_lt(prog0,dec_clock(set_var lr(Loc l1 l2)s)) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))
by(apply eval_lt_clock;exact Hcs).
assert(Hd : state_rel i' (dec_clock(set_var lr(Loc l1 l2)s)) (set_code cd(dec_clock(set_var lr(Loc l1 l2)s))))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s2 Ev Hres Hd true V(known_regs s _ _ _ V Ef))as[(ck & t1 & k1 & Bk1 & R & E & K)_].
cbn[fst FST]in E;autorewrite with stkcode in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(O2 : state_ok i(code s2))
by(apply(state_ok_mono _(code(dec_clock(set_var lr(Loc l1 l2)s)))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))]).
assert(R' : state_rel i s2 t1)by(apply(state_rel_reindex i'); [exact R|exact O2]).
 
assert(Tcall : forall ck',evaluate(Call(Some(comp i rh, (lr, (l1,l2))))s0 h',
set_clock(clock(set_code cd s) + ck') (set_code cd s)) =
match evaluate(comp_top i' prog0,set_code cd(set_clock(clock(dec_clock(set_var lr(Loc l1 l2)s)) + ck')
(dec_clock(set_var lr(Loc l1 l2)s))))with
| (SOME(Result x),s3) =>
if negb(bool_decide(x = Loc l1 l2))then(SOME Error,s3)else evaluate(comp i rh,s3)
| (SOME(Exception x),s3) =>
match h' with
| NONE => (SOME(Exception x),s3)
| SOME(h, (l1,l2)) => if negb(bool_decide(x = Loc l1 l2))then(SOME Error,s3)else evaluate(h,s3)
end
| (NONE,s3) => (SOME Error,s3)
| (SOME(Break _),s3) => (SOME Error,s3)
| (SOME(Continue _),s3) => (SOME Error,s3)
| (res,s3) => (res,s3)
end).
{ intros ck'. rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',clock_set_clock'.
replace(clock s + ck' =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as[[x|x|n|n|w| |f|]|];try(injection He as <- <-;congruence);try congruence.
+  
destruct(bool_decide(x = Loc l1 l2))eqn:Ex;cbn[negb]in He; [|injection He as <- <-;congruence].
assert(Hk : k1 = stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2 : eval_lt(rh,s2) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr R' b(YbSc sizes _ _ _ _ Ev V) (proj1(andb_prop _ _ Legal)))as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[fst FST]in E2.
exists(ck + ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : SOME(Result x) <> SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3,Ex. exact E2.
+  
subst h'. destruct o0 as[[h[k1' k2']]|];cbn beta iota in He |- *.
* destruct(bool_decide(x = Loc k1' k2'))eqn:Ex;cbn[negb]in He; [|injection He as <- <-;congruence].
assert(Hk : k1 = stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2 : eval_lt(h,s2) (Call(Some(rh, (lr, (l1,l2))))s0(Some(h, (k1',k2'))),s))
by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr R' b(YbSc sizes _ _ _ _ Ev V) (proj2(andb_prop _ _ Legal)))as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[fst FST]in E2.
exists(ck + ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : SOME(Exception x) <> SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3. cbn beta iota. rewrite Ex. exact E2.
* injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+   injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+   injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+   injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
-  
pose proof(andb_prop _ _(proj2(andb_prop _ _ Legal)))as[LeftP RightP].
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p1,s))as[res s']eqn:Ev.
assert(Hlt1 : eval_lt(p1,s) (Seq p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(GA : raw_post b i r s1(set_code cd s) (Seq(comp i p1) (comp i p2))).
{ destruct res as[res0|].
- injection He as <- <-.
destruct(IH _ Hlt1 _ i _ _ Ev Hr Hr' b V LeftP)as[_(ck & t1 & k1 & Bk1 & R & E & K)].
exists ck,t1,k1;split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn[FST fst]in E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E. reflexivity.
- destruct(IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate)Hr' b V LeftP)as[_(ck & t1 & k1 & Bk1 & R & E & K)].
assert(Hk : k1 = stack_space t1)by(apply K;split;discriminate). subst k1.
cbn[FST fst]in E;rewrite with_stack_space in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(Hlt2 : eval_lt(p2,s') (Seq p1 p2,s)).
{ destruct(N.eq_dec(clock s') (clock s))as[Ec|Ec];
[right;split; [exact Ec|cbn[psize fst];lia]|left;cbn[snd];lia]. }
destruct(IH _ Hlt2 _ i r s1 He Hr R b(YbSc sizes _ _ _ _ Ev V)RightP)as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[FST fst]in E2.
exists(ck + ck2),t2,k2;split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : @NONE(result a) <> SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3. exact E2. }
split; [cbn[comp_top];exact GA|].
cbn[comp];unfold comp_seq.
destruct(dest_case p1 p2)as[[k dest]|]eqn:Edc; [|exact GA].
destruct(sptree.lookup dest i)as[l|]eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as[-> ->]. clear GA Hlt1.
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(O _ _ Eli)as[q Eq].
destruct(L _ _ Eq)as(i' & Oi' & Eq'). cbn[comp_top comp]in Eq'.
 
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(use_stack s)eqn:Eus;cbn[negb]in Ev; [|injection Ev as <- <-;injection He as <- <-;congruence].
destruct(LENGTH(stack s) <? stack_space s + k)eqn:Elen;
[injection Ev as <- <-;injection He as <- <-;congruence|].
injection Ev as <- <-. apply N.ltb_ge in Elen.
 
rewrite evaluate_eqn in He;cbn[evaluate_body find_code]in He.
change(code(set_stack_space(stack_space s + k)s))with(code s)in He.
rewrite Eq, (proj2(bool_decide_spec(@NONE(prog a * (N * N)) = NONE))eq_refl)in He. cbn[negb]in He.
change(clock(set_stack_space(stack_space s + k)s))with(clock s)in He.
set(s'' := set_stack_space(stack_space s + k)s)in He.
assert(Hcd : forall X : state a c ffi_t,code X = cd -> sptree.lookup dest(code X) = SOME(Seq(StackAlloc l) (comp i' q)))
by(intros X ->;exact Eq').
destruct(clock s =? 0)eqn:Ez.
{  
injection He as <- <-. apply N.eqb_eq in Ez.
destruct(l =? k)eqn:E1; [|destruct(l <? k)eqn:E2].
- exists 0, (set_code cd(empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+ rewrite N.add_0_r,set_clock_clock;erewrite ev_rawcall by(apply Hcd;reflexivity).
stk_fields;rewrite Ez;reflexivity.
+ intros[H _];congruence.
- apply N.ltb_lt in E2.
exists 0, (set_code cd(empty_env s'')), (stack_space s + (k - l)). split; [raw_bound|]. split; [|split].
+ apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+ rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_none _ _ _ _(ev_stackfree(k - l) (set_code cd s)Eus ltac:(stk_fields;lia))).
erewrite ev_rawcall by(apply Hcd;reflexivity). stk_fields;rewrite Ez;reflexivity.
+ intros[H _];congruence.
- exists 0, (set_code cd(empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+ rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_some _ _ _(empty_env(set_code cd s))TimeOut)
by(rewrite ev_tick;stk_fields;rewrite Ez;reflexivity).
reflexivity.
+ intros[H _];congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite(evaluate_eqn(Seq(StackAlloc l)q))in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
rewrite(ev_stackalloc l(dec_clock s'')Eus)in He.
replace(stack_space(dec_clock s''))with(stack_space s + k)in He by reflexivity.
destruct(stack_space s + k <? l)eqn:Ea.
{  
cbn beta iota in He;cbn[bad_fun_return]in He. injection He as <- <-.
apply N.ltb_lt in Ea.
replace(l =? k)with false by(symmetry;apply N.eqb_neq;lia).
replace(l <? k)with false by(symmetry;apply N.ltb_ge;lia).
exists 0, (set_code cd(empty_env(dec_clock s''))), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+ rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_none _ _ _(dec_clock(set_code cd s)))
by(rewrite ev_tick;replace(clock(set_code cd s) =? 0)with false
by(symmetry;apply N.eqb_neq;exact Ez);reflexivity).
rewrite(ev_seq_some _ _ _(empty_env(dec_clock(set_code cd s))) (Halt(Word(n2w 2))))
by(rewrite ev_stackalloc by exact Eus;
replace(stack_space(dec_clock(set_code cd s)) <? l - k)with true
by(symmetry;apply N.ltb_lt;unfold dec_clock;stk_fields;lia);
reflexivity).
reflexivity.
+ intros[_ H];congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set(s3 := set_stack_space(stack_space s + k - l) (dec_clock s''))in He.
destruct(evaluate(q,s3))as[res2 s4]eqn:Eq3.
destruct(bad_fun_return res2)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hc3 : clock s3 = clock s - 1)by reflexivity.
assert(Hlt3 : eval_lt(q,s3) (Seq(StackFree k) (Call NONE(inl dest)NONE),s))
by(apply eval_lt_clock;rewrite Hc3;lia).
assert(Hd3 : state_rel i' s3(set_code cd s3))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
pose proof(proj1 V _ _ Eq)as Safe.
unfold Ybo1 in Safe;cbn[legal]in Safe.
assert(BodyOk:legal sizes(negb(receives dest))q=true).
{ destruct(receives dest);cbn in Safe|-*;repeat rewrite Bool.andb_true_iff in Safe;tauto. }
destruct(IH _ Hlt3 _ i' res2 s4 Eq3 Hr Hd3(negb(receives dest))V BodyOk)as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[FST fst]in E2. autorewrite with stkcode in E2.
assert(R2' : state_rel i s4 t2).
{ apply(state_rel_reindex i'); [exact R2|].
apply(state_ok_mono _(code s3)); [exact O|exact(proj2(evaluate_mono _ _ _ _ Eq3))]. }
destruct(l =? k)eqn:E1; [apply N.eqb_eq in E1;subst l|destruct(l <? k)eqn:E2'].
+ exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by(apply Hcd;reflexivity).
replace(clock(set_clock(clock(set_code cd s) + ck2) (set_code cd s)) =? 0)with false
by(symmetry;apply N.eqb_neq;stk_fields;lia).
replace(dec_clock(set_clock(clock(set_code cd s) + ck2) (set_code cd s)))
with(set_code cd(set_clock(clock s3 + ck2)s3)).
* rewrite E2,Eb;reflexivity.
* subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+ apply N.ltb_lt in E2'.
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context[evaluate(Seq(StackFree ?n) ?p2, ?X)] =>
rewrite(ev_seq_none _ p2 X _(ev_stackfree n X Eus
ltac:(unfold set_clock,set_code;cbn[stack_space stack];lia)))end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with |- context[(clock ?X =? 0)] =>
replace(clock X =? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with |- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3 + ck2)s3))end.
* rewrite E2,Eb;reflexivity.
* subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+ apply N.ltb_ge in E2'. assert(Hlk : k < l)by(apply N.eqb_neq in E1;lia).
assert(Ad:allowance b res2=1 /\ allowance(negb(receives dest))res2=0).
{ pose proof(proj1(andb_prop _ _ Legal))as Edge;unfold YfSz in Edge.
cbn[dest_case]in Edge.
destruct(lookup dest sizes)as[sz|]eqn:Sz;[|discriminate].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as[[Z _]_];apply N.eqb_eq in Z;subst sz.
rewrite N.leb_gt in * || idtac.
destruct(l<=?k)eqn:Lt;[apply N.leb_le in Lt;lia|].
destruct b,(receives dest);try discriminate Edge;unfold allowance;rewrite Eb;auto. }
exists(ck2 + 1),t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
rewrite(ev_seq_none _ _ _(dec_clock(set_clock(clock(set_code cd s) + (ck2 + 1)) (set_code cd s))))
by(rewrite ev_tick;replace(clock(set_clock(clock(set_code cd s) + (ck2 + 1)) (set_code cd s)) =? 0)
with false by(symmetry;apply N.eqb_neq;stk_fields;lia);reflexivity).
match goal with |- context[evaluate(Seq(StackAlloc ?n)_, ?X)] =>
rewrite(ev_seq_none _ _ _(set_stack_space(stack_space X - n)X))
by(rewrite ev_stackalloc by exact Eus;
replace(stack_space X <? n)with false by(symmetry;apply N.ltb_ge;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[stack_space];lia);
reflexivity)end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with |- context[(clock ?X =? 0)] =>
replace(clock X =? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with |- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3 + ck2)s3))end.
* rewrite E2,Eb;reflexivity.
* subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[x|]eqn:Ex; [|injection He as <- <-;congruence].
destruct(get_var_imm r0 s)as[y|]eqn:Ey; [|injection He as <- <-;congruence].
cbn[comp_top comp].
destruct(wordSem.word_cmp c0 x y)as[[|]|]eqn:Ec; [| |injection He as <- <-;congruence];
[assert(Hlt : eval_lt(p1,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)
|assert(Hlt : eval_lt(p2,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)];
(destruct(IH _ Hlt(set_code cd s)i r s1 He Hr Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto))as[_(ck & t1 & k1 & Bk1 & R & E & K)];
enough(G : raw_post b i r s1(set_code cd s) (If c0 n r0(comp i p1) (comp i p2)))by(split;exact G);
exists ck,t1,k1;split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn;cbn[evaluate_body];
rewrite get_var_set_clock,get_var_imm_set_clock,get_var_set_code,get_var_imm_set_code,Ex,Ey,Ec;
exact E).
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (Loop(comp i p)))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p,s))as[res s']eqn:Ev.
assert(Hlt : eval_lt(p,s) (Loop p,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(Hres : res <> SOME Error)by(intros ->;cbn in He;injection He as <- <-;congruence).
destruct(IH _ Hlt _ i res s' Ev Hres Hr' b V Legal)as[_(ck & t1 & k1 & Bk1 & R & E & K)].
cbn[fst FST]in E.
assert(Ax:allowance b(exit_loop res)=allowance b res).
{ destruct res as[[| |n| | | | |]|];try reflexivity;cbn[exit_loop];destruct(n=?0);reflexivity. }
destruct(cont_loop res)eqn:Ecl.
2: { injection He as <- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl;reflexivity.
- intros[H1 H2];apply K;split;intros ->; [apply H1|apply H2];reflexivity. }
assert(NoPay:allowance b res=0)by(destruct(cont_loop_IMP res Ecl)as[->| ->];destruct b;reflexivity).
assert(Hk : k1 = stack_space t1)
by(apply K;destruct(cont_loop_IMP res Ecl)as[->| ->];split;discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as(cd1 & D1 & Et1 & O1 & L1).
destruct(clock s' =? 0)eqn:Ez.
{ injection He as <- <-. exists ck, (empty_env t1), (stack_space(empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1;rewrite empty_env_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl.
replace(clock t1)with(clock s')by(subst t1;reflexivity). rewrite Ez,with_stack_space;reflexivity.
- intros[H _];congruence. }
apply N.eqb_neq in Ez.
assert(Hcl : clock s' <= clock s)by exact(evaluate_clock _ _ _ _ Ev).
assert(Hlt2 : eval_lt(STOP(Loop p),dec_clock s') (Loop p,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i(dec_clock s') (dec_clock t1))
by(subst t1;rewrite dec_clock_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity).
destruct(IH _ Hlt2 _ i r s1 He Hr Hd b(YbSc sizes _ _ _ _ Ev V)Legal)as[_(ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn[fst FST]in E2;unfold STOP in E2;cbn[comp]in E2.
exists(ck + ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt : res <> SOME TimeOut)by(destruct(cont_loop_IMP res Ecl)as[->| ->];discriminate).
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3,Ecl,clock_set_clock'.
assert(Hc1 : clock t1 = clock s')by(subst t1;reflexivity).
replace(clock t1 + ck2 =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by lia. unfold STOP;exact E2.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (JumpLower n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[[x|]|]eqn:Ex;try(injection He as <- <-;congruence).
destruct(get_var n0 s)as[[y|]|]eqn:Ey;try(injection He as <- <-;congruence).
destruct(word_cmp Lower x y)eqn:Ec.
2: { injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;
rewrite Ex,Ey,Ec;reflexivity. }
cbn[find_code]in He.
destruct(sptree.lookup n1(code s))as[prog0|]eqn:El; [|injection He as <- <-;congruence].
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' & Oi' & El').
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite Ex,Ey,Ec.
cbn[find_code];rewrite El',Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hlt : eval_lt(prog0,dec_clock s) (JumpLower n n0 n1,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(Ybgw sizes s _ _ V El))as[(ck & t1 & k1 & Bk1 & R & E & K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+ cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite ?get_var_set_clock,Ex,Ey,Ec.
cbn[find_code];rewrite El',clock_set_clock'.
replace(clock s + ck =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (StoreConsts n n0 o))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(negb(use_store s))eqn:E1; [injection He as <- <-;congruence|].
destruct(negb(use_alloc s) && IS_SOME o)%bool eqn:E2; [injection He as <- <-;congruence|].
destruct(check_store_consts_opt n n0 o(code s))eqn:E3;cbn[negb]in He; [|injection He as <- <-;congruence].
destruct(store_const_sem n n0 s)as[r' s']eqn:E4;injection He as -> ->.
apply same_code_price; [exact Hr'|apply(store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite E1,E2.
replace(check_store_consts_opt n n0 o cd)with true.
+ cbn[negb];rewrite E4;reflexivity.
+ symmetry;destruct o as[m|]; [|reflexivity]. cbn[check_store_consts_opt]in E3 |- *.
apply bool_decide_spec in E3;apply bool_decide_spec.
destruct Hr' as(c1 & _ & Ec1 & _ & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ E3)as(i' & _ & ->). reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (LocValue n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(classical_dec(loc_check(code s) (n0,n1)))as[Hl|]; [|injection He as <- <-;congruence].
injection He as <- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
destruct(classical_dec(loc_check cd(n0,n1)))as[_|Hn]; [reflexivity|exfalso;apply Hn].
destruct Hr' as(c1 & D & Ec1 & _ & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct Hl as[[-> Hd]|(m & e & Hm & Hin)]; [left;split; [reflexivity|rewrite D;exact Hd]|].
right. destruct(L _ _ Hm)as(i' & _ & Hm'). exists m, (comp_top i' e);split; [exact Hm'|].
rewrite(proj2(get_labels_comp i' e));exact Hin.
-   discriminate Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd & -> & Hr').
cbn[comp_top comp];enough(G : raw_post b i r s1(set_code cd s) (RawCall n))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(sptree.lookup n(code s))as[prog0|]eqn:El; [|injection He as <- <-;congruence].
destruct(dest_Seq prog0)as[[x body]|]eqn:Eds; [|injection He as <- <-;congruence].
assert(prog0 = Seq x body)as -> by(destruct prog0;cbn in Eds;congruence).
pose proof Hr' as(c1 & D & Ec1 & O & L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' & Oi' & El'). cbn[comp_top]in El'.
destruct(clock s =? 0)eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
assert(Hlt : eval_lt(body,dec_clock s) (RawCall n,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd : state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(proj2(andb_prop _ _(proj2(andb_prop _ _(Ybgw sizes s _ _ V El))))))as[_(ck & t1 & k1 & Bk1 & R & E & K)].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+ cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite clock_set_clock'.
replace(clock s + ck =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds(s : state a c F)start k r u :
ALL_DISTINCT(MAP FST ds) -> code s=fromAList ds ->
valid(collect_info ds LN)s ->
evaluate(Call None(inl start)None,set_clock k s)=(r,u) -> r<>Some Error ->
exists fuel v,2*fuel<=3*k /\
evaluate(Call None(inl start)None,set_clock fuel(set_code(fromAList(compile ds))s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc V E Hr.
set(i := collect_info ds LN).
assert(Hrel : state_rel i(set_clock k s) (set_clock k(set_code(fromAList(compile ds))s))).
{ exists(fromAList(compile ds)). split; [|split; [reflexivity|split]].
- change(code(set_clock k s))with(code s);rewrite Hc;apply domain_fromAList_compile.
- change(code(set_clock k s))with(code s);rewrite Hc;apply state_ok_collect_info;exact HD.
- change(code(set_clock k s))with(code s);rewrite Hc. intros n b Hn.
exists i;split; [apply state_ok_collect_info;exact HD|].
rewrite sptree.lookup_fromAList in Hn |- *. unfold compile;fold i.
rewrite ALOOKUP_MAP;cbv beta;rewrite Hn;reflexivity. }
destruct(raw_simulation i(Call NONE(inl start)NONE,set_clock k s)_ i r u E Hr Hrel false V eq_refl)
as[(ck & t1 & k1 & B & R & run & _)_].
exists(k+ck),(set_stack_space k1 t1). change(2*ck<=k-clock u+0)in B. split; [lia|].
split; [exact run|]. destruct R as(cd & _ & -> & _);reflexivity.
Qed.
End QdWv.

Module Qdgu.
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
Import Qb7A.
Definition approved:=List.forallb(fun t=>Ybo1 idx(fst t) (snd t))ds.
Eval vm_compute in List.map fst(List.filter(fun t=>negb(Ybo1 idx(fst t) (snd t)))ds).
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
End Qdgu.

Module QdWw.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qbqy QaNI.



Import FrontendWords.
Import QaZx Qboy.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qbas QbvB.



Import Qbyq Qbyr.

Import stackSem.
Import QbBQ QbBR QbvC ExactAllocation.

Import QbFg QaNJ QbFh AllocationInit QbFi.



Import QaUh QbII.



Import Qbjd.
 
Import Qbs8 QceX QceY.
Theorem stack_run_word {c} ac regs lens(w : wordSem.state 64(N*c)HostMemory) (t : stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=2*n+10 /\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as(k & r & u & bound & run & answer & obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok : r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx & depth & fits).
destruct(QceY.priced_entry ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens
YjSd eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as(extra & v & z & cost & exec & nz1 & nz2 & post).
change(extra<=k+10)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_ & _ & over). rewrite depth in over;cbn in over;lia.
Qed.


Theorem guest_half_entry {c} (t : stackSem.state 64 c HostMemory)k r u :
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->
exists fuel v,2*fuel<=3*k /\ stackSem.evaluate(stackLang.Call None(inl first_name)None,
stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok. rewrite <- RawCalls.rawCalls_eq.
eapply QdWv.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof Qdgu.approved_ok as G.
unfold Qdgu.approved in G;rewrite List.forallb_forall in G.
exact(G(d,p)H).
Qed.
Theorem raw_run_word {c} ac regs lens(w : wordSem.state 64(N*c)HostMemory) (t : stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=3*n+15 /\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)
as(k & wr & u & bound & run & answer & obs).
assert(ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(guest_half_entry t k _ u codeT Empty run ok)as(fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w : wordSem.state 64(N*c)HostMemory) (t : stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in
stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=3*n+15 /\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)
as(k & wr & u & bound & run & answer & obs).
assert(ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(Yeaq rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v & exec & trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n :
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
let oracle := (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init YM4(fromAList StackRemoval.removed)rename_oracle s in
let before := stack_removeProof.make_init_any YGt YBK bm space oracle false(asm.addr_offset ac)YxY(fromAList StackAllocation.allocated)removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false(asm.addr_offset ac)YGt YBK YxY bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList StackNames.renamed -> compile_oracle s=(I ## (stack_names.compile YM4 ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
YaIO allocated out events n ->
exists fuel wr v,fuel<=3*n+15+1 /\
stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YRX(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YRX raw).
{ apply Yeat;[apply Yeap,guest_allocation_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply YeAz;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YRX(regs raw)raw=before).
{ apply Yeau; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold YRX;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YRX(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)
as(k & wr & u & bound & exec & ans & obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as(v & run & trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QdWw.

Module QdWx.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA QbkL QaMa QaNI QaZx.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbkN QbBX Q0M QbmH QnM Qaj QfX Qbas Qbjd.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import Qbs8.

Import QbFj QbVV QbDI QbTQ QbvD.


 
Import QcbW QcbX Qck2 Qbuy QdWw.
Theorem word_renamed_runs : forall n,word_inputs n -> renamed_run_budget(3*n+15+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k & r & u & bound & E & outcome & trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=3*n+15+1 /\
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
YSP wr out /\ events=io_events(stackSem.ffi v)).
2:{ destruct goal as(fuel & wr & v & B & E1 & O & _);exists fuel;split;[exact B|exists wr,v;exact(conj E1 O)]. }
apply(renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs[]w
(named_start input ms)out events n).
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
End QdWx.

Module Qce4.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qbqy QaNI.



Import FrontendWords.
Import QaZx Qboy.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qbas QbvB.



Import Qbyq Qbyr.

Import stackSem.
Import QbBQ QbBR QbvC ExactAllocation.

Import QbFg QaNJ QbFh AllocationInit QbFi.



Import QaUh QbII.



Import Qbjd.

Import Qbs8 Qbr2 QbY0 QcK0.

 
Lemma loop_budget_at_clock input mem target_mem out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YCJ input mem)) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
exists fuel r u,fuel<=29*SUC cap /\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yam8 input mem fuel target_mem)=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Ycko input mem out events cap M price src)as(q & v & E & O & _).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdWu.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)
as(extra & r & u & bound & run & outcome & trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in *;lia|auto].
Qed.

Theorem word_run_at_clock {c} input mem(w : wordSem.state 64 c HostMemory)out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YCJ input mem)) ->
loop_to_wordProof.state_rel(Yam8 input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
exists k r u,k<=29*SUC cap /\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\
YSP r out /\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k & r & u & B & E & O & obs).
set(s:=Yam8 input mem(wordSem.clock w) (wordSem.memory w))in *.
assert(ok : r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok : loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)
r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v & wr & run & ff & post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Ya54]in O.
- destruct post as(_ & -> & _);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem(w : wordSem.state 64 c HostMemory)out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YCJ input mem)) ->
loop_to_wordProof.state_rel(Yam8 input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
exists k r u,k<=29*SUC cap /\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,
wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\
YSP r out /\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)
as(k & r & u & budget & run & answer & events_ok).
assert(ok : r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)
as(v & compiled & clk & trace & depth).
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import QaCW QaDc QaMA QaNe QaOp QaOq QaQf.
Import QaQU.


Import QaYs QaNJ.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaVO QaUX QaQi.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa1D Qa3K QaUh Qa4Z.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qbau.


Import QbkM.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QboC.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbqA QbkL QaMa QaNI QaZx.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbkN QbBX Q0M QbmH QnM Qaj QfX Qbas Qbjd.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import Qbs8.

Import QbFj QbVV QbDI QbTQ QbvD.



Import QcbW QcbX Qck2 Qbr2.

 
Definition covered_clock C : Prop := forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Yadb input out C.

Theorem clock_word_inputs C : covered_clock C -> word_inputs(29*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YRX));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite <- restored. exact(optimized_run_at_clock input Y1f w out events C Yb1G
(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.

Import QdWx.
End Qce4.

Module QcRP.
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

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbr2 QbY0.
Import QceZ QcAO Qce2 Qbi6 Qbs7 QcoU.
Lemma simplified_billed: billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap YboT).
Proof.
apply fmap_ext;intro f;unfold billed,YboT;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem loop_run_at_clock input mem target_mem out events cap(base:N) :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YCJ input mem)) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
let k:=SUC cap in
exists ck r u,ck<=guest_entry_grade input mem k /\
evaluate(loopLang.Call None(Some first_name) []None,set_clock(k+ck) (metered_initial input mem base target_mem))=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Ycko input mem out events cap source_mem priced src)as(r & u & E & O & obs).
assert(ok : r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YCJ input mem))in *.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R : rels(YHR s)t Ybfo LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel Ybfo(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YCJ input mem)))) (fromAList YbVL)).
rewrite Ybsb,simplified_billed;exact YfBI.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck & final & B & run & S & rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] => change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yeq1 in run.
exists ck,(nc_res r),final;split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m,set_clock(clock(set_clock j z)+m)(set_clock j z)=set_clock(j+m)z)by reflexivity.
unfold t in run;rewrite reset in run. exact run. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.

Import QbkN QbRf Qce4.
End QcRP.

Module QdWy.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QaOT.
 
Local Opaque item_cost.
Lemma scalar_item_decl:YmF(strlit "hdr_uint_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]).
Proof. look_up. Qed.
Theorem scalar_item_ok F:@spec_ok F(strlit "hdr_uint_field") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx & Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_hdr_uint_field,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in *;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "hdr_uint_field",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YXE(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YbZC|apply specs_nil]]. Qed.
Theorem wide_work F:@Ycm F YI(Yh guestFn_hdr_u256_field)field_cost.
Proof.
refine(Yta F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_hdr_u256_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0 |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YXE]in *;unfold after,field_cost in *;apply Hx;lia.
Qed.
Theorem word_work F:@Ycm F YI(Yh guestFn_hdr_word_field)field_cost.
Proof.
refine(Yta F scalar_specs 60 _(List.map strlit["arr";"i"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_hdr_word_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in *;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0 |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;
rewrite <-(n2w_w2n n);set(len8:=w2n n)in *;clearbody len8;rename H into M8 end.
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "j") (strlit "v")len8 60 4000))end;
[exists 0;eexists;split;[lia|split;[reflexivity|unfold after in *;lia]]|].
all:intros l' u b(j & x & Lj & -> & Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in *;apply Hx;lia|reduce;split;intro G];
[apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in *;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in *;lia]].
Qed.
End QdWy.

Module Qb7B.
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
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Import QbIs QbcJ QdWy.
Lemma Yi2U:YmF(strlit "hdr_word_field") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field)One.
Proof. look_up. Qed.
Lemma Yi2P:YmF(strlit "hdr_u256_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field)quad.
Proof. look_up. Qed.
Definition Ye9g:=YarZ(header_table |+ (strlit "hdr_word_field",field_cost) |+ (strlit "hdr_u256_field",field_cost)) (strlit "decode_header").
Lemma Ylfo F:@Ydk F(YaZ Ye9g).
Proof.
unfold Ye9g;apply Ygmt.
exact(YmI _ _ _ _ _ _(YmI _ _ _ _ _ _(Yb0q F)Yi2U(word_work F))Yi2P(wide_work F)).
Qed.
Definition step_price:N:=Eval vm_compute in match YdL(YaZ Ye9g)Yand with Some n=>n|None=>0 end.
Print step_price.
Lemma YlkP F:@Ycm F YI Yand step_price.
Proof. refine(Ye7 _(Ylfo F)_ _ _);vm_compute;reflexivity. Qed.
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Ya4M Yand step_price 256+YdD7)).
Lemma parse_work {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qdx.YbV s YaOn parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Yqr;[|exact E|exact Nt|exact W];intros v V;injection V as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yav;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(Yze YaVr Ybfx en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite YdvD in Run,Work;destruct header_step_counters as(Inc & Stay & _).
eapply N.le_trans;[exact(YcMF _ _ Inc Stay(YlkP F)
en z 0 n out j M(YaS _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Ya4M;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(Ygjj z n(YP _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaP.Ybl(strlit "n")YaVr eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(YaK6 Yarp+YbTJ(strlit "hs")8 YdyK(YbTJ(strlit "hashes")32 YaOn parse_grade)).
Theorem headers_work F:@Ycm F YI headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yarp YcoA)in E,W.
refine(Yze Yarp YcoA s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Ycbc F Yarp(YaK6 Yarp)eq_refl s r t k M).
- intros u G;destruct(YexK _ _ G)as(n & -> & N & Cap).
apply(Ycwk _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Ycwk _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.

Definition headers_price:=Eval vm_compute in headers_grade.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Print headers_price.
End Qb7B.

Module Qb06.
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
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QbIs Qbyc.
Definition Ye3q f:=if bool_decide(f=strlit "htab_set")then Some YbPQ else
if bool_decide(f=strlit "keccak256")then Some Ybk0 else None.
Lemma YkVW F:@Ydk F Ye3q.
Proof.
intros f ps p sh n D;unfold Ye3q.
destruct(bool_decide _)eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-].
assert(S:YmF(strlit "htab_set") [(strlit "t",One);(strlit "key",One);(strlit "value",One)] (Yh guestFn_htab_set)One)by look_up.
rewrite S in D;injection D as _ <- _;exact(YbyW F). }
destruct(bool_decide(f=strlit "keccak256"))eqn:A;[|intros Bad;discriminate Bad].
apply bool_decide_spec in A;subst f;intros[= <-];rewrite YgeW in D;injection D as _ <- _;exact(YdCk F).
Qed.
Definition row_price:=Eval vm_compute in match YdL Ye3q(snd YFf)with Some n=>n|None=>0 end.
Lemma row_work F:@Ycm F YI(snd YFf)row_price.
Proof. refine(Ye7 _(YkVW F)_ _ _);vm_compute;reflexivity. Qed.
Definition rows_extra(g:exp 64)(b:prog 64):=
match g with Cmp _(Var Local k)_ =>Some(if bool_decide(k=strlit "cap")then Ycly
else(YI(While g b)+row_price)*Yj2 16)|_=>None end.
Definition database_quote:=normal_quote_using rows_extra Ycz3(Yh guestFn_nodedb_build).
Definition database_price:N:=Eval vm_compute in match database_quote with Some v=>v|None=>0 end.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_work F:let g:=fst YFf in let b:=snd YFf in
@Ycm F YI(While g b) (YI(While g b)+(YI(While g b)+row_price)*Yj2 16).
Proof.
apply(Yez2 _ _(strlit "slice_arr")(strlit "i")16 1 false row_price);
[apply Yemw|reflexivity|reflexivity|split;reflexivity || discriminate|exact(row_work F)].
Qed.
Lemma database_from F n:database_quote=Some n ->@Ycm F YI(Yh guestFn_nodedb_build)n.
Proof.
intro Q;refine(@YAk F rows_extra Ycz3(YgZF F)_ n _ Q).
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@YdqC F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@Ycm F YI(Yh guestFn_nodedb_build)database_price.
Proof. exact(database_from F _ database_checked). Qed.

Print database_price.
End Qb06.

Module QdWz.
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
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Import QaBN QbIs QaOT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qa7I.
Import QjV Qgi Qgl QmQ QrN Qqf QbEO.
Import Qbvg.


Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some Qb7B.headers_price else if bool_decide(f=strlit "header_hash")then YaZ header_table f else if bool_decide(f=strlit "nodedb_build")then Some Qb06.database_price else Ybn7 f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f])else option_map Y4v(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Ybim si ph eb f.
 
Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+Qb7B.headers_price-2*QbIs.database_price+2*Qb06.database_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YU1(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yaew;
intros t[= <-];unfold open_value,fast_pending,Ybim;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:YdL(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YcQi _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F:@Ydk F fast_static.
Proof.
intros f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(Qb7B.headers_work F)as H;rewrite Qb7B.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(Yb0q F _ _ _ _ _ D).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _ <- _;exact(Qb06.database_work F). }
exact(Yedk F _ _ _ _ _ D).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:
Ycj root start YRp vh ->
Ycj root start(Yh guestFn_state_init)si ->
Ycj root start(Yh guestFn_payload_header)ph ->
Ycj root start(Yh guestFn_execute_block)eb ->
Ycj root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YSo root start _(fast_phase_prices vh si ph eb)_ _ _(YVN _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply Yfu;exact(fast_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem YiIY vh:Yjj YRp vh ->phase_ok Attempt(fast_attempt_rest+vh).
Proof. intro V;refine(Yb9 _ _ _(YaI _ _ Yh1 V));intros input ctxt s0 k(_ & Vh);cbv zeta;intros a b c A B C;exact(fast_reached_attempt _ _ vh a b c Vh A B C). Qed.
End QdWz.

Module QdWA.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qbal Qex.
Import QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.
Local Abbreviation row:=Qavt.bloom_log_row.
Local Abbreviation rows:=Qavt.bloom_rows.

Import QcdX QM9 Qdx QoY Qyy QNp QaBN Qbvd Qi2.
Import QbEQ Qddi Qcy9.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
YP7 s hp out st pad front ->Ya s(strlit "logs")logs ->YaFJ s logs(YrF front out) ->
YmO s logs<=31457280 ->
Qdx.YbV s(Yh guestFn_logs_bloom)41000000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=41000000000000000000000-2000000).
assert(Q:Qdx.YbV s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yze;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YaFJ u logs(YrF front out)).
{ refine(YcI5 s u _ _ Data _);intros a(_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:YmO u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_ & (_ & [Lo|Lo]) & _);apply Keep;[left;exact Lo|right;lia]. }
unfold YmO,QbA.Y8 in Count|-*;rewrite Q;exact Count. }
apply YVM;intros n Nv p Pv i[= <-].
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc u _ _(n2w 8)Lu)(QbA.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc d _ _(n2w 0)Ld)(QbA.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yn6 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yn6 u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(YmO u logs)(YmO u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:YbY u st pad front)by(unfold YbY;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YmO;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yze rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdWA.

Module QbFe.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
Import Qbd.
Import Qaz.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qb4.
Import Qgh.


Import Qcs.


Import QKt.
Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
Import QYS.
Import Qa17.
Import QUD.
Import QuY.
Import Qahu QZl.
Import QqZ Q8z Qf3 QbW Qcb.
Import Qnw.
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
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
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
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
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
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


Import Qa5l.
Import QTe.












Import Qaf.
Import Qcy QbG QbH.
Import Qld QJq.
Import Qhn QAd.
Import Qa5 QaE Qcz Qjy Qap QbE Qce QaZ Qsm Qnb.
Import Qbj1.
Import QcY.




Import QZc.
Import QXt QsH.
Import QbbY QbhH Qao QU Qac.
Import QaYD QaIi QbfJ QzX QbhI.
Import Qa78.


Import Qa35.
Import Qbla QbfK.


Import Qbjw Qo5 QDv.
Import QiN Qok QFR Qagc.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.

Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Qbc8 Qa9m QaWG.
Import QaMN.
Import QlP Qbjt QaYC QbhJ.
Import Qxd Qgi Qgl QO1 QhM QkJ QmQ QC8 QaN Qwr Qaa Qa3 QbSc QbR9 QbJi Qa7O.
Import Qaww QaYc QasQ QbY Qbal QbEQ Qb0B Qb0C Qb0D.
Import QaH Qay.

Local Opaque evaluate Yi guestAst source_work.
 
Import QdWA.
Definition bloom_price:N:=41000000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YCB(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YCB p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
 
Definition at_call(s:S)(p:prog 64)(u:S):=(p=YyD /\u=s) \/
exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt /\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI YyD+bloom_price.
Lemma call_quote:Qb6.normal_quote_using(fun _ _=>None)bloom_only YyD=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qdx.YbV s YyD bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YbcU(at_call s)YCB _(fun _ _=>None)bloom_only _ YyD bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls & rt & En & ->)]Step.
+ right;unfold YyD,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+ exfalso;destruct En as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as <-|discriminate Q].
destruct V as[(-> & ->)|(ls & rt & En & ->)].
+ exfalso.
pose proof(no_bloom_body f ps YyD sh D)as X;clear -X;vm_compute in X;discriminate X.
+ exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as <-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YCB p))(Qcr.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:YcJa t raw safe ->YaFJ t raw safe.
Proof.
intros(A & B & C & R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start YB8 e ->reached QG.entry_call start YyD s ->
Yo e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->YbbN e bo raw data m cap ->
lreach YB8 e YyD s ->Qdx.YbV s YyD bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdOX start s YyD M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ R)as[(Bad & _)|(pc & ls & sh & val & z & (vs & Args & Look & _) & Call & _ & Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Me),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w 256)val(proj1 Me)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as <-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in * end.
assert(Sb:s=b).
{ destruct(Qd9.lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(w & _ & Right)]];[discriminate Bad| |].
- destruct(Qd9.lreach_first _ _ _ _ Left)as[(_ & E)|(q & u & E & _)];[exact E|inversion E].
- exfalso;pose proof(Qcr.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in *;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e |+(strlit "heap_ptr",ValWord(Yaa he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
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
match goal with |- Qdx.YbV ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yaa he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yaa he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YP7 entry(Yaa he(n2w 256))he Yc3 Yc2 YF).
{ unfold YP7;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(YedC e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count & _ & Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h & _ & _ & Front & (_ & _ & Fits & Low & High & Top) & _).
change(w2n Yy)with 2952790016 in Top.
change(w2n YF)with 2701132496 in Front;lia.
Qed.

Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YlS d s0 k ->YcrX(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjj YyD bloom_call_price.
Proof.
intros Two Exits;refine(YcjK d _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ YaIa(YaI _ _ Yf7 Exits)))).
intros input ctxt s0 k(D & (Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout) & (Meter & _) & Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(Ycfp input ctxt s0 k D Sites Entries)as Inputs.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH QG.entry_call start 0 U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _);destruct(Inside(N.le_0_l _))as((Seeds & _) & _).
destruct(YedP start s M As)as(b & last & e & Rb & Tail & Way & Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ya5H d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaH _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Ye3D input ctxt s0 k 1 b last e D U1 P1 Seeds(Yde3 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>YdEc start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo & raw & data & m & cap & he & Ae & He & Le & Bo & Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End QbFe.

Module Qdgv.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut.
Definition chunks(x:N):=(heapEnd-x+63)/64.
Lemma Yh10 x:x<heapEnd ->chunks(x+64)<chunks x.
Proof.
intros L;unfold chunks;pose proof(N.div_mod(heapEnd-x+63)64 ltac:(lia));pose proof(N.mod_lt(heapEnd-x+63)64 ltac:(lia)).
pose proof(N.div_mod(heapEnd-(x+64)+63)64 ltac:(lia));lia.
Qed.
Definition YbV2 {F} (s:state 64 F) :=
match eval s YEy with Some(Val(Word w))=>chunks(w2n w) | _=>0 end.
Local Opaque Yi evaluate.
Lemma Yh1W {F} (s t:state 64 F) : mapped s -> evaluate(YTQ,s)=(None,t) ->
YbV2 t<YbV2 s.
Proof.
intros M E;pose proof E as Run;unfold YTQ in E;destruct(Ya3 _ _ _ _ E)as(u & C & S).
destruct(YxW _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YEy)as[actual|]eqn:ptr;try discriminate args.
cbn[YEy local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(YaWb s "p" base idx B I)as A.
pose proof(Ye7j s u _ YEy _ M A C)as Valid.
pose proof(Yor(strlit "p")YTQ 0 eq_refl s base B)as K.
pose proof(Yor(strlit "i")YTQ 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold YbV2,YEy;rewrite A,(YaWb _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YHs in Valid;unfold word_add at 1;rewrite w2n_n2w;
change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small;
[apply Yh10;lia|change heapEnd with 33806089704 in *;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdgv.
