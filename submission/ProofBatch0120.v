From Candidate Require Import ProofBatch0015 ProofBatch0119 ProofBatch0016 ProofBatch0017 ProofBatch0000 ProofBatch0001 ProofBatch0004 ProofBatch0007 ProofBatch0091 ProofBatch0003 ProofBatch0041 ProofBatch0043 ProofBatch0014 ProofBatch0042 ProofBatch0018 ProofBatch0005 ProofBatch0046 ProofBatch0040 ProofBatch0037 ProofBatch0011 ProofBatch0002 ProofBatch0012 ProofBatch0006 ProofBatch0039 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0023 ProofBatch0036 ProofBatch0044 ProofBatch0010 ProofBatch0013 ProofBatch0053 ProofBatch0049 ProofBatch0035 ProofBatch0024 ProofBatch0047 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0026 ProofBatch0057 ProofBatch0062 ProofBatch0051 ProofBatch0063 ProofBatch0068 ProofBatch0076 ProofBatch0034 ProofBatch0069 ProofBatch0075 ProofBatch0082 ProofBatch0061 ProofBatch0060 ProofBatch0045 ProofBatch0052 ProofBatch0059 ProofBatch0025 ProofBatch0020 ProofBatch0028 ProofBatch0032 ProofBatch0065 ProofBatch0050 ProofBatch0073 ProofBatch0072 ProofBatch0087 ProofBatch0095 ProofBatch0022 ProofBatch0070 ProofBatch0106 ProofBatch0117 ProofBatch0074 ProofBatch0077 ProofBatch0071 ProofBatch0080 ProofBatch0089 ProofBatch0019 ProofBatch0085 ProofBatch0090 ProofBatch0096 ProofBatch0094 ProofBatch0078 ProofBatch0100 ProofBatch0097 ProofBatch0093 ProofBatch0086 ProofBatch0114 ProofBatch0111 ProofBatch0083 ProofBatch0064 ProofBatch0066 ProofBatch0067 ProofBatch0009 ProofBatch0084 ProofBatch0092 ProofBatch0081 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0099.
From Galette Require Base Classical.
From Stdlib Require Setoid ZArith FMapPositive NArith List Bool Lia.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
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
From Galette.cakeml.compiler.backend Require backend_common labLang stack_to_lab stackLang wordLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_stack backend lab_filter lab_to_target word_to_word wordConvs.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps wordSem targetSem backendProps stackSem stackProps targetProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof backendProof word_simpProof data_to_word_gcProof.
From InitE.Compilation Require StackNames FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack RawCalls StackAllocation StackRemoval FrontendSimplify FrontendStructs FrontendGlobals Target Complete Sections ConcreteCertificate Frontend.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require gc state_rel comp_semantics.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word panLang pan_globals pan_to_crep pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof pan_to_targetProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler Challenge NatE Observations SubmissionModel SourceOrder SourceFacts SourceAllocation MachineConfigCorrect MachineInterference BackendConfigFacts BaselineArtifactLayout Parameters.
From InitE.Guest Require HostMemory GasLimit Ast.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.semantics.proofs Require semanticsProps evaluateProps.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From InitE.Target Require Configuration ReducedTypes RegisterNameFacts ReducedEncoderCases.
Module QcIV.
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
Import Qa3i Qa3j QcIM QcIN.
Import ZArith.
 
Lemma YhuW {a} R F(r:option(result a)) :bad_fun_return r=false ->charge(Yhu6 R F)r=charge(Yhu5 R F)r.
Proof.
assert(none:forall x,zmax None x=x)by(intros[x|];reflexivity).
destruct r as[[]|];intros E;try discriminate E;try reflexivity;apply none.
Qed.
Lemma YhuX {a} R F(r:option(result a))b:bad_fun_return r=false ->charge F r=Some b ->charge(Yhu5 R F)r=Some(-R+b)%Z.
Proof. destruct r as[[]|];cbn;try discriminate;intros _ ->;reflexivity. Qed.
Section TailCalls.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Lemma YhuY s u:clock s<>0 ->spent s u=(1+spent(dec_clock s)u)%Z.
Proof. intros nz. unfold spent. change(clock(dec_clock s))with(clock s-1). lia. Qed.
Lemma YhuZ R F s res s' t1 t1' (L L':list(line a))n cs bs n' cs' bs' :bad_fun_return res=false ->clock s<>0 ->
(forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+0+K)t1) =labSem.evaluate(labSem.set_clock(labSem.clock t1' +K)t1')) ->len_reg t1'=len_reg t1 ->ptr_reg t1'=ptr_reg t1 ->len2_reg t1'=len2_reg t1 ->ptr2_reg t1'=ptr2_reg t1 ->link_reg t1'=link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') ->
(exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s)s')%Z/\
(halt_view res<>None ->clock s'<=labSem.clock t2) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->exists b ck t2,charge(Yhu5 R F)res=Some b/\ (Z.of_N ck<=b+R*spent s s')%Z/\
(halt_view res<>None ->clock s'<=labSem.clock t2) /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre(b&ck&t2&Ch&bound&remain&Hp).
destruct(YajK ck res s' t1 t1' 0 L L' n cs bs n' cs' bs' Hb Hstep E1 E2 E3 E4 E5 Hpre)as(ck' &t3&le&rest).
{ exists ck,t2. split;[lia|split;[exact remain|exact Hp]]. }
exists(-R+b)%Z,ck',t3. split;[exact(YhuX _ _ _ _ Hb Ch)|]. split;[|exact rest].
rewrite(YhuY _ _ nz),Z.mul_add_distr_l. lia.
Qed.
Theorem credited_Call_none R dest F s:
(forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(Yhu5 R F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(prog a* (N*N)) =NONE)))with false in He
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s=? 0)eqn:Ec0.
- injection He as<- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(call_jump s t1 dest(regs s)prog0 Hs ltac:(lia) (fun _ _=>eq_refl)Ef ltac:(eassumption))as(loc&pc0&El&Hl&Hstep).
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0' &Hcp0&Hl0). rewrite Hl in Hl0. injection Hl0 as<-.
set(t1' :=upd_pc pc0(labSem.dec_clock t1)).
apply(YhuZ R F s _ _ t1 t1' _(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))_ _ _ loc[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+intros K. rewrite N.add_0_r. apply Hstep.
+specialize(IH _ eq_refl Ec0). exact(IH true res s' loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl;reflexivity)).
Qed.
Theorem credited_RawCall R i F s:
(forall x y,lookup i(code s)=Some(Seq x y) ->clock s<>0 ->credited R F(y,dec_clock s)) ->credited R(Yhu5 R F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
destruct prog0 as[| | | | | |p1 body| | | | | | | | | | | | | | | | | | | | | | | | | | | ];cbn[dest_Seq]in He;try(injection He as<- <-;congruence).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s=? 0)eqn:Ec0.
- injection He as<- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0&Hcp0&Hl0).
cbn[call_args]in Hca0. apply Bool.andb_true_iff in Hca0 as[_ Hcab].
cbn[flatten]in Hcp0.
destruct(flatten false p1 i(stack_alloc.next_lab(Seq p1 body)2) [] [])as[xs[nr1 m1]]eqn:F1.
destruct(flatten false body i m1[] [])as[ys[nr2 m2]]eqn:F2.
cbn[FST fst]in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite<- ?app_assoc in Hcp0. cbn[app]in Hcp0.
apply code_installed_append_imp in Hcp0 as[_ Hcp0]. cbn[code_installed is_Label]in Hcp0.
destruct Hcp0 as[Hl1 Hcy].
set(P1:=pc0+LENGTH(FILTER(negb ∘ is_Label) (append xs))).
set(t1' :=upd_pc P1(labSem.dec_clock t1)).
apply(YhuZ R F s _ _ t1 t1' _(append ys)_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+intros K. rewrite N.add_0_r. subst t1'.
apply(jump_taken0 _ i 1(n2w 0) []0); [lia|eassumption|exact Hl1].
+specialize(IH _ _ eq_refl Ec0). destruct(IH false res s' i m1[] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hcab
ltac:(cbn[fst];rewrite F2;exact Hcy)ltac:(subst t1';cbn;rewrite Hl0;reflexivity))as(b&ck&t2&Ch&bound&remain&Hp).
cbn[fst]in Hp. rewrite F2 in Hp. exists b,ck,t2;auto.
Qed.
Theorem credited_JumpLower R r1 r2 i F s:
(forall p,lookup i(code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(Yhu6 R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
destruct(FLOOKUP(regs s)r1)as[[x|]|]eqn:E1;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s)r2)as[[y|]|]eqn:E2;try(injection He as<- <-;congruence).
pose proof(sr_regs _ _ _ _ Hs E1)as R1. pose proof(sr_regs _ _ _ _ Hs E2)as R2.
fl_norm Hci. ci_split.
destruct(asm.word_cmp Lower x y)eqn:Elw.
- cbn[find_code]in He. destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s=? 0)eqn:Ec0.
+injection He as<- <-. congruence.
+apply N.eqb_neq in Ec0.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0&Hcp0&Hl0).
set(t1' :=upd_pc pc0(labSem.dec_clock t1)).
rewrite(YhuW R F res Eb).
apply(YhuZ R F s _ _ t1 t1' _(append(FST(flatten true prog0 i(stack_alloc.next_lab prog0 2) [] [])))_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
*intros K. rewrite N.add_0_r. subst t1'.
apply(jc_taken0 _ Lower r1(Reg r2)i 0(n2w 0) []0); [lia|eassumption| |exact Hl0].
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
*specialize(IH _ eq_refl Ec0). exact(IH true res s' i(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl0;reflexivity)).
- injection He as<- <-.
exists 1%Z, (1+0), (upd_pc(pc t1+1)t1). split; [reflexivity|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|]. eapply post_jump_sub.
+eapply jc_not_taken; [eassumption|]. cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
+apply post_refl,state_rel_with_pc,Hs.
+cbn. lia.
Qed.
End TailCalls.
End QcIV.
Module QcIW.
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
Import ZArith.
Import Qa3i Qa3j QcIM QcIN.
 
Lemma level_lmax x:forall y k,level(lmax x y)k=zmax(level x k) (level y k).
Proof.
unfold level. induction x as[|u x IH];intros[|v y]k;cbn[lmax].
- destruct(N.to_nat k);reflexivity.
- replace(List.nth(N.to_nat k) (@nil(option Z))None)with(@None Z)by(destruct(N.to_nat k);reflexivity).
destruct(List.nth _(v::y)None);reflexivity.
- replace(List.nth(N.to_nat k) (@nil(option Z))None)with(@None Z)by(destruct(N.to_nat k);reflexivity).
destruct(List.nth _(u::x)None);reflexivity.
- destruct(N.to_nat k)as[|m]eqn:E; [reflexivity|]. cbn[List.nth].
specialize(IH y(N.of_nat m)). rewrite Nat2N.id in IH. exact IH.
Qed.
Lemma Yhua d l k:level(List.map(zshift d)l)k=zshift d(level l k).
Proof. unfold level. exact(List.map_nth(zshift d)l None(N.to_nat k)). Qed.
Lemma charge_pmax {a} P Q(r:option(result a)) :charge(pmax P Q)r=zmax(charge P r) (charge Q r).
Proof. destruct r as[[]|];cbn[charge pmax p_next p_return p_raise p_halt p_break p_continue];try reflexivity;apply level_lmax. Qed.
Lemma charge_pshift {a} d P(r:option(result a)) :charge(pshift d P)r=zshift d(charge P r).
Proof. destruct r as[[]|];cbn[charge pshift p_next p_return p_raise p_halt p_break p_continue];try reflexivity;apply Yhua. Qed.
Lemma zmax_left x y b:x=Some b ->exists e,zmax x y=Some e/\ (b<=e)%Z.
Proof. intros ->. destruct y as[d|]; [exists(Z.max b d)|exists b];split;try reflexivity;lia. Qed.
Lemma zmax_right x y b:y=Some b ->exists e,zmax x y=Some e/\ (b<=e)%Z.
Proof. intros ->. destruct x as[d|]; [exists(Z.max d b)|exists b];split;try reflexivity;lia. Qed.
Lemma Yhub {a} R F Q(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(Yhu7 R F Q None)r=Some e/\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yhu7. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite charge_pmax,charge_pshift,EQ. apply zmax_right. reflexivity.
Qed.
 
Definition Yhuc {a} (r:option(result a)) :Z:=match r with None=>1|Some _=>0 end.
Lemma Yhud {a} R F Q K(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(Yhu7 R F Q(Some K))r=Some e/\ (1-R+b+d+Yhuc r<=e)%Z.
Proof.
intros EF EQ. unfold Yhu7. cbv zeta. rewrite EF. cbn[zshift option_map after].
assert(EN:charge(Yhu2 1 Q)r=Some(Yhuc r+d)%Z).
{ destruct r as[x|]; [destruct x;cbn[charge Yhu2 Yhuc p_return p_raise p_halt p_break p_continue]in*;rewrite ?Z.add_0_l;exact EQ|].
cbn[charge Yhu2 Yhuc p_next]in*. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift,EN.
match goal with|- context[zmax ?u(zmax(zshift ?x(Some ?y)) ?v)] =>destruct(zmax_left(zshift x(Some y))v _ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Yhue {a} R F Q K(r:option(result a))b d:p_raise F=Some b ->charge K r=Some d ->exists e,charge(Yhu7 R F Q(Some K))r=Some e/\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yhu7. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite !charge_pmax, !charge_pshift,EQ.
match goal with|- context[zmax ?u(zmax ?v(zshift ?x(Some d)))] =>destruct(zmax_right v(zshift x(Some d))_ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Yhuf {a} R F Q(w:word_loc a)b:p_raise F=Some b ->exists e,charge(Yhu7 R F Q None) (Some(Exception w))=Some e/\ (1-R+b<=e)%Z.
Proof. intros EF. unfold Yhu7. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn[charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma Yhug {a} R F Q H(r:option(result a))b:halt_view r<>None ->charge F r=Some b ->r<>Some TimeOut ->exists e,charge(Yhu7 R F Q H)r=Some e/\ (1-R+b<=e)%Z.
Proof.
intros view EF T. unfold Yhu7. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as[[]|];try congruence;try(contradiction view;reflexivity);cbn[charge p_halt]in EF|-*;rewrite EF;reflexivity.
Qed.
Section AmortizedFlatten.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Lemma Yhuh(s s1 u z:stackSem.state a c ffi_t) :clock s<>0 ->clock s1=clock s-1 ->spent s z=(1+spent s1 u+spent u z)%Z.
Proof. unfold spent. lia. Qed.
 
Theorem Yhui ret_handler lr l1 l2 dest handler R F Q HK s:
(handler=None<->HK=None) ->
(forall p,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Result(Loc l1 l2)),u) ->credited R Q(ret_handler,u)) ->
(forall h k1 k2 K,handler=Some(h,(k1,k2)) ->HK=Some K ->forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Exception(Loc k1 k2)),u) ->credited R K(h,u)) ->credited R(Yhu7 R F Q HK) (Call(Some(ret_handler,(lr,(l1,l2))))dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca Hcah].
apply Bool.andb_true_iff in Hca as[Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn[fst flatten]in Hci|- *.
destruct(flatten false ret_handler n l cs bs)as[xs[nr1 m1]]eqn:F1.
assert(Hci_pre:True ->code_installed(pc t1)
([LabAsm(labLang.LocValue(link_reg t1) (Lab l1 l2)) (n2w 0) []0;compile_jump dest;Label l1 l2 0]
++append xs) (labSem.code t1)).
{ intros _. destruct handler as[[p2[k1 k2]]|].
- destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]. cbn[FST fst]in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as[Hci _].
exact Hci.
- cbn[FST fst]in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof(Hci_pre Logic.I)as Hcp. cbn[app]in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct(clock s=? 0)eqn:Ec0.
{ injection He as<- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set(s' :=set_var(link_reg t1) (Loc l1 l2)s).
set(ta:=inc_pc(upd_reg(link_reg t1) (Loc l1 l2)t1)).
assert(Hsa:state_rel s' ta)by(apply(state_rel_with_pc(pc t1+1)),set_var_upd_reg,Hs).
assert(Ef' :find_code dest(regs s') (code s') =SOME prog0).
{ destruct dest as[d|rr]; [exact Ef|]. cbn[find_code]in Ef|- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct(decide(link_reg t1=rr))as[E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn[regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct(decide(link_reg t1=rr)); [contradiction|exact Ef]. }
match goal with Hl:loc_to_pc l1 l2(labSem.code t1) =SOME ?P|- _=>rename Hl into Hll end.
destruct(call_jump s' ta dest(regs s')prog0 Hsa ltac:(subst ta;cbn;lia) (fun _ _=>eq_refl)Ef'
ltac:(subst ta;cbn[pc inc_pc set_pc upd_reg labSem.set_regs labSem.code];eassumption))as(loc&pc0&El&Hl0&Hstep).
assert(Hl0t:loc_to_pc loc 0(labSem.code t1) =SOME pc0)by exact Hl0.
set(t1' :=upd_pc pc0(labSem.dec_clock ta)).
assert(Hpre_sim:forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+1+K)t1) =labSem.evaluate(labSem.set_clock(labSem.clock t1' +K)t1')).
{ intros K. rewrite(lev_locvalue _(link_reg t1)l1 l2(n2w 0) []0); [|cbn;lia|eassumption].
cbn[labSem.code labSem.set_clock]. rewrite Hll,lupd_reg_clock,linc_pc_clock.
replace(labSem.clock t1+1+K - 1)with(labSem.clock ta+K)by(subst ta;cbn;lia).
exact(Hstep K). }
assert(Hs1' :state_rel(dec_clock s')t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hsa).
destruct(sr_code _ _ _ _ Hsa El)as(Hca0&pc0' &Hcp0&Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as<-.
destruct(evaluate(prog0,dec_clock s'))as[res sP]eqn:Ep.
assert(total:forall z,spent s z=(1+spent(dec_clock s')sP+spent sP z)%Z)by(intros z;apply Yhuh; [exact Ec0|reflexivity]).
assert(HPa:res<>SOME Error ->res<>SOME TimeOut ->exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s')sP)%Z/\ (halt_view res<>None ->clock sP<=labSem.clock t2) /\ fc_post res sP t1' t2 ck(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))loc[] []).
{ intros Hre Hrt. specialize(callee _ eq_refl Ec0). fold s' in callee.
exact(callee true res sP loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta;exact Hca0)ltac:(subst t1' ta;exact Hcp0)ltac:(subst t1' ta;cbn;rewrite Hl0t;reflexivity)). }
assert(T:len_reg t1' =len_reg t1/\ ptr_reg t1' =ptr_reg t1/\ len2_reg t1' =len2_reg t1/\
ptr2_reg t1' =ptr2_reg t1/\ link_reg t1' =link_reg t1/\ labSem.code t1' =labSem.code t1)by(subst t1' ta;repeat split).
destruct T as(T1&T2&T3&T4&T5&T6).
 
assert(Hhd:forall p2 k1 k2 ys nr2 m2,handler=SOME(p2, (k1,k2)) ->flatten false p2 n m1 cs bs= (ys, (nr2,m2)) ->asm_fetch_aux(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (labSem.code t1) =SOME(LabAsm(Jump(Lab n m2)) (n2w 0) []0) /\
loc_to_pc k1 k2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) /\
code_installed(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 ->F2. clear -HciAll F2. rewrite F2 in HciAll. cbn[FST fst]in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite<- ?app_assoc in HciAll. cbn[app]in HciAll.
ci_split. repeat split;assumption. }
change(evaluate(prog0,dec_clock(set_var(link_reg t1) (Loc l1 l2)s)))with(evaluate(prog0,dec_clock s'))in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as[x|]; [|injection He as<- <-;congruence].
destruct x as[w|w|k|k|w| |f|].
-  
destruct(negb(bool_decide(w=Loc l1 l2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP). cbn[charge]in chargeP.
cbn[fc_post halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hll HpreP))as HllP.
destruct(HwP _ HllP)as[HpcP HsP].
assert(HsimP:forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+ (1+ckP) +K)t1) =labSem.evaluate(labSem.set_clock(labSem.clock tP+K)tP)).
{ intros K. replace(labSem.clock t1+ (1+ckP) +K)with(labSem.clock t1+1+ (ckP+K))by lia.
rewrite Hpre_sim,N.add_assoc. apply HevP. }
specialize(normal _ _ eq_refl Ec0 Ep).
destruct(normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcar)ltac:(cbn[fst];rewrite F1;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bR&ckR&tR&chargeR&boundR&remainR&HpR).
cbn[fst]in HpR. rewrite F1 in HpR. cbn[FST fst]in HpR.
cbn[snd]in boundR. rewrite total.
destruct handler as[[p2[k1 k2]]|].
+destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
destruct(Yhud R F Q K r bP bR chargeP chargeR)as(e&chargeE&big).
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
cbn[FST fst]. rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
set(TAIL:=LabAsm(Jump(Lab n m2)) (n2w 0) []0::Label k1 k2 0::append ys++ [Label n m2 0]).
destruct r as[r'|].
*exists e, ((1+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Yhuc]in*;lia|]. split; [exact remainR|].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- apply(post_lines _ _ _ _ _(append xs)); [discriminate|exact HpR].
-- rewrite<- HpcP. subst TAIL. len_tac.
*pose proof HpR as HpR'. cbn[fc_post halt_view OPTION_MAP]in HpR'.
destruct HpR' as(_&_&_&_&_&_&HpreR&HpcR&HsR).
pose proof(isPREFIX_trans' _ _ _ HpreP HpreR)as Hpre1R.
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre1R))as Hj'.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlm Hpre1R))as Hlm'.
exists e, ((1+ckP) + (ckR+ (1+0))),
(upd_pc(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))tR). split; [exact chargeE|]. split; [cbn[Yhuc]in*;lia|]. split; [intros bad;contradiction bad;reflexivity|].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- eapply(post_trans _ _ _ _ _ _ _ _(append xs)TAIL(append xs++TAIL)); [exact HpR| |].
++eapply(post_jump_sub _ _ _ _ _ _[]TAIL).
**eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
**apply post_refl,state_rel_with_pc,HsR.
**rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite<- HpcP. len_tac.
+destruct HK as[K|]; [discriminate(proj1 same eq_refl)|].
destruct(Yhub R F Q r bP bR chargeP chargeR)as(e&chargeE&big).
exists e, ((1+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Yhuc]in*;lia|]. split; [exact remainR|]. cbn[FST fst]. rewrite ?append_Append, ?append_List. cbn[app].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs)_ _ _ HsimP HpR);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
-  
destruct handler as[[p2[k1 k2]]|].
+destruct(negb(bool_decide(w=Loc k1 k2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP). cbn[charge]in chargeP.
cbn[fc_post halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlk HpreP))as HlkP.
destruct(HwP _ HlkP)as[HpcP HsP].
assert(HsimP:forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+ (1+ckP) +K)t1) =labSem.evaluate(labSem.set_clock(labSem.clock tP+K)tP)).
{ intros K. replace(labSem.clock t1+ (1+ckP) +K)with(labSem.clock t1+1+ (ckP+K))by lia.
rewrite Hpre_sim,N.add_assoc. apply HevP. }
cbn[call_args]in Hcah.
destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
specialize(exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct(exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcah)ltac:(cbn[fst];rewrite F2;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bH&ckH&tH&chargeH&boundH&remainH&HpH).
cbn[fst]in HpH. rewrite F2 in HpH. cbn[FST fst]in HpH.
cbn[snd]in boundH. rewrite total.
destruct(Yhue R F Q K r bP bH chargeP chargeH)as(e&chargeE&big).
exists e, ((1+ckP) +ckH),tH. split; [exact chargeE|]. split; [cbn[Yhuc]in*;lia|]. split; [exact remainH|]. cbn[FST fst].
rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append ys)_ _ _ HsimP HpH);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
+injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct HK as[K|]; [discriminate(proj1 same eq_refl)|]. destruct(Yhuf R F Q w bP chargeP)as(e&chargeE&big).
destruct(YajK ckP(Some(Exception w))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest None)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)
(ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct(Yhug R F Q HK(Some(stackSem.Halt w))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
destruct(YajK ckP(Some(stackSem.Halt w))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)
(ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct(Yhug R F Q HK(Some(FinalFFI f))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
destruct(YajK ckP(Some(FinalFFI f))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)
(ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
Qed.
 
Theorem Yhuj R q lr l1 l2 dest h F Q HK s:
(forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R Q(q,u)) ->match h,HK with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R K(k,u)
|_,_=>False end ->credited R(Yhu7 R F Q HK) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Proof.
intros callee normal exceptional. apply Yhui.
- destruct h as[(k&k1&k2)|],HK as[K|];try contradiction exceptional;split;congruence.
- exact callee.
- intros p u E C0 V. exact(normal p _ u E C0 V).
- intros k k1 k2 K -> ->p u E C0 V. exact(exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End QcIW.
Module QcIX.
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
Import ZArith.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n QcIR QcIS QcIT QcIU QcIV QcIW QcIN QcIM.
Lemma zle_refl x:zle x x.
Proof. destruct x;cbn; [lia|exact Logic.I]. Qed.
Lemma zle_trans x y z:zle x y ->zle y z ->zle x z.
Proof. destruct x,y,z;cbn;try tauto;lia. Qed.
Lemma ple_refl P:ple P P.
Proof. repeat split;intros;apply zle_refl. Qed.
Lemma ple_trans P Q S1:ple P Q ->ple Q S1 ->ple P S1.
Proof.
intros(A1&A2&A3&A4&A5&A6) (B1&B2&B3&B4&B5&B6).
repeat split;intros;eapply zle_trans;eauto.
Qed.
Lemma bind_some {A B} (x:option A) (f:A->option B)y:bind x f=Some y ->exists v,x=Some v/\ f v=Some y.
Proof. destruct x as[v|];cbn;intro H; [exists v;auto|discriminate H]. Qed.
Section CoveredState.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(R:Z) (T:table).
 
Lemma Yhuk p s r u:evaluate(p,s)=(r,u) ->credited_state R T s ->credited_state R T u.
Proof.
intros E[C O]. destruct(evaluate_code_bitmaps p s r u E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(C n q L)|].
apply in_map_iff in M as(x& <- &M);apply In_GENLIST_iff in M as(i&bound& ->).
cbn in L;rewrite O in L;discriminate.
- intro i;rewrite Eo;unfold shift_seq;apply O.
Qed.
 
Lemma Yhul s i p F:credited_state R T s ->lookup i(code s)=Some p ->whole T i=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros[K _]L W. destruct(K i p L)as[(C&P&E&W' &le&_)_].
rewrite W in W';injection W' as<-. exists C;auto.
Qed.
Lemma Yhum s i p F:credited_state R T s ->lookup i(code s)=Some p ->any T=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros[K _]L W. destruct(K i p L)as[(C&P&E&W' &le&up)_].
exists C;split;[exact E|exact(ple_trans _ _ _ le(up F W))].
Qed.
Lemma Yhun s i x y F:credited_state R T s ->lookup i(code s)=Some(Seq x y) ->raw T i=Some F ->exists C,cost R T y=Some C/\ ple C F.
Proof. intros[K _]L W. exact(proj2(K i _ L)x y F eq_refl W). Qed.
Lemma Yhuo s(regs:fmap N(word_loc a)) (dest:(N+N)%type)p F:credited_state R T s ->find_code dest regs(code s)=Some p ->target T dest=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros K. destruct dest as[i|reg];cbn[find_code target]; [apply Yhul;exact K|].
destruct(FLOOKUP regs reg)as[[|loc k]|];try discriminate.
destruct(k=?0); [apply Yhum;exact K|discriminate].
Qed.
End CoveredState.
Section Induction.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(R:Z) (T:table).
Hypothesis pos: (0<=R)%Z.
Definition compound(p:prog a) :bool:=match p with|Seq _ _|If _ _ _ _ _|Loop _|Call _ _ _|RawCall _|JumpLower _ _ _=>true|_=>false end.
Hypothesis leaf:forall p s P,compound p=false ->cost R T p=Some P ->credited R P(p,s).
Hypothesis seq:forall c1 c2 P Q s,credited R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) ->credited R Q(c2,u)) ->credited R(pthen P Q) (Seq c1 c2,s).
Hypothesis cond:forall cmp r1 ri c1 c2 P Q s,credited R P(c1,s) ->credited R Q(c2,s) ->credited R(Yhu3 c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop:forall c1 B P s,Yhu4 R B=Some P ->credited R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->credited R P(Loop c1,dec_clock u)) ->credited R P(Loop c1,s).
Hypothesis tail:forall dest F s,
(forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(Yhu5 R F) (Call None dest None,s).
Hypothesis rawc:forall dest F s,
(forall x y,lookup dest(code s)=Some(Seq x y) ->clock s<>0 ->credited R F(y,dec_clock s)) ->credited R(Yhu5 R F) (RawCall dest,s).
Hypothesis lower:forall r1 r2 dest F s,
(forall p,lookup dest(code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(Yhu6 R F) (JumpLower r1 r2 dest,s).
Hypothesis call:forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R Q(q,u)) ->match h,H with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R K(k,u)
|_,_=>False end ->credited R(Yhu7 R F Q H) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Theorem Yhup:forall(x:prog a*stackSem.state a c ffi_t)C,cost R T(fst x)=Some C ->credited_state R T(snd x) ->credited R C x.
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros C E K;cbn[fst snd]in*.
assert(short:forall(q:prog a) (u:stackSem.state a c ffi_t)D,clock u<=clock s -> (psize q<psize p)%nat ->cost R T q=Some D ->credited_state R T u ->credited R D(q,u)).
{ intros q u D le S. apply(IH(q,u)). destruct(N.eq_dec(clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert(early:forall(q:prog a) (u:stackSem.state a c ffi_t)D F,clock u<clock s ->cost R T q=Some D ->ple D F ->credited_state R T u ->credited R F(q,u)).
{ intros q u D F lt D' le U. apply(Yhtu R D F); [exact le|]. apply(IH(q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p;try(apply leaf; [reflexivity|exact E]).
all:cbn[cost]in E.
- match type of E with context[target T ?d]=>set(dest:=d)in*end.
destruct o as[[q[lr[l1 l2]]]|].
+apply bind_some in E as(F&EF&E). apply bind_some in E as(Q&EQ&E).
assert(after_call:forall(p:prog a)res(u:stackSem.state a c ffi_t) (q':prog a)D,cost R T q'=Some D ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R D(q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply Yhuk;[exact Ev|exact K]].
pose proof(evaluate_clock _ _ _ _ Ev)as le;cbn[set_var set_regs dec_clock set_clock clock]in le;lia. }
assert(body:forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))).
{ intros p L nz. destruct(Yhuo _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early; [cbn[set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as[[h[k1 k2]]|].
*apply bind_some in E as(H&EH&E). injection E as<-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
*injection E as<-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+destruct o0; [discriminate E|]. apply bind_some in E as(F&EF&E). injection E as<-. apply tail.
intros p L nz. destruct(Yhuo _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply seq.
+eapply short; [lia|cbn;lia|exact EP|exact K].
+intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply Yhuk;eassumption].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply cond;eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as(B&EB&E). apply(loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof(evaluate_clock _ _ _ _ Ev);cbn[dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change(credited_state R T u);eapply Yhuk;eassumption.
- apply bind_some in E as(F&EF&E). injection E as<-. apply lower.
intros p L nz. destruct(Yhul _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(F&EF&E). injection E as<-. apply rawc.
intros x y L nz. destruct(Yhun _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End Induction.
 
Theorem cost_sound {a c ffi_t} R T: (0<=R)%Z ->forall(x:prog a*stackSem.state a c ffi_t)C,cost R T(fst x)=Some C ->credited_state R T(snd x) ->credited R C x.
Proof.
intro pos. apply Yhup.
- intros p s P N E. apply(YhuS R T); [exact pos| |exact E].
destruct p;try reflexivity;try discriminate N;discriminate E.
- intros;apply YhuT;assumption.
- intros;apply YhuU;assumption.
- intros c1 B P s;apply YhuV.
- intros;apply credited_Call_none;assumption.
- intros;apply credited_RawCall;assumption.
- intros;apply credited_JumpLower;assumption.
- intros;apply Yhuj;assumption.
Qed.
End QcIX.
Module QcIY.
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
Import Qa3i Qa3j QcIM QcIN QcIX.
Import ZArith.
 
Definition entry_ok(R:N) (T:table) (start stub B:N) :bool:=match whole T start with|None=>false|Some P=>(match p_halt P with None=>true|Some h=>(h<=?Z.of_N B+Z.of_N R+1)%Z end&&match p_return P with None=>true|Some b=>match whole T stub with None=>false|Some Q=>match p_halt Q with None=>true|Some d=>(b+d<=?Z.of_N B+Z.of_N R+1)%Z end end end)%bool end.
Section Entry.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Variable(R:N) (T:table).
Hypothesis sound:forall p s C,credited_state(Z.of_N R)T s ->cost(Z.of_N R)T p=Some C ->credited(Z.of_N R)C(p,s).
End Entry.
End QcIY.
Module QcIZ.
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
Import Qa3i Qa3j QcIM QcIN QcIX QcIP QcIY.
Import ZArith FMapPositive.
 
Lemma Yhuq d i P:whole(YhuD d)i=Some P ->exists F,List.In(i,P,F) (rows d).
Proof.
unfold YhuD,YhuC;cbn[whole]. induction(rows d)as[|[[j Q]G]l IH];cbn[List.fold_right].
- rewrite PositiveMap.gempty. discriminate.
- destruct(N.eq_dec i j)as[->|ne].
+rewrite PositiveMap.gss. intros E. injection E as<-. exists G. left. reflexivity.
+rewrite PositiveMap.gso by(intros E;apply ne;apply(f_equal N.pos)in E;rewrite !N.succ_pos_spec in E;lia).
intros E. destruct(IH E)as[F M]. exists F. right. exact M.
Qed.
Section EntryAll.
Context {a:N} {c ffi_t:Type}.
Variable(R:N) (d:table_data).
Lemma sound p(s:stackSem.state a c ffi_t)C:credited_state(Z.of_N R) (YhuD d)s ->cost(Z.of_N R) (YhuD d)p=Some C ->credited(Z.of_N R)C(p,s).
Proof. intros K E. exact(cost_sound(Z.of_N R) (YhuD d) (N2Z.is_nonneg R) (p,s)C E K). Qed.
 
End EntryAll.
 
End QcIZ.
Module QcIa.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa4N.
Import Qa4q.
Import QcIP QcIZ QcIL.
Import ZArith.
Local Opaque StackNames.renamed.
 
 
End QcIa.
Module QcIb.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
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
Import Qa4P Qa4Z.
Import Qa4a Qa4b.
Import stackSem.
Import Qa4c Qa4e Qa4d ExactAllocation.
Import Qa4f Qa3y Qa4g AllocationInit Qa4h.
Import Qa4i Qa4s.
Import Qa4t QcIK QcIL QcIa.
 
Definition Yhur:=6.
 
End QcIb.
Module QhT.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qa3h Qpn QaE Qat QG Qaj QN Q0B Qa4u QmX Qv5 Qa4v.
Open Scope N_scope.
 
Definition Yhus(P:_ ->_ ->Prop) :Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->P input out.
Definition Yhut work:Prop:=Yhus(fun input out=>YajG input out work).
 
Definition Indexed(k:N) :Prop:=exists work,Yale work=k/\ Yhut work.
 
 
Lemma Yhuu input out v w:v<=w ->YajG input out v ->YajG input out w.
Proof.
intros le bound ctxt s0 k res t work D I E O W.
exact(N.le_trans _ _ _(bound ctxt s0 k res t work D I E O W)le).
Qed.
 
 
 
End QhT.
Module Qke.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 Qa3f QyN QfK Qa4v QrO QxI QFh QbW QvD QwD QhT Qek Qel.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
 
Definition Yhuv(P:state 64 HostMemory ->Prop):Prop:=Yhus(fun input out=>forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YUr res out ->P(set_clock k s0)).
 
Definition Yjx p n:Prop:=covered_starts(fun _ _ s0 k=>Yb2 QG.entry_call(set_clock k s0)p n).
Inductive phase:=
|Oversized|Main|Merkle|Attempt|Init|Header|Block|Transactions|PayloadTrie|SystemCall|Withdrawals|Requests|AccessList|AccessCheck|StateRoot.  
Definition prices:=phase ->N.
Definition Yhuw(a b:phase):bool:=match a,b with|Oversized,Oversized|Main,Main|Merkle,Merkle|Attempt,Attempt|Init,Init|Header,Header|Block,Block|Transactions,Transactions|PayloadTrie,PayloadTrie|SystemCall,SystemCall|Withdrawals,Withdrawals|Requests,Requests|AccessList,AccessList|AccessCheck,AccessCheck|StateRoot,StateRoot=>true|_,_=>false end.
Lemma Yhux a b:Yhuw a b=true ->a=b.
Proof. destruct a,b;(reflexivity||discriminate). Qed.
 
Definition Y0Z(p:prices) (f:mlstring):N:=if bool_decide(f=YanI)then p Transactions
else if bool_decide(f=strlit "build_mpt_indexed")then p PayloadTrie
else if bool_decide(f=strlit "process_unchecked_system_transaction")then p SystemCall
else if bool_decide(f=strlit "process_withdrawals")then p Withdrawals
else if bool_decide(f=strlit "process_general_purpose_requests")then p Requests
else if bool_decide(f=strlit "build_block_access_list_rlp")then p AccessList
else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then p AccessCheck
else p StateRoot.
Definition phase_ok(ph:phase) (n:N):Prop:=match ph with|Oversized=>forall input out,1073741808<YzF input ->YajG input out n|Main=>Yhuv(fun start=>forall hash verify,Yb2 QG.entry_call start(Yi guestFn_htr_new_payload_request)hash ->Yb2 QG.entry_call start(Yi guestFn_verify_stateless_new_payload)verify ->Yb2 QG.entry_call start(Yi guestFn_main) (n+hash+verify))
|Merkle=>Yhuv(fun start=>Yb2 QG.entry_call start(Yi guestFn_htr_new_payload_request)n)
|Attempt=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall init header block,Yb2 QG.entry_call start(Yi guestFn_state_init)init ->Yb2 QG.entry_call start(Yi guestFn_payload_header)header ->Yb2 QG.entry_call start(Yi guestFn_execute_block)block ->Yb2 QG.entry_call start(Yi guestFn_run_attempt) (n+init+header+block))
|Block=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall cost,YanS QG.entry_call start cost ->Yb2 QG.entry_call start Yek(4+cost YanI) ->Yb2 QG.entry_call start YiU(open_value cost(n,YanJ)))
|Init=>Yjx(Yi guestFn_state_init)n|Header=>Yjx(Yi guestFn_payload_header)n|Transactions=>Yjx Yek(4+n)
|PayloadTrie=>Yjx(Yi guestFn_build_mpt_indexed)n|SystemCall=>Yjx(Yi guestFn_process_unchecked_system_transaction)n|Withdrawals=>Yjx(Yi guestFn_process_withdrawals)n|Requests=>Yjx(Yi guestFn_process_general_purpose_requests)n|AccessList=>Yjx(Yi guestFn_build_block_access_list_rlp)n|AccessCheck=>Yjx(Yi guestFn_validate_block_access_list_gas_limit)n|StateRoot=>Yjx(Yi guestFn_compute_state_root)n
end.
Definition YJJ(p:prices):Prop:=forall ph,phase_ok ph(p ph).
Definition replaced(p:prices) (ph:phase) (n:N):prices:=fun x=>if Yhuw ph x then n else p x.
Theorem YC5 p ph n:YJJ p ->phase_ok ph n ->YJJ(replaced p ph n).
Proof. intros H Here x;unfold replaced;destruct(Yhuw ph x)eqn:E;[apply Yhux in E;subst x;exact Here|exact(H x)]. Qed.
Definition Yhuy(p:prices):N:=p Block+(2*p SystemCall+p Transactions+p Withdrawals+p Requests+p AccessList+p AccessCheck+p StateRoot+3*p PayloadTrie).
Definition Yhuz(p:prices):N:=p Attempt+p Init+p Header+Yhuy p.
Definition entry_total(p:prices) (attempt:N):N:=1+(p Main+p Merkle+(attempt+119)).
Definition Yhv0(p:prices):N:=N.max(p Oversized) (entry_total p(Yhuz p)).
Lemma Yhv1 p:open_value(Y0Z p) (p Block,YanJ)=Yhuy p.
Proof.
unfold open_value,YanJ;cbn[fst snd map fold_right].
change(Y0Z p(strlit "$transaction_loop"))with(p Transactions).
change(Y0Z p(strlit "build_mpt_indexed"))with(p PayloadTrie).
change(Y0Z p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
change(Y0Z p(strlit "process_withdrawals"))with(p Withdrawals).
change(Y0Z p(strlit "process_general_purpose_requests"))with(p Requests).
change(Y0Z p(strlit "build_block_access_list_rlp"))with(p AccessList).
change(Y0Z p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
change(Y0Z p(strlit "compute_state_root"))with(p StateRoot).
unfold Yhuy;lia.
Qed.
Local Ltac named_callee D name fn args ret Bound:=let Fn:=fresh in assert(Fn:FLOOKUP Yh(strlit name)=Some(args,(Yi fn,ret)))by(vm_compute;reflexivity);rewrite Fn in D;injection D as _<- _;exact Bound.
Lemma Yhv2(start:state 64 HostMemory)p:let root:=QG.entry_call in
Yb2 root start(Yi guestFn_build_mpt_indexed) (p PayloadTrie) ->Yb2 root start(Yi guestFn_process_unchecked_system_transaction) (p SystemCall) ->Yb2 root start(Yi guestFn_process_withdrawals) (p Withdrawals) ->Yb2 root start(Yi guestFn_process_general_purpose_requests) (p Requests) ->Yb2 root start(Yi guestFn_build_block_access_list_rlp) (p AccessList) ->Yb2 root start(Yi guestFn_validate_block_access_list_gas_limit) (p AccessCheck) ->Yb2 root start(Yi guestFn_compute_state_root) (p StateRoot) ->YanS root start(Y0Z p).
Proof.
cbv zeta;intros T S W R A C O f args q sh Member D.
unfold YanH in Member;cbn[map List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- change(Y0Z p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
named_callee D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One S.
- change(Y0Z p(strlit "process_withdrawals"))with(p Withdrawals).
named_callee D "process_withdrawals" guestFn_process_withdrawals[(strlit "pl",One)]One W.
- change(Y0Z p(strlit "process_general_purpose_requests"))with(p Requests).
named_callee D "process_general_purpose_requests" guestFn_process_general_purpose_requests(@nil(mlstring*shape))One R.
- change(Y0Z p(strlit "build_block_access_list_rlp"))with(p AccessList).
named_callee D "build_block_access_list_rlp" guestFn_build_block_access_list_rlp(@nil(mlstring*shape)) (Comb[One;One])A.
- change(Y0Z p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
named_callee D "validate_block_access_list_gas_limit" guestFn_validate_block_access_list_gas_limit[(strlit "block_gas_limit",One)]One C.
- change(Y0Z p(strlit "compute_state_root"))with(p StateRoot).
named_callee D "compute_state_root" guestFn_compute_state_root[(strlit "out",One)]One O.
- change(Y0Z p(strlit "build_mpt_indexed"))with(p PayloadTrie).
named_callee D "build_mpt_indexed" guestFn_build_mpt_indexed[(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)]One T.
Qed.
 
Lemma Yhv3(s:state 64 HostMemory)n:mapped s ->Yb2 QG.entry_call s(Yi guestFn_main)n ->QcT.YbM s QG.entry_call(1+n).
Proof.
intros M Body r t k.
refine(YVu QG.entry_call s(fun _ _=>None) (Yaj4(strlit "main")n)_ QG.entry_call(1+n)Logic.I eq_refl s r t k(reached_root _ _)M).
intros f args q sh price Decl Q;unfold Yaj4 in Q;destruct(bool_decide _)eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as<-.
named_callee Decl "main" guestFn_main(@nil(mlstring*shape))One Body.
Qed.
Theorem Yhv4 p:YJJ p ->Yhut(Yhv0 p).
Proof.
intros H input Gas out events E O.
destruct(N.ltb_spec 1073741808(YzF input))as[Big|Fits].
{ apply(Yhuu input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(Yhuu input out(entry_total p(Yhuz p)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Try:Yb2 QG.entry_call(set_clock k s0) (Yi guestFn_run_attempt) (Yhuz p)).
{ destruct(Yc9T input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(Yc9U input ctxt s0 k u D Path);congruence. }
unfold Yc9T in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YSG input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k)by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _(H Attempt));[exact(Use _(H Init))|exact(Use _(H Header))|].
rewrite<-Yhv1;apply(Use _(H Block)).
- exact(Yhv2(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests))
(Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
- exact(Use _(H Transactions)). }
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (Yaj7 _ _ _ Try))as Whole.
exact(Yhv3(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work).
Qed.
End Qke.
Module QcIc.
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
Import Qa4F.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post)
|crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1|crepLang.While e q=>comparison_cost e+2+post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>1+(fee name+post-rate) |Some(_,Some(_,h))=>3+(fee name+N.max post(seg h post)-rate)end|crepLang.Return es=>comparisons es|crepLang.Raise _|crepLang.Break _|crepLang.Continue _=>0|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q 0) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due {A} (r:option A)post:N:=match r with None=>post|_=>0 end.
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
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YAM due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YAM]in*.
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
all:try solve[destruct outcome;[cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia|repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;discriminate]].
- unfold YakP. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o; [injection E as<- <-;cbn[due]in*;lia|]. cbn[due]in left.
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
pose proof(IHp entry x st 0 C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry<=rate*(crepSem.clock s-crepSem.clock st)).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YIj];try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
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
End QcIc.
Module QcId.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QcIc.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))FrontendCrep.crep.
Definition fee_step r(f:funname->N):=let m:=alist_to_fmap(List.map(fun p=>(fst p,seg f r(snd p)0))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee38:=fees 38 4.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=andb(N.leb(seg f 38(snd p)0) (f(fst p))) (N.leb(cycles f 38(snd p))38).
Lemma checked_table:List.forallb(entry_ok fee38)prgs=true/\ fee38(strlit "main")<=38.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate38:table_rate fee38 38(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP FrontendCrep.crep name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
Theorem guest_entry_grade_bound input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YDX input mem))=(r,u) ->r<>Some crepSem.Error ->guest_entry_grade input mem k<=38*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YDX input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YIU s)=(r,YIU u))in run.
pose proof(crep_steps_bound fee38 38 _ rate38(crepLang.Call None(strlit "main") []) (YIU s)r(YIU u))as B.
assert(C:crepSem.code(YIU s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold YIU;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YDX input mem)).
rewrite Yakk;reflexivity. }
specialize(B C(N.le_0_l _)run ok).
assert(Z:seg fee38 38(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee38(strlit "main")-38)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QcId.
Module QcIe.
 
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
Import Qa4G Qa4H QG Qfi Qaj Qa4I.
Local Opaque structured simplified guestAst sourceDeclarations.
 
Definition Yhv5 input out C:=forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->evaluate(entry_call,set_clock k s0)=(res,t) ->YUr res out ->k<=C+clock t.
Theorem Yhv6 input out events cap:Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists c0 res ct,evaluate_decls(set_structs[] (sourceInitialState input))structured=Some c0/\
evaluate(entry_call,set_clock cap c0)=(res,ct) /\
YUr res out/\ events=io_events(ffi ct).
Proof.
intros price original. destruct(QG.Ya1o input out events cap original price)as(ctx&s0&r&t&C&D&E&O&obs). rewrite guest_ast_structs_empty in C;injection C as<-.
destruct(YakS input s0 _ _ _ D E ltac:(intros ->;exact O))as(c0&ct&decls&run&clk&same).
exists c0,r,ct;repeat split;try assumption;now rewrite same.
Qed.
Theorem Yhv7 input mem ls out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists ctx s r t,decs_stcnames[]FrontendGlobals.globals=Some ctx/\
evaluate_decls(set_structs ctx(Yakb input mem ls))FrontendGlobals.globals=Some s/\
evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YUr r out/\ events=io_events(ffi t).
Proof.
intros M price src. destruct(Yhv6 input out events cap price src)as(c0&r&ct&D&E&O&obs).
pose proof(Yake input mem ls cap M ltac:(rewrite src;discriminate))as walk.
assert(priced:YakU cap(sourceInitialState input) (strlit "main")structured=Some(r,events)).
{ unfold YakU;rewrite YakR,D. unfold YakT;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(Yakf _ _ _ _ _ _ priced)as(ctx&s&t&C&A&R&same).
exists ctx,s,r,t;repeat split;try assumption;symmetry;exact same.
Qed.
End QcIe.
Module QcIf.
 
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
Import Qa4G Qa4H QG Qfi Qaj.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa4I Qa4J QcIe.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Theorem Yhv8 input mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (YDX input mem))=(res,u) /\
Yakh res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price src. destruct(Yhv7 input mem FEMPTY out events cap M price src)as(ctx&st&r&final&C&D&E&O&obs).
destruct(Yakj(SUC cap) (Yakb input mem FEMPTY)
(YDX input mem)FrontendGlobals.globals(strlit "main")ctx st r final out)as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- rewrite<-globals_eq;apply pan_globalsProof.ALL_DISTINCT_compile_top,Yakd.
- reflexivity.
- rewrite Yakk,Yakg;reflexivity.
- reflexivity.
- reflexivity.
- rewrite<-globals_eq;apply pan_globalsProof.compile_top_localised.
- rewrite<-globals_eq;apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact Yakl.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End QcIf.
Module QcIg.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QcIe QcIf.
Theorem loop_run_at_clock input mem target_mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YDX input mem)) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap in
exists ck r u,ck<=guest_entry_grade input mem k/\
evaluate(loopLang.Call None(Some first_name) []None,Yakp input mem(k+ck)target_mem)=(r,u) /\
Yakq r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yhv8 input mem out events cap source_mem priced src)as(r&u&E&O&obs).
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YDX input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YIU s)=(r,YIU u))in simp.
set(t:=Yakp input mem k target_mem).
assert(R:rels(YIU s)t Yakm LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(code_rel2 Yakm(crepSem.code(YDX input mem))
(fromAList(compile_prog(ISA riscv_config)FrontendCrep.crep))).
rewrite Yakk,loops_eq;exact Yako.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yakn in run.
exists ck,(nc_res r),final;split; [exact B|]. split; [exact run|].
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End QcIg.
Module QcIh.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.
 
Import Qa3z Qa40.
Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qa1t.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.
Import Qa41 Qa42 Qa1v Qa43 QmX.
Import LabPrice Qa1m Qa1q Qa1u Qa1s Qa44.
Local Opaque YQU Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
 
Definition Yhv9 input ms(B:N) :Prop:=exists n out ms' io,n<=B/\ targetSem.evaluate(machineConfig baselineSubmission) (sourceFfi input)n ms=(Halt out,(ms',io)).
Lemma YhvA input ms B C:B<=C ->Yhv9 input ms B ->Yhv9 input ms C.
Proof. intros L(n&out&m&io&bound&run);exists n,out,m,io;split;[lia|exact run]. Qed.
Theorem YhvB B:
(forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->Yhv9 input ms B) ->Certificate baselineSubmission infinity ->Certificate(YV2 baselineSubmission(23077+B)) (finite(23077+B)).
Proof.
intros halts baseline. apply YaNp;[exact baseline|].
intros input G out events E Cov ms Rel. destruct(halts input G out events E Cov ms Rel)as(n&o&m&io&bound&run).
pose proof(targetProps.evaluate_clock_le _ _ _ _ _ _ _ _ run ltac:(discriminate)bound)as done_.
unfold Ya00;rewrite done_;discriminate.
Qed.
 
End QcIh.
Module QcIi.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Q0B Qa1v QmX Qaj Qfi Qa4P Qa4t.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QcIL QcIh.
 
Definition renamed_run input ms out fuel:Prop:=exists wr v,stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YUE wr out.
Definition covered_starts(P:_ ->_ ->_ ->Prop) :Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->P input ms out.
Definition renamed_run_budget limit:Prop:=covered_starts(fun input ms out=>exists fuel,fuel<=limit/\ renamed_run input ms out fuel).
 
Definition native_rate x y:Prop:=forall input ms out fuel,target_state_rel riscvTarget bootstrapEndpoint ms ->renamed_run input ms out fuel ->Yhv9 input ms(x*fuel+y).
Theorem certificate_at_native_rate x y limit:native_rate x y ->renamed_run_budget limit ->Certificate(YV2 baselineSubmission(23077+(x*limit+y))) (finite(23077+(x*limit+y))).
Proof.
intros rate runs. apply YhvB;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct(runs input gas out events src covered ms R)as(fuel&bound&run).
apply(YhvA input ms(x*fuel+y));[|exact(rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.
 
End QcIi.
Module QcIj.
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
Import Qa4F.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Definition premium(name:funname) :N:=if bool_decide(name=strlit "op_dispatch")then 82 else 0.
Section Segments.
Context {a:N}.
Fixpoint segment_cost(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ e q=>comparison_cost e+segment_cost q|crepLang.Seq q r=>segment_cost q+segment_cost r|crepLang.If e q r=>comparison_cost e+N.max(segment_cost q) (segment_cost r) +1|crepLang.While e q=>comparison_cost e+2|crepLang.Call k name es=>premium name+comparisons es+match k with|None=>0|Some(_,None)=>1|Some(_,Some(_,h))=>segment_cost h+3 end|_=>match crep_block_ticks p with Some x=>x|None=>0 end end.
Fixpoint loop_rate(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>loop_rate q|crepLang.Seq q r|crepLang.If _ q r=>N.max(loop_rate q) (loop_rate r)
|crepLang.While e q=>N.max(comparison_cost e+segment_cost q) (loop_rate q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>loop_rate h|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Variable rate:N.
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->segment_cost p<=rate+premium name/\ loop_rate p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u,crepSem.code s=code0 ->loop_rate p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->g p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Lemma cost_chain x y b1 b2 k m n:m<=k ->n<=m ->x<=b1+rate*(k-m) ->y<=b2+rate*(m-n) ->x+y<=b1+b2+rate*(k-n).
Proof. intros;replace(k-n)with((k-m)+(m-n))by lia;rewrite N.mul_add_distr_l;lia. Qed.
Lemma call_segment lower cap s k name es r u:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->loop_rate(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower(crepLang.Call k name es)s<=segment_cost(crepLang.Call k name es)+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[segment_cost].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ destruct k as[[vs[[eid h]|]]|];cbn[YAM];generalize(rate*(crepSem.clock s-crepSem.clock u));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb<=premium name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YAM]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u,crepSem.code s=code0 ->loop_rate p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u C R cap_ok E ok;try solve[cbn[segment_cost grade_layer crep_block_ticks];apply N.le_add_r];try solve[eapply call_segment;eassumption].
all:cbn[segment_cost grade_layer loop_rate]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
- unfold YakP. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _ C ltac:(lia)cap_ok A okay)as left.
destruct o; [injection E as<- <-;lia|].
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ cs ltac:(lia)ltac:(lia)E ok). eapply cost_chain;eassumption.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [apply N.le_0_l|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry<=rate*(crepSem.clock s-crepSem.clock st)).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YIj];try solve[injection E as<- <-;lia].
all:pose proof(small(crepLang.While e p)_ _ _ cs R ltac:(lia)E ok)as more;cbn[segment_cost]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->loop_rate p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->crep_steps p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok;eapply all;try eassumption;lia.
Qed.
End Segments.
End QcIj.
Module QcIk.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QcIj.
Definition normalized_rate(ds:list(funname* (list N*crepLang.prog 64))) :=List.fold_right(fun f acc=>let p:=crep_arith.simp_prog(snd(snd f))in
N.max(N.max(segment_cost p - premium(fst f)) (loop_rate p))acc)0 ds.
Lemma normalized_rate_sound ds:table_rate(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap ds)) (normalized_rate ds).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP ds name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L. induction ds as[|[f[xs q]]ds IH]; [contradiction|].
destruct L as[A|L];cbn[normalized_rate List.fold_right snd fst].
- injection A as -> -> ->;lia.
- specialize(IH L);fold(normalized_rate ds);lia.
Qed.
Theorem guest_loop_rate_value:normalized_rate FrontendCrep.crep=103.
Proof. vm_compute;reflexivity. Qed.
Theorem guest_entry_grade_bound input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YDX input mem))=(r,u) ->r<>Some crepSem.Error ->guest_entry_grade input mem k<=103*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YDX input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YIU s)=(r,YIU u))in run.
pose proof(normalized_rate_sound FrontendCrep.crep)as table.
rewrite guest_loop_rate_value in table.
eapply(crep_steps_bound _ _ table(crepLang.Call None(strlit "main") []) (YIU s)r(YIU u)); [|apply N.le_0_l|exact run|exact ok].
unfold YIU;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YDX input mem)).
rewrite Yakk;reflexivity.
Qed.
End QcIk.
Module QcIl.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Q0B Qa1v QmX Qaj Qfi Qa4P Qa4t.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QcIK.
Import QcIL QcIa QcIh QcIi QcIb.
 
Definition word_inputs n:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->Yhtq(compiled_word_start input ms)out events n.
 
Definition YhvC f n:=f*n+1.
 
Definition YhvD f:Prop:=forall n,word_inputs n ->renamed_run_budget(YhvC f n).
Theorem word_renamed_runs:YhvD Yhur.
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k&r&u&bound&E&outcome&trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=Yhur*n+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
YUE wr out/\ events=io_events(stackSem.ffi v)).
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
 
Definition YhvE f x y n:=23077+(x*YhvC f n+y).
Theorem YhvF f x y n:YhvD f ->native_rate x y ->word_inputs n ->Certificate(YV2 baselineSubmission(YhvE f x y n)) (finite(YhvE f x y n)).
Proof. intros front rate cost. exact(certificate_at_native_rate x y(YhvC f n)rate(front n cost)). Qed.
 
 
End QcIl.
Module QcIm.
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
Import ZArith.
Import Qa3i Qa3j QcIM.
 
Definition work(a:N) := (asm_or_cbw a+asm_with_lab a)%type.
Definition YhvG {a} (l:line a) :option(work a) :=match l with|Label _ _ _=>None|Asm x _ _=>Some(inl x) |LabAsm y _ _ _=>Some(inr y)end.
Definition YhvH {a} (cost:work a->N) (l:line a) :N:=match YhvG l with Some x=>cost x|None=>0 end.
Section Weight.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s t u:labSem.state a c ffi_t).
 
Definition YQ6 s:option(labSem.state a c ffi_t) :=if labSem.clock s=? 0 then None else
match labSem.evaluate_body(fun t=>(targetSem.TimeOut,t))s with| (targetSem.TimeOut,t)=>Some t|_=>None end.
Fixpoint weight_f(n:nat)s:N:=match n with|O=>0|Datatypes.S n=>if labSem.clock s=? 0 then 0 else
match asm_fetch s with None=>0|Some l=>YhvH cost l+match YQ6 s with Some t=>weight_f n t|None=>0 end end end.
 
Definition YIg s:=weight_f(Datatypes.S(N.to_nat(labSem.clock s)))s.
Ltac body_cases:=repeat match goal with| |- context[match ?x with _=>_ end] =>lazymatch x with context[match _ with _=>_ end] =>fail|_=>idtac end;let E:=fresh "E" in destruct x eqn:E;cbn beta iota zeta end.
 
Lemma YhvI s u:YQ6 s=Some u ->labSem.evaluate s=labSem.evaluate u.
Proof.
intro H. rewrite labSem.evaluate_def. change(labSem.evaluate_body labSem.evaluate s=labSem.evaluate u).
unfold YQ6 in H. destruct(labSem.clock s=? 0)eqn:Z0; [discriminate H|].
unfold labSem.evaluate_body in*. rewrite Z0 in*. revert H. body_cases;intro H;first[discriminate H|injection H as<-;reflexivity].
Qed.
Lemma YhvJ s u:YQ6 s=Some u ->labSem.clock s<>0/\ labSem.clock u=labSem.clock s-1.
Proof.
intro H. unfold YQ6 in H. destruct(labSem.clock s=? 0)eqn:Z0; [discriminate H|].
split; [apply N.eqb_neq;exact Z0|].
unfold labSem.evaluate_body in H. rewrite Z0 in H. revert H. body_cases;intro H;first[discriminate H|injection H as<-];try match goal with E:share_mem_op _ _ _ _=Some(FFI_return _ _,_) |- _=>apply share_mem_op_clock in E;cbn;rewrite E;reflexivity end;cbn[labSem.clock inc_pc labSem.dec_clock upd_pc upd_reg set_pc labSem.set_clock labSem.set_regs
labSem.set_code_buffer];rewrite ?asm_inst_clock;reflexivity.
Qed.
 
Lemma YhvK:forall n m s, (N.to_nat(labSem.clock s)<n)%nat -> (N.to_nat(labSem.clock s)<m)%nat ->weight_f n s=weight_f m s.
Proof.
induction n as[|n IH];intros m s A B; [lia|]. destruct m as[|m]; [lia|]. cbn[weight_f].
destruct(labSem.clock s=? 0); [reflexivity|]. destruct(asm_fetch s)as[l|]; [|reflexivity].
destruct(YQ6 s)as[t|]eqn:E; [|reflexivity].
apply YhvJ in E as[nz C]. rewrite(IH m t); [reflexivity|lia|lia].
Qed.
Lemma YhvL s:YIg s=if labSem.clock s=? 0 then 0 else match asm_fetch s with None=>0|Some l=>YhvH cost l+match YQ6 s with Some t=>YIg t|None=>0 end end.
Proof.
unfold YIg at 1. cbn[weight_f]. destruct(labSem.clock s=? 0); [reflexivity|].
destruct(asm_fetch s)as[l|]; [|reflexivity]. destruct(YQ6 s)as[t|]eqn:E; [|reflexivity].
apply YhvJ in E as[nz C]. unfold YIg. f_equal. apply YhvK;lia.
Qed.
Lemma YhvM s u l:asm_fetch s=Some l ->YQ6 s=Some u ->YIg s=YhvH cost l+YIg u.
Proof.
intros F N0. rewrite YhvL,F,N0. destruct(YhvJ _ _ N0)as[nz _].
rewrite(proj2(N.eqb_neq _ _)nz). reflexivity.
Qed.
Lemma YhvN s l:asm_fetch s=Some l ->YQ6 s=None ->YIg s<=YhvH cost l.
Proof. intros F N0. rewrite YhvL,F,N0. destruct(labSem.clock s=? 0);lia. Qed.
 
 
Definition paid t1 t2(W:N) :Prop:=exists ck,forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck+K)t1)=labSem.evaluate(labSem.set_clock(labSem.clock t2+K)t2) /\
YIg(labSem.set_clock(labSem.clock t1+ck+K)t1)<=W+YIg(labSem.set_clock(labSem.clock t2+K)t2).
 
Definition halted t1 res t2(W:N) :Prop:=exists ck,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck)t1)=(res,t2) /\
YIg(labSem.set_clock(labSem.clock t1+ck)t1)<=W.
Lemma YhvO t:paid t t 0.
Proof. exists 0;intro K;rewrite N.add_0_r;split; [reflexivity|lia]. Qed.
Lemma paid_trans t1 t2 t3 V W:paid t1 t2 V ->paid t2 t3 W ->paid t1 t3(V+W).
Proof.
intros[c1 A] [c2 B]. exists(c1+c2);intro K.
destruct(A(c2+K))as[A1 A2], (B K)as[B1 B2].
replace(labSem.clock t1+(c1+c2)+K)with(labSem.clock t1+c1+(c2+K))by lia.
replace(labSem.clock t2+(c2+K))with(labSem.clock t2+c2+K)in A1,A2 by lia.
split; [rewrite A1;exact B1|lia].
Qed.
Lemma YhvP t1 t2 V W:V<=W ->paid t1 t2 V ->paid t1 t2 W.
Proof. intros L[ck A]. exists ck;intro K;destruct(A K);split; [assumption|lia]. Qed.
Lemma YhvQ t1 t2 res t3 V W:paid t1 t2 V ->halted t2 res t3 W ->halted t1 res t3(V+W).
Proof.
intros[c1 A] (c2&B1&B2). exists(c1+c2). destruct(A c2)as[A1 A2].
rewrite N.add_assoc. split; [rewrite A1;exact B1|lia].
Qed.
 
 
Definition one_step t(x:work a)u:Prop:=
(exists l,asm_fetch t=Some l/\ YhvG l=Some x) /\
forall K,K<>0 ->YQ6(labSem.set_clock K t)=Some(labSem.set_clock(K-1)u).
Lemma YhvR t x u K:one_step t x u ->K<>0 ->labSem.evaluate(labSem.set_clock K t)=labSem.evaluate(labSem.set_clock(K-1)u) /\
YIg(labSem.set_clock K t)=cost x+YIg(labSem.set_clock(K-1)u).
Proof.
intros[(l&F&X)S]nz. specialize(S K nz). split; [exact(YhvI _ _ S)|].
rewrite(YhvM(labSem.set_clock K t)_ l F S). unfold YhvH. rewrite X. reflexivity.
Qed.
 
Lemma paid_step t x u:one_step t x u ->labSem.clock t<=labSem.clock u+1 ->paid t u(cost x).
Proof.
intros S le. exists(labSem.clock u+1-labSem.clock t). intro K.
replace(labSem.clock t+(labSem.clock u+1-labSem.clock t)+K)with(labSem.clock u+K+1)by lia.
destruct(YhvR t x u(labSem.clock u+K+1)S ltac:(lia))as[A B].
replace(labSem.clock u+K+1-1)with(labSem.clock u+K)in A,B by lia.
split; [exact A|rewrite B;reflexivity].
Qed.
Lemma YhvS t x u k:one_step t x u ->one_step t x(labSem.set_clock k u).
Proof. intro S;exact S. Qed.
 
Lemma YhvT t x u:one_step t x u ->labSem.clock u=labSem.clock t ->paid t(labSem.dec_clock u) (cost x).
Proof.
intros S E. apply paid_step; [exact(YhvS _ _ _ _ S)|].
change(labSem.clock t<=labSem.clock u-1+1). lia.
Qed.
Ltac step_tac F:=intros;split; [eexists;split; [exact F|reflexivity]|];let K:=fresh "K" in let nz:=fresh "nz" in intros K nz;unfold YQ6;change(labSem.clock(labSem.set_clock K _))with K;rewrite(proj2(N.eqb_neq _ _)nz);unfold labSem.evaluate_body;change(labSem.clock(labSem.set_clock K _))with K;rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
Lemma YhvU t i b n:asm_fetch t=Some(Asm(Asmi(asm.Inst i))b n) ->failed(asm_inst i t)=false ->one_step t(inl(Asmi(asm.Inst i))) (inc_pc(asm_inst i t)).
Proof.
intros F ok. step_tac F. cbv zeta. rewrite asm_inst_with_clock.
change(failed(labSem.set_clock K(asm_inst i t)))with(failed(asm_inst i t)). rewrite ok. reflexivity.
Qed.
Lemma YhvV t b n:asm_fetch t=Some(Asm(Asmi(asm.Inst asm.Skip))b n) ->failed t=false ->one_step t(inl(Asmi(asm.Inst asm.Skip))) (inc_pc t).
Proof. exact(YhvU t asm.Skip b n). Qed.
Lemma YhvW t r b n l1 l2 p:asm_fetch t=Some(Asm(Asmi(JumpReg r))b n) ->read_reg r t=Loc l1 l2 ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inl(Asmi(JumpReg r))) (upd_pc p t).
Proof.
intros F R L. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t). rewrite R.
change(labSem.code(labSem.set_clock K t))with(labSem.code t). rewrite L. reflexivity.
Qed.
Lemma YhvX t r1 r2 b n w1 w2 cb:asm_fetch t=Some(Asm(Cbw r1 r2)b n) ->read_reg r1 t=Word w1 ->read_reg r2 t=Word w2 ->buffer_write(labSem.code_buffer t)w1(w2w w2)=Some cb ->one_step t(inl(Cbw r1 r2)) (inc_pc(labSem.set_code_buffer cb t)).
Proof.
intros F R1 R2 B. step_tac F. change(read_reg r1(labSem.set_clock K t))with(read_reg r1 t).
change(read_reg r2(labSem.set_clock K t))with(read_reg r2 t). rewrite R1,R2.
change(labSem.code_buffer(labSem.set_clock K t))with(labSem.code_buffer t). rewrite B. reflexivity.
Qed.
Lemma YhvY t l1 l2 w b n p:asm_fetch t=Some(LabAsm(Jump(Lab l1 l2))w b n) ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inr(Jump(Lab l1 l2))) (upd_pc p t).
Proof.
intros F L. step_tac F. cbn[get_pc_value]. change(labSem.code(labSem.set_clock K t))with(labSem.code t).
rewrite L. reflexivity.
Qed.
Lemma YhvZ t cmp r ri l1 l2 w b n p:asm_fetch t=Some(LabAsm(JumpCmp cmp r ri(Lab l1 l2))w b n) ->wordSem.word_cmp cmp(read_reg r t) (reg_imm ri t)=Some true ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inr(JumpCmp cmp r ri(Lab l1 l2))) (upd_pc p t).
Proof.
intros F C L. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t).
change(reg_imm ri(labSem.set_clock K t))with(reg_imm ri t). rewrite C.
cbn[get_pc_value]. change(labSem.code(labSem.set_clock K t))with(labSem.code t). rewrite L. reflexivity.
Qed.
Lemma Yhva t cmp r ri lb w b n:asm_fetch t=Some(LabAsm(JumpCmp cmp r ri lb)w b n) ->wordSem.word_cmp cmp(read_reg r t) (reg_imm ri t)=Some false ->one_step t(inr(JumpCmp cmp r ri lb)) (inc_pc t).
Proof.
intros F C. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t).
change(reg_imm ri(labSem.set_clock K t))with(reg_imm ri t). rewrite C. reflexivity.
Qed.
Lemma Yhvb t r l1 l2 w b n p:asm_fetch t=Some(LabAsm(labLang.LocValue r(Lab l1 l2))w b n) ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inr(labLang.LocValue r(Lab l1 l2))) (inc_pc(upd_reg r(Loc l1 l2)t)).
Proof.
intros F L. step_tac F. cbn[get_pc_value lab_to_loc]. change(labSem.code(labSem.set_clock K t))with(labSem.code t).
rewrite L,lab_filterProof.bd_some_none. reflexivity.
Qed.
 
Definition Yhvc t idx(ffi':ffi_state ffi_t) (bytes:list word8) (ad:word a) (p k:N) :labSem.state a c ffi_t:=labSem.mk_state(fun r=>targetSem.get_reg_value(io_regs t 0(ExtCall idx)r) (labSem.regs t r)Word)
(fun n=>io_fp_regs t 0 n) (write_bytearray ad bytes(mem t) (mem_domain t) (labSem.be t))
(mem_domain t) (shared_mem_domain t)p(labSem.be t)ffi' (shift_seq 1(io_regs t)) (cc_regs t)
(shift_seq 1(io_fp_regs t)) (cc_fp_regs t) (labSem.code t) (labSem.compile t) (labSem.compile_oracle t)
(labSem.code_buffer t)k(failed t) (ptr_reg t) (len_reg t) (ptr2_reg t) (len2_reg t) (link_reg t).
Section External.
Variables(t:labSem.state a c ffi_t) (idx:mlstring) (w:word a) (b:list word8) (n:N) (wl wp wl2 wp2:word a)
(l1 l2:N) (bytes bytes2:list word8) (p:N).
Hypothesis F:asm_fetch t=Some(LabAsm(CallFFI idx)w b n).
Hypothesis R1:labSem.regs t(len_reg t)=Word wl.
Hypothesis R2:labSem.regs t(ptr_reg t)=Word wp.
Hypothesis R3:labSem.regs t(len2_reg t)=Word wl2.
Hypothesis R4:labSem.regs t(ptr2_reg t)=Word wp2.
Hypothesis R5:labSem.regs t(link_reg t)=Loc l1 l2.
Hypothesis B1:read_bytearray wp(w2n wl) (mem_load_byte_aux(mem t) (mem_domain t) (labSem.be t))=Some bytes.
Hypothesis B2:read_bytearray wp2(w2n wl2) (mem_load_byte_aux(mem t) (mem_domain t) (labSem.be t))=Some bytes2.
Hypothesis L:loc_to_pc l1 l2(labSem.code t)=Some p.
Lemma Yhvd ffi' new k:call_FFI(labSem.ffi t) (ExtCall idx)bytes bytes2=FFI_return ffi' new ->one_step t(inr(CallFFI idx)) (Yhvc t idx ffi' new wp2 p k).
Proof.
intro C. step_tac F.
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
Lemma Yhve o:call_FFI(labSem.ffi t) (ExtCall idx)bytes bytes2=FFI_final o ->halted t(targetSem.Halt(FFI_outcome o)) (labSem.set_clock(labSem.clock t+1)t) (cost(inr(CallFFI idx))).
Proof.
intro C. exists 1. assert(nz:labSem.clock t+1<>0)by lia.
split.
- rewrite(lev_callffi(labSem.set_clock(labSem.clock t+1)t)idx w b n nz F).
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
- apply(YhvN(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YQ6,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
End External.
Lemma Yhvf t op r ad b n f l u:asm_fetch t=Some(Asm(ShareMem op r ad)b n) ->share_mem_op op r ad t=Some(FFI_return f l,u) ->one_step t(inl(ShareMem op r ad)) (set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u)).
Proof. intros F S. step_tac F. rewrite share_mem_op_set_clock,S. reflexivity. Qed.
Lemma Yhvg t op r ad b n o u:asm_fetch t=Some(Asm(ShareMem op r ad)b n) ->share_mem_op op r ad t=Some(FFI_final o,u) ->halted t(targetSem.Halt(FFI_outcome o)) (labSem.set_clock(labSem.clock t+1)t) (cost(inl(ShareMem op r ad))).
Proof.
intros F S. pose proof(share_mem_op_final _ _ _ _ _ _ S)as ->.
exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_shm(labSem.set_clock(labSem.clock t+1)t)op r ad b n nz F),share_mem_op_set_clock,S. reflexivity.
- apply(YhvN(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YQ6,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F,share_mem_op_set_clock,S. reflexivity.
Qed.
Lemma Yhvh t w b n v:asm_fetch t=Some(LabAsm labLang.Halt w b n) ->labSem.regs t(ptr_reg t)=Word v ->halted t(halt_word_view(Word v)) (labSem.set_clock(labSem.clock t+1)t) (cost(inr labLang.Halt)).
Proof.
intros F R. exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_halt(labSem.set_clock(labSem.clock t+1)t)w b n nz F). cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R.
cbn[halt_word_view]. destruct(bool_decide _);reflexivity.
- apply(YhvN(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YQ6,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. destruct(bool_decide _);reflexivity.
Qed.
 
Lemma Yhvi t w b n l1 l2:asm_fetch t=Some(LabAsm labLang.Halt w b n) ->labSem.regs t(ptr_reg t)=Loc l1 l2 ->halted t targetSem.Error(labSem.set_clock(labSem.clock t+1)t) (cost(inr labLang.Halt)).
Proof.
intros F R. exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_halt(labSem.set_clock(labSem.clock t+1)t)w b n nz F).
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
- apply(YhvN(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YQ6,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
Qed.
End Weight.
 
Section Conclusion.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
 
Definition wpost(r:option(result a)) (s2:stackSem.state a c ffi_t)t1 t2(W:N) (lines:list(line a))
(n:N) (cs bs:list N) :Prop:=match halt_view r with|SOME res=>halted cost t1 res t2 W/\ labSem.ffi t2=ffi s2|NONE=>paid cost t1 t2 W/\
len_reg t2=len_reg t1/\
ptr_reg t2=ptr_reg t1/\
len2_reg t2=len2_reg t1/\
ptr2_reg t2=ptr2_reg t1/\
link_reg t2=link_reg t1/\
isPREFIX(labSem.code t1) (labSem.code t2) /\
match OPTION_MAP(fun w=>result_view w n cs bs)r with|NONE=>pc t2=pc t1+LENGTH(FILTER(negb ∘ is_Label)lines) /\ state_rel s2 t2|SOME(Vloc n1 n2) =>
(forall n,IS_SOME(lookup n(code s2)) ->IS_SOME(loc_to_pc n 0(labSem.code t2))) /\
forall w,loc_to_pc n1 n2(labSem.code t2) =SOME w ->w=pc t2/\ state_rel s2 t2|SOME(Vcont n1 n2) =>state_rel s2 t2/\
code_installed(pc t2) [LabAsm(Jump(Lab n1 n2)) (n2w 0) []0] (labSem.code t2)
|SOME Vtimeout=>labSem.ffi t2=ffi s2/\ labSem.clock t2=0|_=>False
end
end.
Lemma Yhvj r s2 t1 t1' t2 V W(L L':list(line a))n cs bs:paid cost t1 t1' V ->wpost r s2 t1' t2 W L' n cs bs ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->link_reg t1' =link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') ->pc t1' +LENGTH(FILTER(negb ∘ is_Label)L') =pc t1+LENGTH(FILTER(negb ∘ is_Label)L) ->wpost r s2 t1 t2(V+W)L n cs bs.
Proof.
intros Hstep Hp E1 E2 E3 E4 E5 Hpre Hpc. unfold wpost in*. destruct(halt_view r)as[res|].
- destruct Hp as[H F]. split; [exact(YhvQ _ _ _ _ _ _ _ Hstep H)|exact F].
- destruct Hp as(P&F1&F2&F3&F4&F5&Hpre' &Hm).
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))));try congruence.
+exact(paid_trans _ _ _ _ _ _ Hstep P).
+exact(isPREFIX_trans' _ _ _ Hpre Hpre').
+destruct(OPTION_MAP _ r)as[[]|];try exact Hm. destruct Hm as[Hm1 Hm2]. split; [lia|exact Hm2].
Qed.
Lemma Yhvk r s1 s2 t1 t2 t3 V W(L1 L2 L:list(line a))n cs bs:wpost NONE s1 t1 t2 V L1 n cs bs ->wpost r s2 t2 t3 W L2 n cs bs ->LENGTH(FILTER(negb ∘ is_Label)L) =LENGTH(FILTER(negb ∘ is_Label)L1) +LENGTH(FILTER(negb ∘ is_Label)L2) ->wpost r s2 t1 t3(V+W)L n cs bs.
Proof.
intros H1 H2 HL. cbn[wpost halt_view OPTION_MAP]in H1.
destruct H1 as(P&F1&F2&F3&F4&F5&Hpre&Hpc&_).
apply(Yhvj _ _ _ t2 _ _ _ _ L2);try assumption;try congruence. lia.
Qed.
Lemma Yhvl r s2 t1 t2 W(L L':list(line a))n cs bs:r<>NONE ->wpost r s2 t1 t2 W L n cs bs ->wpost r s2 t1 t2 W L' n cs bs.
Proof.
intros Hr Hp. unfold wpost in*. destruct(halt_view r); [exact Hp|].
destruct r as[r|]; [|congruence]. exact Hp.
Qed.
Lemma Yhvm s t n cs bs:state_rel s t ->wpost NONE s t t 0[]n cs bs.
Proof.
intros Hs. cbn[wpost halt_view OPTION_MAP].
refine(conj(YhvO _ _) (conj _(conj _(conj _(conj _(conj _(conj _ _)))))));try reflexivity;try apply isPREFIX_REFL.
split; [cbn;lia|exact Hs].
Qed.
 
Lemma Yhvn r s2 t1 p V W t2(L' L:list(line a))n cs bs:paid cost t1(upd_pc p t1)V ->wpost r s2(upd_pc p t1)t2 W L' n cs bs ->p+LENGTH(FILTER(negb ∘ is_Label)L') =pc t1+LENGTH(FILTER(negb ∘ is_Label)L) ->wpost r s2 t1 t2(V+W)L n cs bs.
Proof.
intros Hstep Hp Hpc. apply(Yhvj _ _ _ _ _ _ _ _ L' _ _ _ Hstep Hp);try reflexivity.
- apply isPREFIX_REFL.
- exact Hpc.
Qed.
End Conclusion.
 
Definition wcredited {a c ffi_t} (cost:work a->N) (R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) :Prop:=forall(t:bool)r s2 n l cs bs t1,evaluate x=(r,s2) ->r<>SOME Error ->r<>SOME TimeOut ->state_rel(snd x)t1 ->call_args(fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->code_installed(pc t1) (append(FST(flatten t(fst x)n l cs bs))) (labSem.code t1) ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++[0]) ->exists b W t2,charge P r=Some b/\ (Z.of_N W<=b+R*spent(snd x)s2)%Z/\
wpost cost r s2 t1 t2 W(append(FST(flatten t(fst x)n l cs bs)))n cs bs.
Lemma Yhvo {a c F} cost R P Q(x:prog a*stackSem.state a c F) :ple P Q ->wcredited cost R P x ->wcredited cost R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B C D E G I)as(b&W&t2&X&Y&Z0).
destruct(Yhtt _ _ _ _ L X)as(d&X' &le). exists d,W,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
End QcIm.
Module QcIn.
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
Import ZArith.
Import Qa3i Qa3j QcIM QcIm.
Import ZArith.
Import QcIM QcIN.
Local Open Scope N_scope.
 
Record kinds(a:N) :=mk_kinds {
k_inst:asm.inst a ->N;k_reg:N;k_cbw:N;k_share:memop ->N;k_jump:N;k_cmp:N;k_loc:N;k_ffi:N;k_halt:N }.
Arguments mk_kinds {a}. Arguments k_inst {a}. Arguments k_reg {a}. Arguments k_cbw {a}.
Arguments k_share {a}. Arguments k_jump {a}. Arguments k_cmp {a}. Arguments k_loc {a}.
Arguments k_ffi {a}. Arguments k_halt {a}.
 
Definition Ypf {a} (W:kinds a) (x:work a) :N:=match x with|inl(Asmi(asm.Inst i))=>k_inst W i|inl(Asmi(JumpReg _))=>k_reg W|inl(Asmi _)=>0|inl(Cbw _ _)=>k_cbw W|inl(ShareMem op _ _)=>k_share W op|inr(Jump _)=>k_jump W|inr(JumpCmp _ _ _ _)=>k_cmp W|inr(labLang.LocValue _ _)=>k_loc W|inr(CallFFI _)=>k_ffi W|inr labLang.Halt=>k_halt W|inr _=>0 end.
Section WeightRules.
Context {a:N} (W:kinds a) (R:Z).
Definition ofw(n:N) :=Z.of_N n.
Definition Yhvp(d:(N+N)%type) :=match d with inl _=>k_jump W|inr _=>k_reg W end.
Definition Yhvq(x y:prog a)P Q:=if(is_Skip x&&is_Skip y)%bool then pmax P Q else
pmax(pshift(ofw(k_cmp W))P) (pshift(ofw(k_cmp W))
(if(is_Skip x||is_Skip y||noret x||noret y)%bool then Q else Yhu2(ofw(k_jump W))Q)).
 
Definition Yhvr B:option price:=let ok:=match zmax(p_next B) (level(p_continue B)0)with
Some d=>(d+ofw(k_jump W)<=?R)%Z|None=>true end in
if ok then Some(mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))else None.
Definition Yhvs j F:=let E:=zshift(ofw j-R)in
mk_price None(E(p_return F)) (E(p_raise F)) (E(p_halt F)) [] [].
Definition Yhvt F:=pmax(Yhtr(ofw(k_cmp W))) (Yhvs(k_cmp W)F).
Definition Yhvu d F Q(H:option price) :=let E:=zshift(ofw(k_loc W+Yhvp d)-R)in
let ends:=mk_price None None(match H with None=>E(p_raise F) |Some _=>None end) (E(p_halt F)) [] []in
pmax ends(match H with|None=>after(E(p_return F))Q|Some K=>pmax(after(E(p_return F)) (Yhu2(ofw(k_jump W))Q)) (after(E(p_raise F))K)end).
Fixpoint wcost(T:table) (p:prog a) :option price:=match p with|Skip=>Some(Yhtr 0)
|stackLang.Inst i=>Some(Yhtr(ofw(k_inst W i)))
|stackLang.LocValue _ _ _=>Some(Yhtr(ofw(k_loc W)))
|CodeBufferWrite _ _=>Some(Yhtr(ofw(k_cbw W)))
|Tick=>Some(Yhtr(ofw(k_inst W asm.Skip)-R)%Z)
|ShMemOp op _ _=>Some(mk_price(Some(ofw(k_share W op)-R)%Z)None None(Some(ofw(k_share W op))) [] [])
|FFI _ _ _ _ _ _=>let e:=ofw(k_loc W+k_ffi W)in Some(mk_price(Some e)None None(Some e) [] [])
|stackLang.Halt _=>Some(Yhty(ofw(k_halt W)))
|Return _=>Some(Yhtw(ofw(k_reg W)))
|Raise _=>Some(Yhtx(ofw(k_reg W)))
|stackLang.Break k=>Some(Yhu0 k(ofw(k_jump W)))
|stackLang.Continue k=>Some(Yhu1 k 0)
|Seq x y=>bind(wcost T x) (fun P=>bind(wcost T y) (fun Q=>Some(pthen P Q)))
|If _ _ _ x y=>bind(wcost T x) (fun P=>bind(wcost T y) (fun Q=>Some(Yhvq x y P Q)))
|Loop x=>bind(wcost T x)Yhvr|Call None d None=>bind(target T d) (fun F=>Some(Yhvs(Yhvp d)F))
|Call None _(Some _)=>None|RawCall i=>bind(raw T i) (fun F=>Some(Yhvs(k_jump W)F))
|JumpLower _ _ i=>bind(whole T i) (fun F=>Some(Yhvt F))
|Call(Some(q,_))d h=>bind(target T d) (fun F=>bind(wcost T q) (fun Q=>match h with None=>Some(Yhvu d F Q None)
|Some(k,_)=>bind(wcost T k) (fun K=>Some(Yhvu d F Q(Some K)))end))
|_=>None end.
Definition wcovers T i(p:prog a) :=
(exists C P,wcost T p=Some C/\ whole T i=Some P/\ ple C P/\ (forall A,any T=Some A ->ple P A)) /\
(forall x y F,p=Seq x y ->raw T i=Some F ->exists C,wcost T y=Some C/\ ple C F).
Definition Yhvv {c F} T(s:stackSem.state a c F) :=
(forall i p,lookup i(code s)=Some p ->wcovers T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End WeightRules.
 
End QcIn.
Module QcIo.
Import Base.
Import words.
Import asm.
Import QcIn.
Open Scope N_scope.
 
Definition Yhvw(w:word 64) :N:=let n:=w2n w in
if(n<? 2^11) || (2^64-2^11<=? n)then 1
else if(n<? 2^31) || (2^64-2^31<=? n)then 2 else 6.
 
Definition Yhvx(i:asm.inst 64) :N:=match i with|asm.Skip=>0|asm.Const _ w=>Yhvw w|asm.Arith(asm.Shift ast.Ror _ _(asm.Imm _)) =>3|asm.Arith(asm.Shift ast.Ror _ _(asm.Reg _)) =>5|asm.Arith(asm.LongMul _ _ _ _) =>2|asm.Arith(asm.AddCarry _ _ _ _) |asm.Arith(asm.AddOverflow _ _ _ _)
|asm.Arith(asm.SubOverflow _ _ _ _) =>6|_=>1 end.
 
Definition Yhvy:kinds 64:= {|k_inst:=Yhvx;k_reg:=1;k_cbw:=1;k_share:=fun _=>2;k_jump:=2;k_cmp:=2;k_loc:=2;k_ffi:=2;k_halt:=3|}.
 
End QcIo.
Module QcIp.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Configuration.
Import LabPrice Qa1m Qa1n Qa1o Qa1p.
Import Qa1q.
Import Qa1r Qa1s QmX QcIm.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
 
Definition need(x:work 64) (w:N) :N:=match x with|inl(ShareMem _ _ _)=>1|inl(Asmi(JumpReg _))=>N.max 1 w|inr(CallFFI _) |inr labLang.Halt=>1+w|_=>w end.
Definition installs(x:work 64) :=match x with inr Install=>true|_=>false end.
 
Definition Yhvz(cost:work 64->N) (source target_code:labLang.prog 64) :=forall pc line,asm_fetch_aux pc source=Some line ->exists x,YhvG line=Some x/\ need x(Y7Q target_code pc)<=cost x/\ installs x=false.
 
Definition Yhw0(cost:work 64->N) (line:labLang.line 64) (tail:N*bool) :N*bool:=match YhvG line with|None=>(line_length line+fst tail,snd tail)
|Some x=>(0,(need x((line_length line+fst tail)/4)<=?cost x) &&negb(installs x) &&snd tail)%bool end.
Definition Yhw1(cost:work 64->N) (code:labLang.prog 64) :N*bool:=fold_right(fun section tail=>match section with Section_ _ lines=>fold_right(Yhw0 cost)tail lines end) (0,true)code.
Lemma Yhw2 {b} (line:labLang.line b) :is_Label line=match YhvG line with None=>true|Some _=>false end.
Proof. destruct line;reflexivity. Qed.
Lemma Yhw3 cost code:
(forall base,pos_val 0 base code=base+fst(Yhw1 cost code)) /\
(snd(Yhw1 cost code)=true ->forall pc line,asm_fetch_aux pc code=Some line ->exists x w,YhvG line=Some x/\ need x(w/4)<=cost x/\ installs x=false/\
forall base,pos_val(pc+1)base code=pos_val pc base code+w).
Proof.
induction code as[|[k lines]rest IH].
{ split; [intro base;change(base=base+0);lia|intros _ pc line F;discriminate F]. }
induction lines as[|line lines IHlines]; [exact IH|].
destruct IHlines as[zero step].
change(Yhw1 cost(Section_ k(line::lines)::rest))with(Yhw0 cost line(Yhw1 cost(Section_ k lines::rest))).
unfold Yhw0. pose proof(Yhw2 line)as L. destruct(YhvG line)as[x|]eqn:X.
- split.
+intro base. rewrite(proj2(proj2(pos_val_def _ _ _ _ _ _))),L. change(base=base+0);lia.
+cbn[snd]. intros ok pc line' F. apply Bool.andb_true_iff in ok as[ok more].
apply Bool.andb_true_iff in ok as[le inst]. apply N.leb_le in le. apply Bool.negb_true_iff in inst.
rewrite(proj2(proj2 asm_fetch_aux_def)),L in F. destruct(N.eqb_spec pc 0)as[->|nz].
*injection F as<-. exists x,(line_length line+fst(Yhw1 cost(Section_ k lines::rest))).
split; [exact X|]. split; [exact le|]. split; [exact inst|]. intro base.
rewrite !(proj2(proj2(pos_val_def _ _ _ _ _ _))),L.
change(0+1=? 0)with false. change(0=? 0)with true. cbn iota. change(0+1-1)with 0. rewrite zero. lia.
*destruct(step more _ _ F)as(y&w&Y&le' &inst' &move). exists y,w.
split; [exact Y|]. split; [exact le'|]. split; [exact inst'|]. intro base.
rewrite !(proj2(proj2(pos_val_def _ _ _ _ _ _))),L.
rewrite(proj2(N.eqb_neq(pc+1)0)),(proj2(N.eqb_neq pc 0))by lia.
replace(pc+1-1)with(pc-1+1)by lia. apply move.
- split.
+intro base. rewrite(proj2(proj2(pos_val_def _ _ _ _ _ _))),L,zero. cbn[fst]. lia.
+cbn[snd]. intros ok pc line' F. rewrite(proj2(proj2 asm_fetch_aux_def)),L in F.
destruct(step ok _ _ F)as(y&w&Y&le' &inst' &move). exists y,w.
split; [exact Y|]. split; [exact le'|]. split; [exact inst'|]. intro base.
rewrite !(proj2(proj2(pos_val_def _ _ _ _ _ _))),L. apply move.
Qed.
Lemma Yhw4(x y:labLang.line 64) :line_similar x y ->YhvG x=YhvG y.
Proof. destruct x,y;cbn;try contradiction; [reflexivity|intros ->;reflexivity|intros ->;reflexivity]. Qed.
Theorem Yhw5 cost source target_code:code_similar source target_code ->snd(Yhw1 cost target_code)=true ->Yhvz cost source target_code.
Proof.
intros sim ok pc line F.
pose proof(code_similar_IMP_asm_fetch_aux_line_similar pc _ _ sim)as same. rewrite F in same.
destruct same as[[bad _]|(x&y&E&Y&lines)]; [discriminate|]. injection E as<-.
destruct(proj2(Yhw3 cost target_code)ok _ _ Y)as(z&w&W&le&inst&move).
exists z. split; [rewrite(Yhw4 _ _ lines);exact W|]. split; [|exact inst].
unfold Y7Q. rewrite move. replace(pos_val pc 0 target_code+w-pos_val pc 0 target_code)with w by lia. exact le.
Qed.
Definition Yhw6 {L} (cost:work 64->N) (l:option(labLang.prog 64*L)) :bool:=match l with Some(layout,_)=>snd(Yhw1 cost layout) |None=>false end.
Lemma Yhw7 {L} cost(l:option(labLang.prog 64*L))layout labs:Yhw6 cost l=true ->l=Some(layout,labs) ->snd(Yhw1 cost layout)=true.
Proof. intros C ->. exact C. Qed.
 
Import Qa1t.
Local Opaque YaNt YaNq.
Definition Yhw8(cost:work 64->N) :bool:=Yhw6 cost YaNt.
Lemma Yhw9 cost layout labs:Yhw8 cost=true ->YaNt=Some(layout,labs) ->snd(Yhw1 cost layout)=true.
Proof. exact(Yhw7 cost YaNt layout labs). Qed.
End QcIp.
Module QcIq.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Configuration.
Import LabPrice Qa1m Qa1n Qa1o Qa1p.
Import Qa1q.
Import Qa1r Qa1s QmX QcIm.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Import QcIn QcIo QcIp Qa1t.
 
Theorem YhwA:Yhw8(Ypf Yhvy) =true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YaNt.
 
End QcIq.
Module QcIr.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import Configuration ReducedEncoderCases.
Import Qa1m.
Section SharedPrice.
Context {Ffi:Type}.
 
Theorem YhwB(ev:labSem.state 64 config Ffi->targetSem.machine_result*labSem.state 64 config Ffi)p code2 labs tail res s2(s1:labSem.state 64 config Ffi)m r ad bytes len:clock s1<>0 ->asm_fetch s1=SOME(Asm(ShareMem m r ad)bytes len) ->
(forall s',clock s' <clock s1 ->code s' =code s1 ->ev s' = (res,s2) ->YaNY tail p code2 labs s' res(ffi s2)) ->
(match share_mem_op m r ad s1 with|SOME(FFI_final outcome,s') => (Halt(FFI_outcome outcome),s')
|SOME(FFI_return _ _,s') =>ev(set_io_fp_regs(shift_seq 1(io_fp_regs s'))
(set_io_regs(shift_seq 1(io_regs s'))s'))
|NONE=> (Error,s1)end) = (res,s2) ->res<>Error ->YaNY(1+tail)p code2 labs s1 res(ffi s2).
Proof.
intros Hc Hf IH Hev Hres mc_conf t1 ms1 Et Ho R.
assert(Henc:encoder_correct mc_conf.(target))by(rewrite Et;exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set(cfg:=asmProps.config mc_conf.(target))in*.
set(ffis:=TAKE(THE(mmio_pcs_min_index mc_conf.(ffi_names)))mc_conf.(ffi_names)).
destruct(IMP_bytes_in_memory_ShareMem mc_conf s1 t1 code2 labs ffis p m r ad bytes len(conj(asm_fetch_aux_of _ _ Hf) (conj(sr_code_similar R0) (conj(sr_all_enc_ok R0) (sr_code_bytes R0)))))as(bytes' &Hfa2&He&Hbm&Hbm' &Hpv&Hok).
destruct(sr_mmio R0)as(i&Hi&_).
pose proof(sr_share_mem_domain_code_rel R0)as(D1&D2&D3&D4).
destruct(D1(pc s1)m r ad bytes' (LENGTH bytes')i(conj Hfa2 Hi))as(index&Hle&Hfind&Hinfo).
destruct(get_memop_info m)as[name nb]eqn:Hgm.
destruct Hinfo as[HEL HAL].
destruct(memop_nb m name nb Hgm)as[Hnb1 Hnb2].
pose proof(sr_tsr R0)as Htsr. pose proof Htsr as(_&Hpc1&Hmem1&Hregs1&_).
rewrite(sr_pc R0)in Hpc1.
rewrite<- Hpc1 in Hfind.
pose proof(sr_share_mem_state_rel R0)as[S1 S2].
assert(Hidx:index<LENGTH mc_conf.(ffi_names)).
{ pose proof(find_index_LESS_LENGTH _ _ _ _ Hfind)as[_ H]. rewrite(sr_ffi_length R0). lia. }
destruct(S2 index i(conj Hi(conj Hidx Hle)))as[Hnh Hnc].
pose proof(find_index_EL _ _ _ _ Hfind)as Eidx. rewrite N.sub_0_r in Eidx.
rewrite Eidx in Hnh,Hnc.
assert(Hmemp:is_true(MEM(get_pc mc_conf.(target)ms1)mc_conf.(ffi_entry_pcs))).
{ destruct(MEM _ _)eqn:E; [reflexivity|]. exfalso.
pose proof(proj1(find_index_NOT_MEM mc_conf.(ffi_entry_pcs) (get_pc mc_conf.(target)ms1)0))as X.
rewrite X in Hfind; [discriminate|rewrite E;discriminate]. }
destruct ad as[r0 off].
cbn[asm_ok inst_ok]in Hok. apply Bool.andb_true_iff in Hok as[Hok _].
apply Bool.andb_true_iff in Hok as[Hokr Hokr0].
assert(Hgr:forall q,reg_ok q cfg ->get_reg mc_conf.(target)ms1 q=asmSem.regs t1 q)by(intros q Hq;exact(reg_ok_tsr mc_conf t1 ms1 q Htsr Hq)).
assert(Hreg:forall q w0,regs s1 q=Word w0 ->asmSem.regs t1 q=w0).
{ intros q w0 E. pose proof(sr_regs R0 q)as E'. rewrite E in E'. cbn[word_loc_val]in E'.
injection E' as E'. auto. }
assert(Hbytes_ms:bytes_in_memory(get_pc mc_conf.(target)ms1)
(encode cfg(Inst(Mem m r(Addr r0 off)))) (get_byte mc_conf.(target)ms1)mc_conf.(prog_addresses)).
{ apply enc_with_nop_thm in He as[nn Hb]. rewrite Hb in Hbm. apply bytes_in_memory_APPEND in Hbm as[Hbm _].
rewrite Hpc1, (sr_prog_addresses R0).
apply(bytes_in_memory_eq_mem t1 mc_conf ms1). split; [|exact Hbm].
intros a0 Ha0. apply Hmem1,Ha0. }
 
assert(Hstep:forall K,K<>0 ->targetSem.evaluate mc_conf(ffi s1)K ms1=targetSem.evaluate_body(fun mc ffi ms=>targetSem.evaluate mc ffi(K - 1)ms)mc_conf(ffi s1)ms1)by(intros K HK;rewrite targetSem.evaluate_eqn, (proj2(N.eqb_neq _ _)HK);reflexivity).
assert(HnotinD:get_pc mc_conf.(target)ms1 NOTIN mc_conf.(prog_addresses)DIFF set mc_conf.(ffi_entry_pcs))by(intros[_ H2];apply H2,IN_set,MEM_In,Hmemp).
rewrite share_mem_op_split,Hgm in Hev.
destruct name.
-  
unfold share_mem_load,labSem.addr in Hev.
destruct(regs s1 r0)as[w0|]eqn:Er0; [|injection Hev as<- _;contradiction].
set(v:= (w0+off)%w)in*.
assert(Hv: (get_reg mc_conf.(target)ms1 r0+off)%w=v)by(unfold v;rewrite(Hgr _ Hokr0), (Hreg _ _ Er0);reflexivity).
destruct(if w2n nb=? 0 then _ else _)eqn:Econd; [|injection Hev as<- _;contradiction].
assert(Hcond: (if decide(nb=n2w 0)then w2n v MOD(dimindex 64 DIV 8) =0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite(D4:mc_conf.(shared_addresses) =shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct(decide(nb=n2w 0))as[E0|E0].
- rewrite(proj2(bool_decide_spec _)E0)in Econd.
apply Bool.andb_true_iff in Econd as[E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split;assumption.
- rewrite(bool_decide_false _ E0)in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3,Econd. }
rewrite Hnb1 in Hev.
destruct(call_FFI(ffi s1) (SharedMem MappedRead) [nb] (word_to_bytes v false))as[new_ffi new_bytes|outcome]eqn:Ecall.
+set(s1' :=set_clock(clock s1 - 1) (set_pc(pc s1+1)
(set_regs((r=+Word(word_of_bytes false(n2w 0)new_bytes)) (regs s1))
(set_ffi new_ffi s1))))in Hev.
set(s1'' :=set_io_fp_regs(shift_seq 1(io_fp_regs s1')) (set_io_regs(shift_seq 1(io_regs s1'))s1'))in Hev.
set(ms3:=mc_conf.(ffi_interfer)0(index, (new_bytes,ms1))).
set(pc' := (p+n2w(pos_val(pc s1)0 code2+LENGTH bytes'))%w)in*.
set(t1'' :=asmSem.set_regs(fun n=>if decide(n=r)then word_of_bytes false(n2w 0)new_bytes else asmSem.regs t1 n)
(asmSem.set_pc pc' t1)).
assert(Hvalid:is_valid_mapped_read(get_pc mc_conf.(target)ms1)nb(Addr r0 off)r pc'
mc_conf.(target)ms1 mc_conf.(prog_addresses))by exact(memop_read_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)pc' Hgm Hbytes_ms).
assert(Htsr3:target_state_rel mc_conf.(target)t1'' ms3).
{ assert(Htsr0:target_state_rel mc_conf.(target)
(asmSem.set_pc(EL index mc_conf.(ffi_entry_pcs))t1)ms1)by(rewrite Eidx,Hpc1, <- (sr_pc R0),set_pc_same;exact Htsr).
destruct(S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target)ms1 r0+off)%w(ffi s1)new_ffi i(conj Hi(conj Hle(conj Hidx(conj(RTC_REFL _ _) (conj HAL(conj(sr_prog_addresses R0) (conj eq_refl Htsr0))))))))as(op&Eop&X).
rewrite HEL in Eop. injection Eop as<-.
apply X. rewrite Hv. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
split; [exact Hvalid|]. exact Ecall. }
destruct(IH s1'' ltac:(unfold s1'',s1';lst_cbn;lia)eq_refl Hev(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)t1'' ms3 Et)as(k' &ms' &bound&E).
{ apply(oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'',s1';lst_cbn;repeat split].
apply(next_interference_SharedMem mc_conf ms1 index MappedRead nb r0 off r pc' (ffi s1)new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact(fun E=>Hnh(eq_sym E))|].
split; [exact(fun E=>Hnc(eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv;intros E0;destruct(decide(nb=n2w 0)); [exact(proj1 Hcond)|contradiction]|].
split; [rewrite Hv;exact(proj2 Hcond)|].
split; [intros _;split; [exact Hvalid|rewrite HEL,Hv;exact Ecall]|]. intros E0;discriminate E0. }
{
apply(state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);unfold s1'',s1',t1'';lst_cbn;ast_cbn;try reflexivity;try exact Htsr3.
- exists(SharedMem MappedRead), [nb], (word_to_bytes v false),new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- intros q. rewrite APPLY_UPDATE_THM. destruct(decide(r=q))as[<-|Hne].
+destruct(decide(r=r)); [reflexivity|congruence].
+destruct(decide(q=r)); [congruence|]. apply(sr_regs R0). }
assert(HK:1+k' <>0)by lia.
exists(1+k'),ms'. split; [lia|]. rewrite(Hstep _ HK). unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;split; [exact(proj1 Hcond)|split; [exact(proj2 Hcond)|exact Hvalid]]].
rewrite Ecall. unfold apply_oracle.
unfold s1'',s1' in E. lst_cbn. replace(1+k'-1)with k' by lia. exact E.
+injection Hev as<- <-. exists 1,ms1. split; [lia|]. rewrite(Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn].
2:{ exfalso. apply Hn. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
exact(memop_read_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)_ Hgm Hbytes_ms). }
rewrite Ecall. reflexivity.
-  
unfold share_mem_store,labSem.addr in Hev.
destruct(regs s1 r)as[wr|]eqn:Er; [|injection Hev as<- _;contradiction].
destruct(regs s1 r0)as[w0|]eqn:Er0; [|injection Hev as<- _;contradiction].
set(v:= (w0+off)%w)in*.
assert(Hv: (get_reg mc_conf.(target)ms1 r0+off)%w=v)by(unfold v;rewrite(Hgr _ Hokr0), (Hreg _ _ Er0);reflexivity).
assert(Hwr:get_reg mc_conf.(target)ms1 r=wr)by(rewrite(Hgr _ Hokr);exact(Hreg _ _ Er)).
destruct(if w2n nb=? 0 then _ else _)eqn:Econd; [|injection Hev as<- _;contradiction].
assert(Hcond: (if decide(nb=n2w 0)then w2n v MOD(dimindex 64 DIV 8) =0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite(D4:mc_conf.(shared_addresses) =shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct(decide(nb=n2w 0))as[E0|E0].
- rewrite(proj2(bool_decide_spec _)E0)in Econd.
apply Bool.andb_true_iff in Econd as[E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split;assumption.
- rewrite(bool_decide_false _ E0)in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3,Econd. }
rewrite Hnb1, (memop_store_bytes m nb wr(sr_good_dimindex R0)Hgm)in Hev.
set(wbytes:= (if decide(nb=n2w 0)then word_to_bytes wr false
else word_to_bytes_aux(w2n nb)wr false) ++word_to_bytes v false)in Hev.
assert(Hvalid:forall pc0:word 64,is_valid_mapped_write(get_pc mc_conf.(target)ms1)nb(Addr r0 off)r pc0
mc_conf.(target)ms1 mc_conf.(prog_addresses))by(intros pc0;exact(memop_write_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)pc0 Hgm Hbytes_ms)).
destruct(call_FFI(ffi s1) (SharedMem MappedWrite) [nb]wbytes)as[new_ffi new_bytes|outcome]eqn:Ecall.
+set(s1' :=inc_pc(dec_clock(set_ffi new_ffi s1)))in Hev.
set(s1'' :=set_io_fp_regs(shift_seq 1(io_fp_regs s1')) (set_io_regs(shift_seq 1(io_regs s1'))s1'))in Hev.
set(ms3:=mc_conf.(ffi_interfer)0(index, (new_bytes,ms1))).
set(pc' := (p+n2w(pos_val(pc s1)0 code2+LENGTH bytes'))%w)in*.
set(t1'' :=asmSem.set_pc pc' t1).
assert(Ecall' :call_FFI(ffi s1) (SharedMem MappedWrite) [nb]
((let w:=get_reg mc_conf.(target)ms1 r in
if decide(nb=n2w 0)then word_to_bytes w false
else word_to_bytes_aux(w2n nb)w false) ++word_to_bytes(get_reg mc_conf.(target)ms1 r0+off)%w false) =FFI_return new_ffi new_bytes)by(cbv zeta;rewrite Hwr,Hv;exact Ecall).
assert(Htsr3:target_state_rel mc_conf.(target)t1'' ms3).
{ assert(Htsr0:target_state_rel mc_conf.(target)
(asmSem.set_pc(EL index mc_conf.(ffi_entry_pcs))t1)ms1)by(rewrite Eidx,Hpc1, <- (sr_pc R0),set_pc_same;exact Htsr).
destruct(S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target)ms1 r0+off)%w(ffi s1)new_ffi i(conj Hi(conj Hle(conj Hidx(conj(RTC_REFL _ _) (conj HAL(conj(sr_prog_addresses R0) (conj eq_refl Htsr0))))))))as(op&Eop&X).
rewrite HEL in Eop. injection Eop as<-.
apply X. rewrite Hv. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
split; [exact(Hvalid pc')|]. rewrite<- Hv. exact Ecall'. }
destruct(IH s1'' ltac:(unfold s1'',s1';lst_cbn;lia)eq_refl Hev(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)t1'' ms3 Et)as(k' &ms' &bound&E).
{ apply(oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'',s1';lst_cbn;repeat split].
apply(next_interference_SharedMem mc_conf ms1 index MappedWrite nb r0 off r pc' (ffi s1)new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact(fun E=>Hnh(eq_sym E))|].
split; [exact(fun E=>Hnc(eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv;intros E0;destruct(decide(nb=n2w 0)); [exact(proj1 Hcond)|contradiction]|].
split; [rewrite Hv;exact(proj2 Hcond)|].
split; [intros E0;discriminate E0|].
intros _. split; [exact(Hvalid pc')|rewrite HEL;exact Ecall']. }
{
apply(state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);unfold s1'',s1',t1'';lst_cbn;ast_cbn;try reflexivity;try exact Htsr3.
- exists(SharedMem MappedWrite), [nb],wbytes,new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- exact(sr_regs R0). }
assert(HK:1+k' <>0)by lia.
exists(1+k'),ms'. split; [lia|]. rewrite(Hstep _ HK). unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn];
[|exfalso;apply Hn;split; [exact(proj1 Hcond)|split; [exact(proj2 Hcond)|exact(Hvalid _)]]].
rewrite Hwr. cbv zeta in Ecall'. rewrite Hwr,Hv in Ecall'. rewrite Ecall'. unfold apply_oracle.
unfold s1'',s1' in E. lst_cbn. replace(1+k'-1)with k' by lia. exact E.
+injection Hev as<- <-. exists 1,ms1. split; [lia|]. rewrite(Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn].
2:{ exfalso. apply Hn. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|exact(Hvalid _)]. }
rewrite Hwr. unfold wbytes in Ecall. rewrite Ecall. reflexivity.
Qed.
 
Theorem YhwC p code2 labs tail(s1:labSem.state 64 config Ffi)m r ad bytes len f l u res(s2:labSem.state 64 config Ffi) :clock s1<>0 ->asm_fetch s1=SOME(Asm(ShareMem m r ad)bytes len) ->share_mem_op m r ad s1=Some(FFI_return f l,u) ->res<>Error ->YaNY tail p code2 labs(set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))res(ffi s2) ->YaNY(1+tail)p code2 labs s1 res(ffi s2).
Proof.
intros nz F S ok rest.
set(v:=set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))in*.
apply(YhwB(fun s'=>if classical_dec(s'=v)then(res,s2)else(Error,s'))_ _ _ _ _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. destruct(classical_dec(s'=v))as[->|_]; [exact rest|]. injection E as E _. congruence.
- rewrite S. fold v. destruct(classical_dec(v=v))as[_|n]; [reflexivity|contradiction n;reflexivity].
- exact ok.
Qed.
Theorem YhwD p code2 labs(s1:labSem.state 64 config Ffi)m r ad bytes len o u:clock s1<>0 ->asm_fetch s1=SOME(Asm(ShareMem m r ad)bytes len) ->share_mem_op m r ad s1=Some(FFI_final o,u) ->YaNY 1 p code2 labs s1(Halt(FFI_outcome o)) (ffi u).
Proof.
intros nz F S. apply(YhwB(fun s'=>(Error,s'))_ _ _ 0 _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. discriminate E.
- rewrite S. reflexivity.
- discriminate.
Qed.
End SharedPrice.
End QcIr.
Module QcIs.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Configuration.
Import LabPrice Qa1m Qa1n Qa1o Qa1p.
Import Qa1q.
Import Qa1r Qa1s QmX QcIm QcIr QcIp.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Ltac lab_error H R:=injection H as<- _;exfalso;apply R;reflexivity.
Section Weighted.
Context {F:Type} (cost:work 64->N).
Implicit Types(s u:labSem.state 64 config F).
Lemma YhwE s x u:one_step s x u ->clock s<>0 ->labSem.evaluate s=labSem.evaluate(labSem.set_clock(clock s-1)u) /\
YIg cost s=cost x+YIg cost(labSem.set_clock(clock s-1)u).
Proof.
intros S nz. pose proof(YhvR cost _ _ _(clock s)S nz)as R.
replace(labSem.set_clock(clock s)s)with s in R by(destruct s;reflexivity). exact R.
Qed.
Lemma YhwF s line x:clock s<>0 ->asm_fetch s=Some line ->YhvG line=Some x ->cost x<=YIg cost s.
Proof.
intros nz Hf X. rewrite YhvL,Hf,(proj2(N.eqb_neq _ _)nz). unfold YhvH. rewrite X. lia.
Qed.
 
Theorem YhwG p target_code labs source(covered:Yhvz cost source target_code) :forall s res t,labSem.code s=source ->labSem.evaluate s=(res,t) ->res<>Error ->YaNY(YIg cost s)p target_code labs s res(ffi t).
Proof.
intros s1. remember(clock s1)as n eqn:E. revert s1 E.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s1 E res t code_ok Hev Hres.
assert(recur:forall x u v,one_step s1 x u ->v=labSem.set_clock(clock s1-1)u ->clock s1<>0 ->labSem.code u=labSem.code s1 ->YaNV(need x(Y7Q target_code(pc s1)))p target_code labs s1 v ->need x(Y7Q target_code(pc s1))<=cost x ->YaNY(YIg cost s1)p target_code labs s1 res(ffi t)).
{ intros x u v S ->nz C edge le. destruct(YhwE _ _ _ S nz)as[A B]. rewrite B.
eapply YaNe; [apply N.add_le_mono_r;exact le|]. eapply YaNZ; [exact edge|].
eapply(IH(clock s1-1)); [lia|reflexivity|exact(eq_trans C code_ok)|rewrite<- A;exact Hev|exact Hres]. }
pose proof Hev as whole_run. rewrite labSem.evaluate_def in Hev.
destruct(N.eqb_spec(clock s1)0)as[Hc0|Hc].
{ injection Hev as<- <-. intros mc a ms Et Ho R. exists 0,ms. split; [lia|].
rewrite targetSem.evaluate_eqn;reflexivity. }
destruct(asm_fetch s1)as[line|]eqn:Hf; [|lab_error Hev Hres].
assert(B:exists x,YhvG line=Some x/\ need x(Y7Q target_code(pc s1))<=cost x/\ installs x=false).
{ apply covered. rewrite<- code_ok. exact Hf. }
destruct B as(work_&B&le&static).
destruct line as[k1 k2 l|b bytes len|x w bytes len]; [discriminate B|injection B as<-|injection B as<-].
- destruct b as[i|r1 r2|m r ad].
+destruct i as[i|w0|cmp0 rr ri w0|w0|r|r w0];try(lab_error Hev Hres).
*cbv zeta in Hev. destruct(failed(asm_inst i s1))eqn:Efl; [lab_error Hev Hres|].
destruct(asm_inst_consts i s1)as[_[Ccode[Cclock _]]].
eapply recur; [exact(YhvU _ _ _ _ Hf Efl)| |exact Hc|exact Ccode| |exact le].
2:{ apply(YaNW _ _ _ _ _ _ _ Hc Hf ltac:(rewrite Efl;discriminate)). }
apply state_eq_intro;try reflexivity. lst_cbn. rewrite Cclock. reflexivity.
*destruct(regs s1 r)as[w1|n1 n2]eqn:Er; [lab_error Hev Hres|].
destruct(loc_to_pc n1 n2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YhvW _ _ _ _ _ _ _ Hf Er Ex)|reflexivity|exact Hc|reflexivity| |exact le].
pose proof(YaNX p target_code labs _ _ _ _ _ _ _ Hf Er Ex)as edge.
intros mc a ms Et Ho R. destruct(edge mc a ms Et Ho R)as(c1&a1&m1&small&rest).
exists c1,a1,m1. split; [cbn[need];lia|exact rest].
+destruct(regs s1 r1)as[w1|]eqn:Er1; [|lab_error Hev Hres].
destruct(regs s1 r2)as[w2|]eqn:Er2; [|lab_error Hev Hres].
destruct(wordSem.buffer_write(code_buffer s1)w1(w2w w2))as[cb|]eqn:Cb; [|lab_error Hev Hres].
eapply recur; [exact(YhvX _ _ _ _ _ _ _ _ Hf Er1 Er2 Cb)|reflexivity|exact Hc|reflexivity| |exact le].
exact(YaNd p target_code labs _ _ _ _ _ _ _ _ Hc Hf Er1 Er2 Cb).
+cbn[need]in le. destruct(share_mem_op m r ad s1)as[[[f l|o]u]|]eqn:Es; [| |lab_error Hev Hres].
*pose proof(Yhvf _ _ _ _ _ _ _ _ _ Hf Es)as S.
destruct(lab_filterProof.share_mem_op_return_frame _ _ _ _ _ _ _ Es)as(Cc&_&_&_&Ck&_).
destruct(YhwE _ _ _ S Hc)as[_ W]. rewrite W.
eapply YaNe; [apply N.add_le_mono_r;exact le|].
apply(YhwC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es Hres).
set(v:=set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))in*.
replace(labSem.set_clock(clock s1-1)v)with v
by(apply state_eq_intro;try reflexivity;exact Ck).
eapply(IH(clock v)); [change(clock v)with(clock u);lia|reflexivity|exact(eq_trans Cc code_ok)|exact Hev|exact Hres].
*injection Hev as<- <-. eapply YaNe; [|exact(YhwD _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es)].
eapply N.le_trans; [exact le|]. exact(YhwF _ _ _ Hc Hf eq_refl).
- destruct x as[[l1 l2]|cmp rr ri[l1 l2]|lab|r[l1 l2]|name| |].
+cbn[get_pc_value]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YhvY _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_Jump p target_code labs _ _ _ _ _ _ _ Hc Hf Ex).
+destruct(wordSem.word_cmp cmp(regs s1 rr) (labSem.reg_imm ri s1))as[[|]|]eqn:Ec; [| |lab_error Hev Hres].
*cbn[get_pc_value]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YhvZ _ _ _ _ _ _ _ _ _ _ Hf Ec Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_JumpCmp_true p target_code labs _ _ _ _ _ _ _ _ _ _ Hc Hf Ec Ex).
*eapply recur; [exact(Yhva _ _ _ _ _ _ _ _ Hf Ec)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_JumpCmp_false p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ec).
+intros mc a ms Et Ho R. exfalso. exact(cc_Call _ _ _ _ _ Hf _ _ _ _ _ _ R).
+cbn[get_pc_value lab_to_loc]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex.
*eapply recur; [exact(Yhvb _ _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_LocValue p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ex).
*rewrite(proj2(bool_decide_spec(NONE= @NONE N))eq_refl)in Hev. lab_error Hev Hres.
+destruct(regs s1(len_reg s1))as[wl|]eqn:El1; [|lab_error Hev Hres].
destruct(regs s1(ptr_reg s1))as[wp|]eqn:Ep1; [|lab_error Hev Hres].
destruct(regs s1(len2_reg s1))as[wl2|]eqn:El2; [|lab_error Hev Hres].
destruct(regs s1(ptr2_reg s1))as[wp2|]eqn:Ep2; [|lab_error Hev Hres].
destruct(regs s1(link_reg s1))as[wlk|n1 n2]eqn:Elk; [lab_error Hev Hres|].
destruct(read_bytearray wp(w2n wl) (mem_load_byte_aux(mem s1) (mem_domain s1) (be s1)))as[xb|]eqn:Exb; [|lab_error Hev Hres].
destruct(read_bytearray wp2(w2n wl2) (mem_load_byte_aux(mem s1) (mem_domain s1) (be s1)))as[xb2|]eqn:Exb2; [|lab_error Hev Hres].
destruct(loc_to_pc n1 n2(labSem.code s1))as[new_pc|]eqn:Enp; [|lab_error Hev Hres].
cbn[need]in le. rewrite N.add_comm in le.
destruct(call_FFI(ffi s1) (ExtCall name)xb xb2)as[io bs|outcome]eqn:Ecall.
*destruct(YhwE _ _ _(Yhvd _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp _ _(clock s1-1)Ecall)Hc)as[A W].
rewrite W. eapply YaNe; [apply N.add_le_mono_r;exact le|].
apply(YaNb _ _ _ _ res(ffi t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp).
rewrite Ecall. cbv zeta.
eapply(IH(clock s1-1)); [lia|reflexivity|exact code_ok|exact Hev|exact Hres].
*injection Hev as<- <-. eapply YaNe; [eapply N.le_trans; [|exact(YhwF _ _ _ Hc Hf eq_refl)];exact le|].
eapply YaNe; [|apply(YaNb _ _ _ 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp)];
[lia|rewrite Ecall;auto].
+discriminate static.
+destruct(regs s1(ptr_reg s1))as[v|]eqn:Ev; [|lab_error Hev Hres].
pose proof(YaNa p target_code labs s1 _ _ _ _ Hf Ev)as endprice.
destruct(bool_decide(v=n2w 0))eqn:zero;injection Hev as<- <-;
(eapply YaNe; [|exact endprice];eapply N.le_trans; [exact le|exact(YhwF _ _ _ Hc Hf eq_refl)]).
Qed.
End Weighted.
 
End QcIs.
Module QcIt.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import labLang lab_filter.
Import labSem labProps.
Import wordLang(word_loc,Word,Loc).
Import targetSem(machine_result(..)).
Open Scope N_scope.
Import lab_filterProof.
Import QcIm.
 
Section Transfer.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s t u:state a c ffi_t).
Ltac st_cbn:=cbn[regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs
cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg
ptr2_reg len2_reg link_reg
set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be
set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile
set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg
set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert shift_seq fst snd
filter_skip]in*.
Ltac split_hyp H:=match type of H with|context[match ?x with _=>_ end] =>lazymatch x with|context[match _ with _=>_ end] =>fail|filter_skip ?v=>is_var v;destruct v as[|[? ?] ?]
|context[option_map _ ?y] =>let E:=fresh "E" in destruct y eqn:E|_=>let E:=fresh "E" in destruct x eqn:E
end
end.
Ltac norm_H H:=cbn beta iota zeta in H;st_cbn;rewrite ?asm_inst_set_compile, ?asm_inst_set_compile_oracle, ?asm_inst_set_pc,
?asm_inst_set_code, ?share_mem_op_set_compile, ?share_mem_op_set_compile_oracle,
?share_mem_op_set_pc, ?share_mem_op_set_code, ?loc_to_pc_filter in H;rewrite ?option_map_SOME, ?option_map_NONE in H;rewrite ?bd_some_none, ?bd_none_none in H;cbn beta iota zeta in H;st_cbn.
Ltac rw_eqs:=repeat(match goal with|E: ?x=_|- context[?x] =>progress rewrite E
end;cbn beta iota zeta;st_cbn).
Ltac norm_goal:=cbn beta iota zeta;st_cbn;rewrite ?asm_inst_with_clock, ?asm_inst_set_pc, ?share_mem_op_set_clock, ?share_mem_op_set_pc;cbn beta iota zeta;st_cbn.
Ltac frames:=rewrite ?asm_inst_code, ?asm_inst_compile, ?asm_inst_compile_oracle, ?asm_inst_pc,
?asm_inst_clock in*;repeat match goal with|E:share_mem_op _ _ _ _=SOME(FFI_return _ _, ?s') |- _=>lazymatch goal with|_:code s' =_|- _=>fail|_=>destruct(share_mem_op_return_frame _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ?)end
end;repeat match goal with|F: ?p ?v=_|- context[?p ?v] =>is_var v;lazymatch p with|code=>idtac|compile=>idtac|compile_oracle=>idtac|pc=>idtac|clock=>idtac|failed=>idtac
end;progress rewrite F
end.
Ltac field_tac S:=first[reflexivity|assumption|lia|apply adjust_pc_all_skips;exact S|eapply loc_to_pc_adjust_pc_append;eassumption|rewrite filter_skip_append;reflexivity|apply functional_extensionality;intros;reflexivity].
Ltac al_cbn:=cbn[regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs
cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg
ptr2_reg len2_reg link_reg
set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be
set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile
set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg
set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert
align_dm align_sdm]in*.
Ltac split_goal:=match goal with| |- context[match ?x with _=>_ end] =>lazymatch x with|context[match _ with _=>_ end] =>fail|_=>let E:=fresh "E" in destruct x eqn:E
end
end.
 
Section Mapped.
Variable f:state a c ffi_t->state a c ffi_t.
Hypothesis keeps_clock:forall s,clock(f s)=clock s.
Hypothesis keeps_fetch:forall s,asm_fetch(f s)=asm_fetch s.
Hypothesis keeps_next:forall s,YQ6(f s)=option_map f(YQ6 s).
Lemma YhwH s:YIg cost(f s)=YIg cost s.
Proof.
remember(clock s)as n eqn:E. revert s E. induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s E.
rewrite(YhvL cost(f s)),(YhvL cost s),keeps_clock,keeps_fetch,keeps_next.
destruct(clock s=? 0); [reflexivity|]. destruct(asm_fetch s)as[l|]; [|reflexivity].
destruct(YQ6 s)as[t|]eqn:S; [|reflexivity]. cbn[option_map].
apply YhvJ in S as[nz C]. rewrite(IH(clock t)); [reflexivity|lia|reflexivity].
Qed.
End Mapped.
Lemma YhwI s:good_dimindex a ->YQ6(align_dm s)=option_map align_dm(YQ6 s).
Proof.
intros Hg. unfold YQ6,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
repeat(split_goal;cbn beta iota zeta;al_cbn;rewrite ?(asm_inst_align_dm _ _ Hg), ?reg_imm_align_dm, ?share_mem_op_align_dm_eq,
?mem_load_byte_aux_INTER, ?write_bytearray_INTER;al_cbn).
all:cbn[option_map];try congruence;try reflexivity.
all:try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Lemma YhwJ s:good_dimindex a ->YQ6(align_sdm s)=option_map align_sdm(YQ6 s).
Proof.
intros Hg. unfold YQ6,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
repeat(split_goal;cbn beta iota zeta;al_cbn;rewrite ?asm_inst_align_sdm, ?reg_imm_align_sdm, ?(share_mem_op_align_sdm_eq _ _ _ _ Hg);al_cbn).
all:cbn[option_map];try congruence;try reflexivity.
all:try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Theorem YhwK s:good_dimindex a ->YIg cost(align_dm(align_sdm s))=YIg cost s.
Proof.
intros Hg. rewrite(YhwH align_dm); [apply(YhwH align_sdm)|..];try(intros;reflexivity).
- intro;apply YhwJ;exact Hg.
- intro;apply YhwI;exact Hg.
Qed.
 
Lemma YhwL s K:clock s<>0 ->K<>0 ->YQ6(set_clock K s)=option_map(set_clock(K-1)) (YQ6 s).
Proof.
intros nz Knz. unfold YQ6,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
rewrite(proj2(N.eqb_neq _ _)nz), (proj2(N.eqb_neq _ _)Knz).
repeat(split_goal;cbn beta iota zeta;al_cbn;rewrite ?asm_inst_with_clock, ?reg_imm_with_clock, ?share_mem_op_set_clock in*;al_cbn).
all:cbn[option_map];try congruence;try reflexivity.
all:try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Lemma YhwM s r t k:evaluate s=(r,t) ->r<>TimeOut ->YIg cost(set_clock(clock s+k)s)=YIg cost s.
Proof.
remember(clock s)as n eqn:E. revert s E. induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s ->run ok.
destruct(N.eq_dec(clock s)0)as[z|nz].
{ rewrite evaluate_def,z in run. injection run as<- _. congruence. }
rewrite(YhvL cost(set_clock(clock s+k)s)),(YhvL cost s).
change(clock(set_clock(clock s+k)s))with(clock s+k). change(asm_fetch(set_clock(clock s+k)s))with(asm_fetch s).
rewrite(proj2(N.eqb_neq _ _)nz),(proj2(N.eqb_neq(clock s+k)0))by lia.
destruct(asm_fetch s)as[l|]; [|reflexivity]. rewrite YhwL by lia.
destruct(YQ6 s)as[u|]eqn:S; [|reflexivity]. cbn[option_map].
destruct(YhvJ _ _ S)as[_ C]. replace(clock s+k-1)with(clock u+k)by lia.
rewrite(IH(clock u)); [reflexivity|lia|reflexivity|rewrite<- (YhvI _ _ S);exact run|exact ok].
Qed.
 
Lemma YhwN:forall k s K,all_skips(pc s) (code s)k ->failed s=false ->YIg cost(set_clock K(set_pc(pc s+k)s))<=YIg cost(set_clock(K+k)s).
Proof.
intros k;induction k as[|k IH]using N.peano_ind;intros s K S ok.
{ rewrite !N.add_0_r. destruct s;apply N.le_refl. }
destruct S as[A B]. destruct(B 0 ltac:(lia))as(x&y&F0). rewrite N.add_0_r in F0.
destruct(YhvR cost s _ _(K+N.succ k) (YhvV s x y F0 ok)ltac:(lia))as[_ W]. rewrite W.
replace(K+N.succ k-1)with(K+k)by lia.
specialize(IH(inc_pc s)K). change(pc(inc_pc s))with(pc s+1)in IH. change(code(inc_pc s))with(code s)in IH.
replace(pc s+N.succ k)with(pc s+1+k)by lia.
change(set_clock K(set_pc(pc s+1+k)s))with(set_clock K(set_pc(pc s+1+k) (inc_pc s))).
eapply N.le_trans; [apply IH; [split|exact ok]|lia].
- intros x' y'. replace(pc s+1+k)with(pc s+N.succ k)by lia. apply A.
- intros i Hi. replace(pc s+1+i)with(pc s+(i+1))by lia. apply B. lia.
Qed.
Ltac next_goal Ec:=unfold YQ6,evaluate_body;st_cbn;rewrite Ec;unfold asm_fetch,get_pc_value,get_ret_Loc,reg_imm;st_cbn;repeat(norm_goal;rw_eqs;norm_goal;rewrite ?bd_some_none, ?bd_none_none;cbn beta iota zeta);reflexivity.
Lemma YhwO s1 t1 s2 kk:state_rel s1 t1 ->all_skips(pc t1) (code t1)kk ->asm_fetch_aux(pc t1+kk) (code t1)=asm_fetch_aux(adjust_pc(pc t1) (code t1)) (filter_skip(code t1)) ->YQ6 s1=Some s2 ->exists t2,YQ6(set_pc(pc t1+kk)t1)=Some t2/\ state_rel s2 t2.
Proof.
intros((s1c& -> &Hc) &Hf)S E0 H. apply not_true_is_false in Hf.
unfold YQ6,evaluate_body in H. st_cbn.
destruct(clock t1=? 0)eqn:Ec; [discriminate H|].
unfold asm_fetch,get_pc_value,get_ret_Loc,reg_imm in H. st_cbn.
rewrite<- E0 in H. clear E0.
rewrite<- (get_lab_after_adjust _ _ _ S)in H.
repeat(split_hyp H;norm_H H).
all:try discriminate H.
all:injection H as<-;eexists;split; [next_goal Ec|];split; [exists s1c;split; [apply state_eq_intro;st_cbn;frames;field_tac S|st_cbn;frames;first[exact Hc|reflexivity]]
|st_cbn;frames;congruence].
Qed.
Lemma YhwP:forall n s1 t1,clock s1=n ->state_rel s1 t1 ->exists k,YIg cost s1<=YIg cost(set_clock(clock t1+k)t1).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s1 t1 E R.
pose proof R as R0. destruct R0 as((s1c&Es&Hc) &Hf). apply not_true_is_false in Hf.
assert(same:clock s1=clock t1)by(rewrite Es;reflexivity).
destruct(asm_fetch_aux_eq(pc t1) (code t1))as(kk&E0&S).
assert(fetch:asm_fetch s1=asm_fetch(set_pc(pc t1+kk)t1))by(rewrite Es;symmetry;exact E0).
destruct(N.eq_dec(clock t1)0)as[z|nz].
{ exists 0. rewrite YhvL,same,z. apply N.le_0_l. }
rewrite YhvL,same,(proj2(N.eqb_neq _ _)nz),fetch.
destruct(asm_fetch(set_pc(pc t1+kk)t1))as[l|]eqn:F; [|exists 0;apply N.le_0_l].
destruct(YQ6 s1)as[s2|]eqn:N1.
- destruct(YhwO _ _ _ _ R S E0 N1)as(t2&N2&R2).
destruct(YhvJ _ _ N1)as[_ C1]. destruct(YhvJ _ _ N2)as[_ C2].
change(clock(set_pc(pc t1+kk)t1))with(clock t1)in C2.
destruct(IH(clock s2)ltac:(lia)s2 t2 eq_refl R2)as(k&le).
exists(k+kk). rewrite N.add_assoc. eapply N.le_trans; [|apply(YhwN kk t1(clock t1+k)S Hf)].
pose proof(YhwL(set_pc(pc t1+kk)t1) (clock t1+k)nz ltac:(lia))as N3.
rewrite N2 in N3. cbn[option_map]in N3.
rewrite(YhvM cost(set_clock(clock t1+k) (set_pc(pc t1+kk)t1))_ l F N3).
replace(clock t1+k-1)with(clock t2+k)by lia. lia.
- exists kk. eapply N.le_trans; [|apply(YhwN kk t1(clock t1)S Hf)].
rewrite(YhvL cost(set_clock(clock t1) (set_pc(pc t1+kk)t1))).
change(clock(set_clock(clock t1) (set_pc(pc t1+kk)t1)))with(clock t1).
change(asm_fetch(set_clock(clock t1) (set_pc(pc t1+kk)t1)))with(asm_fetch(set_pc(pc t1+kk)t1)).
rewrite F,(proj2(N.eqb_neq _ _)nz). lia.
Qed.
 
Theorem YhwQ filtered original fuel r u:state_rel filtered original ->evaluate(set_clock fuel original)=(r,u) ->r<>TimeOut ->YIg cost(set_clock fuel filtered)<=YIg cost(set_clock fuel original).
Proof.
intros R run ok.
assert(R' :state_rel(set_clock fuel filtered) (set_clock fuel original)).
{ destruct R as[(cc& -> &comp)fine]. split; [exists cc;split; [reflexivity|exact comp]|exact fine]. }
destruct(YhwP _ _ _ eq_refl R')as(k&le).
rewrite(YhwM _ _ _ k run ok)in le. exact le.
Qed.
End Transfer.
End QcIt.
Module QcIu.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.
 
Import Qa3z Qa40 QcIm QcIt.
Section Entry.
Context {a:N} {B C Ffi:Type}.
Theorem weighted_aligned_entry(cost:work a->N) :forall(mc_conf:machine_config a B C) (code:list(sec a))
(coracle:N ->config*list(sec a)) (c c' :config) (asm_conf:asm_config a)bytes(ms:B)cbspace(t:asm_state a)m dm sdm i(ffi:ffi_state Ffi),mc_conf_ok mc_conf/\
(no_share_mem_inst code ->compiler_oracle_ok coracle c'.(labels) (LENGTH bytes)asm_conf mc_conf.(ffi_names)) /\
good_code(asmProps.config mc_conf.(target)) (@LN(spt N))code/\
asm_conf=asmProps.config mc_conf.(target) /\
c.(labels) =LN/\ c.(pos) =0/\
lab_to_target.compile asm_conf c code=SOME(bytes,c') /\
c'.(lab_to_target.ffi_names) =SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm/\
MAP(fun rec=>w2n(get_pc mc_conf.(target)ms) +entry_pc rec)c'.(shmem_extra) =DROP i(MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =ZIP(GENLIST(fun index=>index+i) (LENGTH c'.(shmem_extra)),MAP(fun rec=> (nbytes rec, (Addr(addr_reg rec) (n2w(addr_off rec)),
(reg rec, (n2w(exit_pc rec) +get_pc mc_conf.(target)ms)%w))))c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) =SOME i/\
cbspace+LENGTH bytes+ffi_offset* (i+3) <dimword a/\
(forall ffis,c.(lab_to_target.ffi_names) =SOME ffis ->EVERY(fun x=> ⌜exists s,x=ExtCall s⌝)ffis) ->forall ticks out u,let original:=make_init mc_conf ffi t m dm sdm ms code(lab_to_target.compile asm_conf)
(get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace coracle in
labSem.evaluate(labSem.set_clock ticks(align_dm(align_sdm original)))=(Halt out,u) ->exists layout labs,remove_labels(init_clock c)asm_conf 0 LN(TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered:=make_init mc_conf ffi t m dm sdm ms(filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle)in
state_rel(mc_conf,(layout,(labs,get_pc mc_conf.(target)ms)))filtered t ms/\ oracle_tie mc_conf ms filtered/\
exists v,labSem.evaluate(labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u/\
YIg cost(labSem.set_clock ticks filtered)<=YIg cost(labSem.set_clock ticks(align_dm(align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre ticks out u orig run.
destruct(Yaju mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)as(layout&labs&check&machine&tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof(proj1(proj1 pre))as dim. pose proof run as whole.
change(labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u))in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct(labSem.evaluate(labSem.set_clock ticks orig))as[r v]eqn:E.
injection run as -> <-.
change(labSem.ffi(align_dm(align_sdm v)))with(labSem.ffi v).
match goal with|- exists w,labSem.evaluate(labSem.set_clock ticks ?f)=_/\ _=>assert(Rel:lab_filterProof.state_rel f orig)end.
{ split;[exists(compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro;try reflexivity. cbn[orig make_init labSem.pc]. rewrite lab_filterProof.adjust_pc_0;reflexivity. }
destruct(Yajw _ _ _ _ _ Rel E)as(w&halt&trace). exists w. split;[exact halt|]. split;[exact trace|].
change(labSem.set_clock ticks(align_dm(align_sdm orig)))with(align_dm(align_sdm(labSem.set_clock ticks orig))).
rewrite(YhwK cost(labSem.set_clock ticks orig)dim).
exact(YhwQ cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.
End Entry.
End QcIu.
Module QcIv.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.
 
Import Qa3z Qa40.
Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qa1t.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.
Import Qa41 Qa42 Qa1v Qa43 QmX.
Import LabPrice Qa1m Qa1q Qa1u Qa1s Qa44.
Local Opaque YQU Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QcIh QcIm QcIp QcIs QcIu.
 
Theorem weighted_run_halts cost input ms ticks out u:Yhw8 cost=true ->target_state_rel riscvTarget bootstrapEndpoint ms ->labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->Yhv9 input ms(YIg cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast&mem&ptr&dm&sdm&Hp&Hgis&Hshared&A2&A4&Ab&le&room&disj&B0&B1&B2&B3&B4&bits&names&meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok&mmio&size).
destruct Yak2 as(_&F&Sh).
assert(pos:lab_to_target.pos YQU=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaNr(filter_skip Sections.sections)nativeCode YQU Yak3)as P.
change(lab_to_target.pos YaNr)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YQU,[])) (labels YQU) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YQU,[]))YaNr YQU ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];split;[intros;exact oracle|];split;[exact Yak0|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact Yak3|];split;[exact F|];split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];split;[rewrite Sh;exact mmio|];split;[right;exact Yak1|];split;[exact baseline_mmio_min_index|];split;[exact size|];intros ffis Eq;discriminate Eq)ticks out u run)as(layout&labs&check&machine&tie&v&halt&trace&light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _=>set(st:=s)in*;set(p:=pc)in*;set(aa:=a)in*end.
pose proof(Yhw5 cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine))
(Yhw9 cost layout labs checked check))as covered.
destruct(YhwG cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt
ltac:(discriminate)mc aa ms eq_refl(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps&ms' &B&done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End QcIv.
Module QcIw.
Import ZArith NArith List Bool Lia.
Import Base.
Import words.
Import alist sptree.
Import stackLang.
Import QcIM QcIN QcIP QcIn.
Import ListNotations.
Open Scope Z_scope.
 
Definition YhwR {a} (W:kinds a)R T(F:option price) (p:prog a) :=match F,p with|Some F,Seq _ y=>below(wcost W R T y) (Some F) |_,_=>true end.
Definition YhwS {a} (W:kinds a)R T(f:N*prog a) :bool:=let '(i,p) :=f in(below(wcost W R T p) (whole T i) &&YhuE(whole T i) (any T) &&YhwR W R T(raw T i)p)%bool.
Definition YhwT {a} (W:kinds a)R(d:table_data) (ds:list(N*prog a)) :bool:=let T:=YhuD d in List.forallb(YhwS W R T)ds.
Lemma YhwU {a} (W:kinds a)R T i p:YhwS W R T(i,p)=true ->wcovers W R T i p.
Proof.
cbn[YhwS];rewrite !andb_true_iff;intros((A&B) &C).
apply YhuG in A as(D&P&ED&EP&le). split.
- exists D,P;repeat(split; [assumption|]). intros G EG.
rewrite EP,EG in B;exact(YhuB _ _ B).
- intros x y F ->EF;rewrite EF in C;cbn[YhwR]in C.
apply YhuG in C as(K&F' &EK& [= <-] &le');exists K;auto.
Qed.
Theorem YhwV {a} (W:kinds a)R d ds:YhwT W R d ds=true ->forall i p,lookup i(fromAList ds)=Some p ->wcovers W R(YhuD d)i p.
Proof.
intros H i p E;rewrite sptree.lookup_fromAList in E;apply ALOOKUP_In in E.
apply YhwU. exact(proj1(List.forallb_forall _ _)H _ E).
Qed.
 
 
 
Section Tests.
Let W:kinds 64:=mk_kinds(fun i=>match i with asm.Skip=>3|_=>10 end)%N 5 7(fun _=>11%N)2 4 6 20 9.
Let f0:prog 64:=Seq(stackLang.LocValue 1 2 3) (Return 0).
Let f1:prog 64:=Seq Tick(Call(Some(Skip,(0,(1,1)))) (inl 0)None)%N.
Let f2:prog 64:=Seq f1(RawCall 0)%N.
Let f3:prog 64:=Call None(inr 5)%N None.
Let f4:prog 64:=Seq(stackLang.Inst(asm.Const 1(n2w 0)))
(Seq(Loop(If asm.Equal 1(asm.Reg 2) (stackLang.Break 0)Tick)) (Return 0)).
Let ds:= [(0,f0);(1,Seq f1(Return 0));(2,f2);(3,f3);(4,f4)]%N.
Let ret z:=body(Some z)None None.
Let tab z0 r0 z1 z2 z3 z4 A:=mk_data[(0%N,ret z0,r0);(1%N,ret z1,None);(2%N,ret z2,None);
(3%N,ret z3,None);(4%N,ret z4,None)]A.
Let ok z0 r0 z1 z2 z3 z4 A:=YhwT W 20(tab z0 r0 z1 z2 z3 z4 A)ds.
 
 
Example rounds:let T:=YhuD(mk_data[]None)in let p:prog 64:=Loop(stackLang.Continue 0)in
wcost W 1 T p=None/\ wcost W 2 T p=Some nothing.
Proof. vm_compute;split;reflexivity. Qed.
End Tests.
End QcIw.
Module QcIx.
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
Import ZArith.
Import Qa3i Qa3j QcIM QcIm.
Section WeightedLeaves.
Context {a:N} {c ffi_t:Type} (cost:work a->N) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Lemma weigh_Skip s:wcredited cost R(Yhtr 0) (Skip,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as<- <-.
exists 0%Z,0,t1. split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|]. cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL; [apply YhvO|].
split; [|exact Hs]. cbn[flatten FST fst]. rewrite append_List. cbn. lia.
Qed.
Lemma weigh_Halt v s:wcredited cost R(mk_price None None None(Some(Z.of_N(cost(inr labLang.Halt)))) [] []) (stackLang.Halt v,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var v s)as[w|]eqn:Ev;injection He as<- <-; [|congruence].
fl_norm Hci. ci_split. cbn[call_args]in Hca. apply bool_decide_spec in Hca. subst v.
unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Reg.
exists(Z.of_N(cost(inr labLang.Halt))),(cost(inr labLang.Halt)).
destruct w as[w|n1 n2].
- eexists. split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|]. cbn[wpost halt_view]. split.
+eapply Yhvh; [eassumption|exact Reg].
+sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
-  
exists(labSem.set_clock(labSem.clock t1+1)t1). split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|].
cbn[wpost halt_view]. split; [|sr_destruct Hs;lab_cbn;stk_fields;exact Hffi].
match goal with F:asm_fetch_aux _ _=Some(LabAsm labLang.Halt _ _ _) |- _=>rename F into Hf end.
exact(Yhvi cost t1 _ _ _ _ _ Hf Reg).
Qed.
Lemma weigh_Inst i s:wcredited cost R(Yhtr(Z.of_N(cost(inl(Asmi(asm.Inst i)))))) (stackLang.Inst i,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(inst i s)as[s'|]eqn:Ei;injection He as<- <-; [|congruence].
fl_norm Hci. ci_split. pose proof(inst_correct i s s' t1(conj Ei Hs))as Hs'.
pose proof(sr_failed _ _ Hs')as Hf.
pose proof(asm_inst_consts i t1)as(Ip&Icd&Ick&Iffi&_&_&_&_&Iptr&Ilen&Iptr2&Ilen2&Ilink).
assert(same:clock s'=clock s).
{ pose proof(sr_clock _ _ Hs)as A. pose proof(sr_clock _ _ Hs')as B. congruence. }
eexists _,(cost(inl(Asmi(asm.Inst i)))),(inc_pc(asm_inst i t1)). split; [reflexivity|]. split; [cbn[snd];unfold spent;rewrite same,Z.sub_diag,Z.mul_0_r;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split.
- apply paid_step; [eapply YhvU; [eassumption|exact Hf]|cbn;rewrite Ick;lia].
- exact Ilen.
- exact Iptr.
- exact Ilen2.
- exact Iptr2.
- exact Ilink.
- cbn[inc_pc set_pc labSem.code]. rewrite Icd. apply isPREFIX_REFL.
- split.
+cbn[inc_pc set_pc pc]. rewrite Ip. cbn. lia.
+sr_destruct Hs'. sr_split;try assumption.
Qed.
Lemma weigh_Tick s:wcredited cost R(Yhtr(Z.of_N(cost(inl(Asmi(asm.Inst asm.Skip))))-R)) (Tick,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc. pose proof(sr_failed _ _ Hs)as Hf.
destruct(clock s=? 0)eqn:Ec;injection He as<- <-; [congruence|].
apply N.eqb_neq in Ec.
eexists _,(cost(inl(Asmi(asm.Inst asm.Skip)))),(inc_pc(labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent;cbn[snd dec_clock set_clock clock];replace(Z.of_N(clock s)-Z.of_N(clock s-1))%Z with 1%Z by lia;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- exact(YhvT cost t1 _(inc_pc t1) (YhvV t1 _ _ ltac:(eassumption)Hf)eq_refl).
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),state_rel_dec_clock,Hs.
Qed.
End WeightedLeaves.
End QcIx.
Module QcIy.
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
Import Qa3i Qa3j QcIM QcIN QcIQ QcIm QcIx QcIn QcIR.
Import ZArith.
Open Scope N_scope.
Section WeightedBlocks.
Context {a:N} {c ffi_t:Type} (cost:work a->N) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac weigh_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
 
Lemma YhwW(s:stackSem.state a c ffi_t) (t1:labSem.state a c ffi_t)r lines n0 cs bs L1 L2 x:state_rel s t1 ->OPTION_MAP(fun w=>result_view w n0 cs bs)r=SOME(Vloc L1 L2) ->halt_view r=NONE ->
(forall p,loc_to_pc L1 L2(labSem.code t1)=Some p ->one_step t1 x(upd_pc p t1)) ->exists t2,wpost cost r s t1 t2(cost x)lines n0 cs bs.
Proof.
intros Hs Hv Hh Hstep. unfold wpost. rewrite Hh,Hv.
destruct(loc_to_pc L1 L2(labSem.code t1))as[p|]eqn:El.
- exists(upd_pc p t1). post_split;try reflexivity;try apply isPREFIX_REFL.
+exact(paid_step cost _ _ _(Hstep p eq_refl) (N.le_add_r(labSem.clock t1)1)).
+split; [intros n1 Hn1;exact(sr_code_loc _ _ _ Hs Hn1)|].
intros w Hw. cbn[upd_pc set_pc labSem.code pc]in Hw|- *. rewrite El in Hw. injection Hw as<-.
split; [reflexivity|apply state_rel_with_pc,Hs].
- exists t1. post_split;try reflexivity;try apply isPREFIX_REFL.
+exact(YhvP cost _ _ _ _(N.le_0_l _) (YhvO cost t1)).
+split; [intros n1 Hn1;exact(sr_code_loc _ _ _ Hs Hn1)|]. intros w Hw. rewrite El in Hw. discriminate.
Qed.
Ltac same_clock:=unfold spent;cbn[snd clock set_var set_regs set_code_buffer set_ffi set_memory];rewrite ?Z.sub_diag, ?Z.mul_0_r;lia.
Lemma weigh_Return n0 s:wcredited cost R(Yhtw(Z.of_N(cost(inl(Asmi(JumpReg n0)))))) (Return n0,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var n0 s)as[[w|l1 l2]|]eqn:Ev;injection He as<- <-;try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Er.
destruct(YhwW s t1(Some(Result(Loc l1 l2))) (append(FST(flatten t(Return n0)n l cs bs)))n cs bs l1 l2 _ Hs eq_refl eq_refl(fun p=>YhvW t1 n0 _ _ l1 l2 p ltac:(eassumption)Er))as[t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Raise n0 s:wcredited cost R(Yhtx(Z.of_N(cost(inl(Asmi(JumpReg n0)))))) (Raise n0,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var n0 s)as[[w|l1 l2]|]eqn:Ev;injection He as<- <-;try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Er.
destruct(YhwW s t1(Some(Exception(Loc l1 l2))) (append(FST(flatten t(Raise n0)n l cs bs)))n cs bs l1 l2 _ Hs eq_refl eq_refl(fun p=>YhvW t1 n0 _ _ l1 l2 p ltac:(eassumption)Er))as[t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
 
Lemma weigh_Break j k s: (forall lb,cost(inr(Jump lb))=j) ->wcredited cost R(Yhu0 k(Z.of_N j)) (stackLang.Break k,s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as<- <-.
fl_norm Hci. ci_split.
destruct(YhwW s t1(Some(stackSem.Break k)) (append(FST(flatten t(stackLang.Break k)n l cs bs)))n cs bs n(find_lab k bs)_ Hs eq_refl eq_refl(fun p=>YhvY t1 n(find_lab k bs)_ _ _ p ltac:(eassumption)))as[t2 Hp].
rewrite all in Hp. exists(Z.of_N j),j,t2. split; [apply YhuI|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Continue k s:wcredited cost R(Yhu1 k 0) (stackLang.Continue k,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as<- <-.
fl_norm Hci. exists 0%Z,0,t1. split; [apply YhuI|]. split; [same_clock|].
cbn[wpost halt_view OPTION_MAP result_view]. post_split;try reflexivity;try apply isPREFIX_REFL; [apply YhvO|].
split; [exact Hs|exact Hci].
Qed.
Lemma weigh_LocValue v r0 l1 l2 s: (forall r lb,cost(inr(labLang.LocValue r lb))=v) ->wcredited cost R(Yhtr(Z.of_N v)) (stackLang.LocValue r0 l1 l2,s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(classical_dec _)as[Hlc|];injection He as<- <-; [|congruence].
fl_norm Hci. ci_split. destruct(loc_check_IMP_loc_to_pc s t1 l1 l2(conj Hlc Hs))as[q Hv].
exists(Z.of_N v),v,(inc_pc(upd_reg r0(Loc l1 l2)t1)). split; [reflexivity|]. split; [same_clock|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- rewrite<- (all r0(Lab l1 l2)). apply paid_step; [eapply Yhvb;eassumption|cbn;lia].
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),set_var_upd_reg,Hs.
Qed.
Lemma weigh_CodeBufferWrite r1 r2 s:wcredited cost R(Yhtr(Z.of_N(cost(inl(Cbw r1 r2))))) (CodeBufferWrite r1 r2,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
destruct(FLOOKUP(regs s)r1)as[[w1|]|]eqn:E1;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s)r2)as[[w2|]|]eqn:E2;try(injection He as<- <-;congruence).
destruct(buffer_write(code_buffer s)w1(w2w w2))as[cb|]eqn:Eb;injection He as<- <-; [|congruence].
fl_norm Hci. ci_split.
pose proof(sr_regs _ _ _ _ Hs E1)as R1. pose proof(sr_regs _ _ _ _ Hs E2)as R2.
assert(Eb' :buffer_write(labSem.code_buffer t1)w1(w2w w2)=Some cb).
{ replace(labSem.code_buffer t1)with(code_buffer s)by(sr_destruct Hs;exact Hcb). exact Eb. }
eexists _,_,(inc_pc(labSem.set_code_buffer cb t1)). split; [reflexivity|]. split;cycle 1.
- cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+apply paid_step; [exact(YhvX t1 r1 r2 _ _ w1 w2 cb ltac:(eassumption)R1 R2 Eb')|cbn;lia].
+split; [cbn;lia|]. sr_destruct Hs. sr_split;try assumption;reflexivity.
- same_clock.
Qed.
 
Lemma weigh_ShMemOp op h r0 ad0 s: (0<=R)%Z -> (forall r ad,cost(inl(ShareMem op r ad))=h) ->wcredited cost R(mk_price(Some(Z.of_N h-R)%Z)None None(Some(Z.of_N h)) [] []) (ShMemOp op r0 ad0,s).
Proof.
intros pos all. weigh_intro.
pose proof(evaluate_clock _ _ _ _ He)as less. destruct ad0 as[ad w]. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite word_exp_addr in He.
destruct(FLOOKUP(regs s)ad)as[[v|]|]eqn:Ead;try(injection He as<- <-;congruence).
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s=? 0)eqn:Ec0; [injection He as<- <-;congruence|].
apply N.eqb_neq in Ec0. pose proof(shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr)as Hok.
unfold shm_ok in Hok. destruct r as[x|].
- destruct x;try contradiction. destruct Hok as[Hsh Hf].
eexists(Z.of_N h),h,_. split; [reflexivity|]. split; [unfold spent;cbn[snd];nia|]. cbn[wpost halt_view]. split.
+rewrite<- (all r0(Addr ad w)). eapply Yhvg; [eassumption|exact Hsh].
+rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as(f&l' &t' &Hsh&Hsr&Hpc&Hcd&Hck&R1&R2&R3&R4&R5).
assert(Hc2:labSem.clock t'=clock s2)by exact(sr_clock _ _ Hsr).
exists(Z.of_N h-R)%Z,h,(set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')).
split; [reflexivity|]. split; [unfold spent;cbn[snd];replace(Z.of_N(clock s)-Z.of_N(clock s2))%Z with 1%Z by lia;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try assumption.
+rewrite<- (all r0(Addr ad w)). apply paid_step; [eapply Yhvf; [eassumption|exact Hsh]|].
change(labSem.clock t1<=labSem.clock t'+1). lia.
+cbn. rewrite Hcd. apply isPREFIX_REFL.
+split; [|exact Hsr]. cbn[pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.
 
Lemma weigh_FFI lv idx ptr len ptr2 len2 ret s: (forall r lb,cost(inr(labLang.LocValue r lb))=lv) ->let e:=Z.of_N(lv+cost(inr(CallFFI idx)))in
wcredited cost R(mk_price(Some e)None None(Some e) [] []) (FFI idx ptr len ptr2 len2 ret,s).
Proof.
intros all e. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
cbn[call_args]in Hca. repeat(apply Bool.andb_true_iff in Hca as[Hca ?]).
repeat match goal with H:bool_decide(_=_) =true|- _=>apply bool_decide_spec in H;subst end.
pose proof Hs as Hs'. sr_destruct Hs'.
destruct(FLOOKUP(regs s) (len_reg t1))as[[w|]|]eqn:E1;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s) (ptr_reg t1))as[[w2|]|]eqn:E2;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s) (len2_reg t1))as[[w3|]|]eqn:E3;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s) (ptr2_reg t1))as[[w4|]|]eqn:E4;try(injection He as<- <-;congruence).
destruct(read_bytearray w2(w2n w) (mem_load_byte_aux(memory s) (mdomain s) (be s)))as[bytes|]eqn:B1;
[|injection He as<- <-;congruence].
destruct(read_bytearray w4(w2n w3) (mem_load_byte_aux(memory s) (mdomain s) (be s)))as[bytes2|]eqn:B2;
[|injection He as<- <-;congruence].
fl_norm Hci. ci_split.
match goal with Hl:loc_to_pc n l(labSem.code t1) =SOME ?P|- _=>rename Hl into Hll end.
set(ta:=inc_pc(upd_reg(link_reg t1) (Loc n l)t1)).
assert(Rta:forall k,k<>link_reg t1 ->labSem.regs ta k=labSem.regs t1 k).
{ intros k Hk. subst ta. cbn[inc_pc set_pc upd_reg labSem.set_regs labSem.regs].
rewrite APPLY_UPDATE_THM. destruct(decide(link_reg t1=k)); [congruence|reflexivity]. }
assert(Hlink:labSem.regs ta(link_reg t1) =Loc n l).
{ subst ta. cbn[inc_pc set_pc upd_reg labSem.set_regs labSem.regs]. rewrite APPLY_UPDATE_THM.
destruct(decide(link_reg t1=link_reg t1)); [reflexivity|congruence]. }
assert(first:paid cost t1 ta lv).
{ rewrite<- (all(link_reg t1) (Lab n l)). apply paid_step; [eapply Yhvb;eassumption|cbn;lia]. }
assert(Q1:labSem.regs ta(len_reg ta)=Word w)by(change(len_reg ta)with(len_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E1)).
assert(Q2:labSem.regs ta(ptr_reg ta)=Word w2)by(change(ptr_reg ta)with(ptr_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E2)).
assert(Q3:labSem.regs ta(len2_reg ta)=Word w3)by(change(len2_reg ta)with(len2_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E3)).
assert(Q4:labSem.regs ta(ptr2_reg ta)=Word w4)by(change(ptr2_reg ta)with(ptr2_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E4)).
assert(M1:read_bytearray w2(w2n w) (mem_load_byte_aux(mem ta) (mem_domain ta) (labSem.be ta))=Some bytes).
{ change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1). change(labSem.be ta)with(labSem.be t1).
rewrite Hmem,Hmd,Hbe. exact B1. }
assert(M2:read_bytearray w4(w2n w3) (mem_load_byte_aux(mem ta) (mem_domain ta) (labSem.be ta))=Some bytes2).
{ change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1). change(labSem.be ta)with(labSem.be t1).
rewrite Hmem,Hmd,Hbe. exact B2. }
assert(ev:labSem.ffi ta=ffi s)by exact Hffi.
assert(Fc:asm_fetch ta=Some(LabAsm(CallFFI idx) (n2w 0) []0))by(subst ta;cbn;eassumption).
destruct(call_FFI(ffi s) (ExtCall idx)bytes bytes2)as[new_ffi new_bytes|outcome]eqn:Ecf;injection He as<- <-;rewrite<- ev in Ecf.
- set(t2:=labSem.mk_state(fun a0=>targetSem.get_reg_value(io_regs t1 0(ExtCall idx)a0) (labSem.regs ta a0)Word)
(fun n=>io_fp_regs t1 0 n)
(write_bytearray w4 new_bytes(memory s) (mdomain s) (be s))
(mdomain s) (shared_mem_domain t1) (pc t1+1+1) (be s)new_ffi(shift_seq 1(io_regs t1)) (cc_regs t1) (shift_seq 1(io_fp_regs t1)) (cc_fp_regs t1)
(labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
(labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
(link_reg t1)).
assert(same:Yhvc ta idx new_ffi new_bytes w4(pc t1+1+1) (labSem.clock t1)=t2).
{ unfold Yhvc. change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1).
change(labSem.be ta)with(labSem.be t1). rewrite Hmem,Hmd,Hbe. reflexivity. }
exists e,(lv+cost(inr(CallFFI idx))),t2. split; [reflexivity|]. split; [subst e;same_clock|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+apply(paid_trans cost _ _ _ _ _ first). rewrite<- same.
apply paid_step; [|change(labSem.clock t1<=labSem.clock t1+1);lia].
exact(Yhvd ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll new_ffi new_bytes _ Ecf).
+split; [cbn;lia|].
subst t2. unfold state_rel. lab_cbn. stk_fields.
refine(conj _(conj _(conj eq_refl(conj eq_refl(conj Hsmd(conj eq_refl(conj eq_refl(conj Hclk(conj Hcode(conj Hdom(conj Hsok(conj Hfail(conj Hl1(conj Hl2(conj Hl3(conj Hl4(conj Hlsr(conj _(conj Hcc(conj Hal(conj Hsal(conj Hcb(conj Hcomp(conj Hco(conj Hcos(conj Hus(conj Hust(conj Hua Hgd)))))))))))))))))))))))))))).
*intros k v Hk. rewrite FLOOKUP_DRESTRICT in Hk. destruct(classical_dec _)as[Hin|]; [|discriminate].
rewrite(Hio k(ExtCall idx)0 Hin). cbn[targetSem.get_reg_value].
rewrite Rta by(intros ->;exact(Hlsr Hin)). exact(Hregs k v Hk).
*intros k v Hk. discriminate Hk.
*intros k i n0 Hk. unfold shift_seq. exact(Hio k i(n0+1)Hk).
- eexists e,(lv+cost(inr(CallFFI idx))),_. split; [reflexivity|]. split; [subst e;same_clock|]. cbn[wpost halt_view]. split.
+eapply(YhvQ cost); [exact first|].
exact(Yhve cost ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll outcome Ecf).
+exact Hffi.
Qed.
End WeightedBlocks.
Theorem YhwX {a c ffi_t} (W:kinds a)R T p P(s:stackSem.state a c ffi_t) : (0<=R)%Z ->leaf p=true ->wcost W R T p=Some P ->wcredited(Ypf W)R P(p,s).
Proof.
intros pos L E. destruct p;cbn[leaf]in L;try discriminate L;cbn[wcost]in E;injection E as<-.
all:first[exact(weigh_Skip(Ypf W)R s)|exact(weigh_Inst(Ypf W)R _ s)|exact(weigh_Tick(Ypf W)R s)
|exact(weigh_Halt(Ypf W)R _ s)|exact(weigh_Return(Ypf W)R _ s)|exact(weigh_Raise(Ypf W)R _ s)
|exact(weigh_Continue(Ypf W)R _ s)|exact(weigh_CodeBufferWrite(Ypf W)R _ _ s)
|exact(weigh_Break(Ypf W)R(k_jump W)_ s(fun _=>eq_refl))
|exact(weigh_LocValue(Ypf W)R(k_loc W)_ _ _ s(fun _ _=>eq_refl))
|exact(weigh_ShMemOp(Ypf W)R _(k_share W _)_ _ s pos(fun _ _=>eq_refl))
|exact(weigh_FFI(Ypf W)R(k_loc W)_ _ _ _ _ _ s(fun _ _=>eq_refl))].
Qed.
End QcIy.
Module QcIz.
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
Import Qa3i Qa3j QcIM QcIN QcIQ QcIm QcIx QcIn.
Import ZArith.
Open Scope N_scope.
Section WeightedSequence.
Context {a:N} {c ffi_t:Type} (W:kinds a) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Theorem YhwY P Q c1 c2 s:wcredited(Ypf W)R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) ->wcredited(Ypf W)R Q(c2,u)) ->wcredited(Ypf W)R(pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He.
destruct(evaluate(c1,s))as[res1 s1]eqn:E1.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[flatten]in Hci.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
assert(Hci1:code_installed(pc t1) (append xs) (labSem.code t1) /\
code_installed(pc t1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH(FILTER(negb ∘ is_Label) (append(FST(if t then(Append(Append xs(List[Label n 1 0]))ys, (nr1||nr2,m2))else(Append xs ys, (nr1||nr2,m2)))))) =LENGTH(FILTER(negb ∘ is_Label) (append xs)) +LENGTH(FILTER(negb ∘ is_Label) (append ys))).
{ destruct t;cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;apply code_installed_append_imp in Hci as[Hx Hy]; (split; [exact Hx|]);
[cbn[code_installed is_Label]in Hy;destruct Hy as[_ Hy]|];
(split; [exact Hy|]);rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|];reflexivity. }
destruct Hci1 as(Hx&Hy&Hlen).
destruct res1 as[x|].
- injection He as<- <-.
destruct(first false(SOME x)s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&Hp).
destruct(YhuN P Q x b1 price1)as(d&price&le).
exists d,ck,t2. split; [exact price|]. split; [cbn[snd]in B;lia|]. cbn[fst snd]in Hp. rewrite F1 in Hp. eapply Yhvl; [discriminate|exact Hp].
- destruct(first false NONE s1 n l cs bs t1 E1 ltac:(discriminate)ltac:(discriminate)Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&Hp1).
cbn[fst snd]in Hp1. rewrite F1 in Hp1. cbn[FST fst]in Hp1. pose proof Hp1 as Hp1'.
cbn[wpost halt_view OPTION_MAP]in Hp1'.
destruct Hp1' as(_&F1' &F2' &F3' &F4' &F5' &Hpre&Hpc&Hs1).
assert(Hci2:code_installed(pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact(code_installed_isPREFIX _ _ _ _(conj Hy Hpre)). }
assert(Hev2:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t2))) (cs++bs++ [0])).
{ exact(every_is_some_loc_to_pc_prefix n _ _ _(conj Hev Hpre)). }
rewrite<- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct(second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn[fst snd];rewrite F2;exact Hci2)Hev2)as(b2&ck' &t3&price2&B2&Hp2).
cbn[fst snd]in Hp2. rewrite F2 in Hp2. cbn[FST fst]in Hp2.
destruct(YhuO P Q r b1 b2 price1 price2)as(d&price&le).
exists d, (ck+ck'),t3. split; [exact price|]. split; [cbn[snd]in B,B2;unfold spent in*;lia|]. eapply Yhvk; [exact Hp1|exact Hp2|]. cbn[fst flatten]. rewrite F1,F2. exact Hlen.
Qed.
End WeightedSequence.
End QcIz.
Module QcJ0.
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
Import Qa3i Qa3j QcIM QcIN QcIQ QcIm QcIx QcIn.
Import ZArith.
Open Scope N_scope.
Lemma YhwZ {a} (W:kinds a) (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge P r=Some b ->exists d,charge(Yhvq W x y P Q)r=Some d/\ (Z.of_N(k_cmp W)+b<=d)%Z.
Proof. intros S E. unfold Yhvq. rewrite S. apply YhuJ. rewrite charge_pshift,E. reflexivity. Qed.
Lemma Yhwa {a} (W:kinds a) (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge Q r=Some b ->exists d,charge(Yhvq W x y P Q)r=Some d/\ (Z.of_N(k_cmp W)+b<=d)%Z/\
((is_Skip x||is_Skip y||noret x||noret y)%bool=false ->r=None -> (Z.of_N(k_cmp W)+Z.of_N(k_jump W)+b<=d)%Z).
Proof.
intros S E. unfold Yhvq,ofw. rewrite S.
destruct(is_Skip x||is_Skip y||noret x||noret y)%bool.
- destruct(YhuK(pshift(Z.of_N(k_cmp W))P) (pshift(Z.of_N(k_cmp W))Q)r(Z.of_N(k_cmp W)+b))as(d&D&le);
[rewrite charge_pshift,E;reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct(YhuK(pshift(Z.of_N(k_cmp W))P) (pshift(Z.of_N(k_cmp W)) (Yhu2(Z.of_N(k_jump W))Q))r(Z.of_N(k_cmp W)+match r with None=>Z.of_N(k_jump W)+b|Some _=>b end))as(d&D&le);
[rewrite charge_pshift,(YhuM _ _ _ _ E);reflexivity|].
exists d. split; [exact D|]. split; [destruct r;lia|intros _ ->;lia].
Qed.
Section WeightedConditional.
Context {a:N} {c ffi_t:Type} (W:kinds a) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Lemma Yhwb(t1:labSem.state a c ffi_t)cmp r1 ri L1 L2 w b l0 p:asm_fetch t1=SOME(LabAsm(JumpCmp cmp r1 ri(Lab L1 L2))w b l0) ->wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME true ->loc_to_pc L1 L2(labSem.code t1) =SOME p ->paid(Ypf W)t1(upd_pc p t1) (k_cmp W).
Proof.
intros F C L. exact(paid_step(Ypf W)_ _ _(YhvZ _ _ _ _ _ _ _ _ _ _ F C L) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma Yhwc(t1:labSem.state a c ffi_t)cmp r1 ri lb w b l0:asm_fetch t1=SOME(LabAsm(JumpCmp cmp r1 ri lb)w b l0) ->wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME false ->paid(Ypf W)t1(upd_pc(pc t1+1)t1) (k_cmp W).
Proof.
intros F C. exact(paid_step(Ypf W)_ _ _(Yhva _ _ _ _ _ _ _ _ F C) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma Yhwd(t1:labSem.state a c ffi_t)L1 L2 w b l0 p:asm_fetch t1=SOME(LabAsm(Jump(Lab L1 L2))w b l0) ->loc_to_pc L1 L2(labSem.code t1) =SOME p ->paid(Ypf W)t1(upd_pc p t1) (k_jump W).
Proof.
intros F L. exact(paid_step(Ypf W)_ _ _(YhvY _ _ _ _ _ _ _ F L) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma Yhwe P p s t1 n cs bs:wcredited(Ypf W)R P(p,s) ->state_rel s t1 ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++ [0]) ->is_Skip p=true ->exists e,p_next P=Some e/\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct(H false None s n 0 cs bs t1(evaluate_Skip s)ltac:(discriminate)ltac:(discriminate)Hs eq_refl Logic.I Hev)as(e&ck&t2&E&le&_). exists e. split; [exact E|]. unfold spent in le. cbn[snd]in le. lia.
Qed.
Theorem Yhwf P Q cmp r1 ri c1 c2 s:wcredited(Ypf W)R P(c1,s) ->wcredited(Ypf W)R Q(c2,s) ->wcredited(Ypf W)R(Yhvq W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var r1 s)as[x|]eqn:Ex; [|injection He as<- <-;congruence].
destruct(get_var_imm ri s)as[y|]eqn:Ey; [|injection He as<- <-;congruence].
destruct(wordSem.word_cmp cmp x y)as[b|]eqn:Eb; [|injection He as<- <-;congruence].
assert(Rx:read_reg r1 t1=x)by(unfold get_var in Ex;exact(sr_regs _ _ _ _ Hs Ex)).
assert(Ry:reg_imm ri t1=y)by exact(state_rel_get_var_imm _ _ _ _(conj Hs Ey)).
assert(Ecmp:wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME b)by(rewrite Rx,Ry;exact Eb).
assert(Encmp:wordSem.word_cmp(negate cmp) (read_reg r1 t1) (reg_imm ri t1) =SOME(negb b))by(rewrite word_cmp_negate,Ecmp;reflexivity).
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[fst flatten]in Hci|- *.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
pose proof(YhuR c1 false n l cs bs)as flag1. rewrite F1 in flag1. cbn[FST SND fst snd]in flag1.
pose proof(YhuR c2 false n m1 cs bs)as flag2. rewrite F2 in flag2. cbn[FST SND fst snd]in flag2.
pose proof(Yhwe P c1 s t1 n cs bs first Hs Hev)as skip1.
pose proof(Yhwe Q c2 s t1 n cs bs second Hs Hev)as skip2.
assert(IH1:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append xs) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c1,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Yhvq W c1 c2 P Q)r=Some d) /\ (Z.of_N(k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z/\ wpost(Ypf W)r s2 t1' t2 ck(append xs)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca1)ltac:(cbn[fst];rewrite F1;exact Hc')Hv')as(e&ck&t2&price&bound&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F1 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(Z.of_N(k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct(YhwZ W c1 c2 P Q r e both price)as(d&D&le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert(IH2:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append ys) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c2,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Yhvq W c1 c2 P Q)r=Some d) /\ (Z.of_N(k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z/\
((is_Skip c1||is_Skip c2||noret c1||noret c2)%bool=false ->r=None -> (Z.of_N(k_cmp W)+Z.of_N(k_jump W)+Z.of_N ck<=d+R*spent s s2)%Z) /\ wpost(Ypf W)r s2 t1' t2 ck(append ys)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca2)ltac:(cbn[fst];rewrite F2;exact Hc')Hv')as(e&ck&t2&price&bound&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F2 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(Z.of_N(k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as[->_];discriminate|]. auto. }
destruct(Yhwa W c1 c2 P Q r e both price)as(d&D&le&more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y;specialize(more X Y);lia|]. auto. }
clear first second.
destruct(is_Skip c1)eqn:S1, (is_Skip c2)eqn:S2;cbn[andb FST fst]in Hci|- *.
-  
apply is_Skip_true in S1,S2;subst c1 c2.
destruct b;rewrite evaluate_Skip in He;injection He as<- <-.
all:destruct(skip1 eq_refl)as(e1&X1&Y1), (skip2 eq_refl)as(e2&X2&Y2).
all:exists(Z.max e1 e2),0,t1;split; [cbn;rewrite X1,X2;reflexivity|];split; [unfold spent;lia|];rewrite append_List;apply Yhvm;exact Hs.
-  
apply is_Skip_true in S1;subst c1.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip1 eq_refl)as(e&X&Y).
destruct(YhwZ W(a:=a)Skip c2 P Q None e S2 X)as(d&D&le).
exists d, (k_cmp W+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1). split; [exact D|]. split; [unfold spent;lia|].
eapply Yhvn.
*eapply Yhwb; [eassumption|exact Ecmp|]. eassumption.
*apply Yhvm,state_rel_with_pc,Hs.
*len_tac.
+destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
*eapply Yhwc; [eassumption|exact Ecmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
-  
apply is_Skip_true in S2;subst c2.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
*eapply Yhwc; [eassumption|exact Encmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip2 eq_refl)as(e&X&Y).
destruct(Yhwa W(a:=a)c1 Skip P Q None e ltac:(rewrite S1;reflexivity)X)as(d&D&le&_).
exists d, (k_cmp W+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1). split; [exact D|]. split; [unfold spent;lia|].
eapply Yhvn.
*eapply Yhwb; [eassumption|exact Encmp|]. eassumption.
*apply Yhvm,state_rel_with_pc,Hs.
*len_tac.
-  
pose proof(@no_ret_correct a c ffi_t false c1 n l cs bs)as NR1. rewrite F1 in NR1. cbn[FST SND fst snd]in NR1.
pose proof(@no_ret_correct a c ffi_t false c2 n m1 cs bs)as NR2. rewrite F2 in NR2. cbn[FST SND fst snd]in NR2.
destruct nr1; [|destruct nr2];cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;ci_split.
+destruct b.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR1 eq_refl s);rewrite He in NR1;discriminate).
destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
-- eapply Yhwc; [eassumption|exact Encmp].
-- apply(Yhvl _ _ _ _ _ _(append xs) (append xs++Label n m2 0::append ys)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
*destruct(IH2(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1)
(state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
-- eapply Yhwb; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1)
(state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
-- eapply Yhwb; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR2 eq_refl s);rewrite He in NR2;discriminate).
destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
-- eapply Yhwc; [eassumption|exact Ecmp].
-- apply(Yhvl _ _ _ _ _ _(append ys) (append ys++Label n m2 0::append xs)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)) +1)t1)
(state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
-- eapply Yhwb; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
destruct r as[r'|].
-- exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Yhvn.
++eapply Yhwc; [eassumption|exact Ecmp].
++apply(Yhvl _ _ _ _ _ _(append ys) (append ys++LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0])); [discriminate|exact Hp].
++cbn[pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn[wpost halt_view OPTION_MAP]in Hp'.
destruct Hp' as(_&_&_&_&_&_&Hpre&Hpc&Hs2).
cbn[pc upd_pc set_pc]in Hpc. cbn[labSem.code upd_pc set_pc]in Hpre.
match goal with|Hj:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n(m2+1)))_ _ _),Hl:loc_to_pc n(m2+1)_=SOME ?E|- _=>pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre))as Hj';pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hl Hpre))as Hl';exists d, (k_cmp W+ (ck+ (k_jump W+0))), (upd_pc E t2)end.
split; [apply price;reflexivity|]. split; [specialize(more ltac:(rewrite<- flag1, <- flag2;reflexivity)eq_refl);lia|].
set(JT:=LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0]).
eapply(Yhvn _ _ _ _ _ _ _ _(append ys++JT)).
++eapply Yhwc; [eassumption|exact Ecmp].
++eapply(Yhvk _ _ _ _ _ _ _ _ _(append ys)JT(append ys++JT)); [exact Hp| |].
**eapply(Yhvn _ _ _ _ _ _ _ _[]JT).
--- eapply Yhwd; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply Yhvm,state_rel_with_pc,Hs2.
--- rewrite Hpc. subst JT. len_tac.
**rewrite LENGTH_FILTER_app. reflexivity.
++subst JT. cbn[pc upd_pc set_pc]. len_tac.
Qed.
End WeightedConditional.
End QcJ0.
Module QcJ1.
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
Import Qa3i Qa3j.
Import ZArith.
Import QcIM QcIN QcIm QcIn.
Section WeightedLoop.
Context {a:N} {c ffi_t:Type} (W:kinds a).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
 
Lemma Yhwg r r' (s2:stackSem.state a c ffi_t)t1 t2 w(L L':list(line a))n cs bs cs' bs' :r<>None ->r'<>None ->halt_view r=halt_view r' ->OPTION_MAP(fun x=>result_view x n cs bs)r'=OPTION_MAP(fun x=>result_view x n cs' bs')r ->wpost(Ypf W)r s2 t1 t2 w L n cs' bs' ->wpost(Ypf W)r' s2 t1 t2 w L' n cs bs.
Proof.
intros A B C D H. unfold wpost in*. rewrite<- C,D. destruct(halt_view r); [exact H|].
destruct r as[x|]; [|congruence]. exact H.
Qed.
 
Lemma Yhwh R B P(res:option(result a))d:Yhvr W R B=Some P ->cont_loop res=true ->charge B res=Some d -> (d+Z.of_N(k_jump W)<=R)%Z.
Proof.
unfold Yhvr,ofw. intros rule more E. apply cont_loop_IMP in more.
destruct(p_next B)as[x|]eqn:X, (level(p_continue B)0)as[y|]eqn:Y;cbn[zmax]in rule;match type of rule with| (if(?q<=?R)%Z then _ else _)=_=>destruct(Z.leb_spec q R); [clear rule|discriminate rule]
|_=>idtac end;destruct more as[->| ->];cbn[charge]in E;rewrite ?X, ?Y in E;try discriminate E;injection E as<-;lia.
Qed.
 
Lemma Yhwi R B P(res:option(result a)) :Yhvr W R B=Some P ->cont_loop res=false ->charge P(exit_loop res)=charge B res.
Proof.
intros rule stop.
assert(E:P=mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))by(unfold Yhvr in rule;cbv zeta in rule;match type of rule with(if ?q then _ else _)=_=>destruct q end;congruence).
subst P. clear rule. destruct res as[x|]; [|discriminate stop].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in stop|-*;try reflexivity.
- destruct(N.eqb_spec k 0)as[->|nz]; [reflexivity|]. exact(QcIU.level_tl _ _ nz).
- apply N.eqb_neq in stop. exact(QcIU.level_tl _ _ stop).
Qed.
 
Theorem Yhwj R B P c1 s:Yhvr W R B=Some P ->wcredited(Ypf W)R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->wcredited(Ypf W)R P(Loop c1,dec_clock u)) ->wcredited(Ypf W)R P(Loop c1,s).
Proof.
intros rule body_price IH. rename B into inner. fc_intro.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct(evaluate(c1,s))as[res s1]eqn:E1.
cbn[call_args]in Hca.
cbn[flatten]in Hci|- *.
destruct(flatten false c1 n(l+2) (l::cs) ((l+1) ::bs))as[xs[nr1 m1]]eqn:F1.
cbn[FST fst]in Hci|- *. rewrite ?append_Append, ?append_List in Hci|- *.
rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
assert(Hci_all:True ->code_installed(pc t1) (Label n l 0::append xs++
[LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0]) (labSem.code t1))by(intros _;exact Hci).
ci_split.
match goal with|H1:loc_to_pc n l _=SOME ?P1,H2:loc_to_pc n(l+1)_=SOME ?P2|- _=>rename H1 into Ll;rename H2 into Ll1
end.
assert(Hev1:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) ((l::cs) ++ ((l+1) ::bs) ++ [0])).
{ unfold is_true in*. rewrite EVERY_Forall in Hev|- *. cbn[app]. constructor; [rewrite Ll;reflexivity|].
apply Forall_app in Hev as[Hc Hbs]. apply Forall_app;split; [exact Hc|].
constructor; [rewrite Ll1;reflexivity|exact Hbs]. }
destruct(body_price false res s1 n(l+2) (l::cs) ((l+1) ::bs)t1 E1
ltac:(intros ->;destruct(cont_loop(SOME Error))eqn:X; [discriminate X|];injection He as<- <-;exact(Hr eq_refl))ltac:(intros ->;cbn[cont_loop exit_loop]in He;injection He as<- <-;exact(Ht eq_refl))Hs Hca ltac:(cbn[fst];rewrite F1;ci_at)Hev1)as(d&ck&t2&price_ok&bound&Hp). cbn[snd]in bound.
cbn[fst]in Hp. rewrite F1 in Hp. cbn[FST fst]in Hp.
match goal with|H:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n l))_ _ _) |- _=>rename H into Hjmp
end.
destruct(cont_loop res)eqn:Ecl.
-  
assert(J:paid(Ypf W)t1 t2 ck/\
len_reg t2=len_reg t1/\ ptr_reg t2=ptr_reg t1/\ len2_reg t2=len2_reg t1/\
ptr2_reg t2=ptr2_reg t1/\ link_reg t2=link_reg t1/\
isPREFIX(labSem.code t1) (labSem.code t2) /\ state_rel s1 t2/\
asm_fetch_aux(pc t2) (labSem.code t2) =SOME(LabAsm(Jump(Lab n l)) (n2w 0) []0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as[->| ->].
- cbn[wpost halt_view OPTION_MAP]in Hp. destruct Hp as(A&B&C&D&E&F&G&Hpc&Hs1).
repeat(split; [assumption|]).
rewrite Hpc. exact(afa_isPREFIX _ _ _ _(conj Hjmp G)).
- cbn[wpost halt_view OPTION_MAP result_view]in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as(A&B&C&D&E&F&G&Hs1&Hj). cbn[code_installed is_Label]in Hj.
repeat(split; [assumption|]). exact(proj1 Hj). }
destruct J as(Hev2&R1&R2&R3&R4&R5&Hpre&Hs1&Hj).
pose proof(sr_clock _ _ Hs1)as Hc2.
destruct(clock s1=? 0)eqn:Ec0.
+injection He as<- <-. exfalso;exact(Ht eq_refl).
+apply N.eqb_neq in Ec0.
specialize(IH res s1 eq_refl Ecl Ec0).
pose proof(Yhwh _ _ _ _ _ rule Ecl price_ok)as cheap.
set(t1' :=upd_pc(pc t1) (labSem.dec_clock t2)).
assert(Hs1' :state_rel(dec_clock s1)t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hs1).
assert(Ll' :loc_to_pc n l(labSem.code t2) =SOME(pc t1))by exact(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll Hpre)).
destruct(IH false r s2 n l cs bs t1' He Hr Ht Hs1'
ltac:(cbn[fst call_args];subst t1';cbn[upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg];rewrite R1,R2,R3,R4,R5;exact Hca)ltac:(cbn[fst flatten];rewrite F1;cbn[FST fst];rewrite ?append_Append, ?append_List;rewrite<- ?app_assoc;cbn[app];subst t1';cbn[pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];exact(code_installed_isPREFIX _ _ _ _(conj(Hci_all Logic.I)Hpre)))ltac:(subst t1';exact(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev Hpre))))as(e&ck3&t3&paid3&bound3&Hp3).
cbn[fst flatten]in Hp3. rewrite F1 in Hp3. cbn[FST fst]in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite<- ?app_assoc in Hp3. cbn[app]in Hp3.
exists e, (ck+k_jump W+ck3),t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0;cbn[fst snd]in bound3;unfold spent in*;change(clock(dec_clock s1))with(clock s1-1)in bound3;rewrite N2Z.inj_sub in bound3 by lia;rewrite !N2Z.inj_add;change(Z.of_N 1)with 1%Z in bound3;lia|].
apply(Yhvj _ _ _ _ t1' _ _ _ _(Label n l 0::append xs++
[LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0])_ _ _); [|exact Hp3| | | | | | |].
*apply(paid_trans _ _ t2 _ _ _ Hev2).
exact(YhvT(Ypf W)t2(inr(Jump(Lab n l))) (upd_pc(pc t1)t2) (YhvY t2 n l(n2w 0) []0 _ Hj Ll')eq_refl).
*exact R1.
*exact R2.
*exact R3.
*exact R4.
*exact R5.
*exact Hpre.
*reflexivity.
-  
injection He as<- <-.
pose proof(eq_trans(Yhwi _ _ _ _ rule Ecl)price_ok)as due.
destruct res as[x|]; [|discriminate Ecl].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in Ecl,due|- *.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+destruct(k=? 0)eqn:Ek.
*apply N.eqb_eq in Ek;subst k. exists d,ck,t2. split; [exact due|]. split; [exact bound|].
cbn[wpost halt_view OPTION_MAP result_view]in Hp|- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as(A&B&C&D&E&F&G&_&Hw).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll1 G))as Ll1'.
destruct(Hw _ Ll1')as[Hw1 Hw2].
post_split;try assumption. split; [|exact Hw2]. rewrite<- Hw1. len_tac.
*exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+apply N.eqb_neq in Ecl.
exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Yhwg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exfalso;exact(Hr eq_refl).
Qed.
 
End WeightedLoop.
End QcJ1.
Module QcJ2.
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
Import Qa3i Qa3j QcIM QcIN QcIm QcIn.
Import ZArith.
Open Scope N_scope.
 
Lemma Yhwk {b a} (W:kinds b)R F(r:option(result a)) :bad_fun_return r=false ->charge(Yhvt W R F)r=charge(Yhvs R(k_cmp W)F)r.
Proof.
assert(none:forall x,zmax None x=x)by(intros[x|];reflexivity).
destruct r as[[]|];intros E;try discriminate E;try reflexivity;apply none.
Qed.
Lemma Yhwl {a} R j F(r:option(result a))b:bad_fun_return r=false ->charge F r=Some b ->charge(Yhvs R j F)r=Some(Z.of_N j-R+b)%Z.
Proof. destruct r as[[]|];cbn;try discriminate;intros _ ->;reflexivity. Qed.
Section WeightedTailCalls.
Context {a:N} {c ffi_t:Type} (W:kinds a) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
Lemma Yhwm j F s res s' t1 t1' (L L':list(line a))n cs bs n' cs' bs' :bad_fun_return res=false ->clock s<>0 ->paid(Ypf W)t1 t1' j ->len_reg t1'=len_reg t1 ->ptr_reg t1'=ptr_reg t1 ->len2_reg t1'=len2_reg t1 ->ptr2_reg t1'=ptr2_reg t1 ->link_reg t1'=link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') ->
(exists b X t2,charge F res=Some b/\ (Z.of_N X<=b+R*spent(dec_clock s)s')%Z/\
wpost(Ypf W)res s' t1' t2 X L' n' cs' bs') ->exists b X t2,charge(Yhvs R j F)res=Some b/\ (Z.of_N X<=b+R*spent s s')%Z/\
wpost(Ypf W)res s' t1 t2 X L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre(b&X&t2&Ch&bound&Hp).
exists(Z.of_N j-R+b)%Z,(j+X),t2. split; [exact(Yhwl _ _ _ _ _ Hb Ch)|]. split.
{ replace(spent s s')with(1+spent(dec_clock s)s')%Z
by(unfold spent;change(clock(dec_clock s))with(clock s-1);lia).
rewrite Z.mul_add_distr_l. lia. }
destruct res as[x|]; [|discriminate Hb].
assert(Hv:forall nn cc bb,result_view x nn cc bb=result_view x n' cs' bs')by(destruct x;try discriminate Hb;reflexivity).
unfold wpost in*. destruct(halt_view(SOME x))as[res|].
- destruct Hp as[H Hffi]. split; [exact(YhvQ _ _ _ _ _ _ _ Hstep H)|exact Hffi].
- cbn[OPTION_MAP]in*. rewrite Hv. destruct Hp as(P&F1&F2&F3&F4&F5&Hpre' &Hm).
post_split;try congruence;try exact Hm.
+exact(paid_trans _ _ _ _ _ _ Hstep P).
+exact(isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.
Lemma call_paid s t1 dest prog0:state_rel s t1 ->find_code dest(regs s) (code s)=Some prog0 ->asm_fetch_aux(pc t1) (labSem.code t1)=Some(compile_jump dest) ->exists loc pc0,lookup loc(code s)=Some prog0/\ loc_to_pc loc 0(labSem.code t1)=Some pc0/\
paid(Ypf W)t1(upd_pc pc0(labSem.dec_clock t1)) (Yhvp W dest).
Proof.
intros Hs Hf Hfe. destruct dest as[d|r];cbn[find_code compile_jump]in Hf,Hfe.
- destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YhvT _ t1 _(upd_pc pc0 t1) (YhvY t1 d 0 _ _ _ pc0 Hfe Hl)eq_refl).
- destruct(FLOOKUP(regs s)r)as[[w|loc k]|]eqn:Er;try discriminate Hf.
destruct(k=? 0)eqn:Ek; [|discriminate Hf]. apply N.eqb_eq in Ek;subst k.
destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YhvT _ t1 _(upd_pc pc0 t1) (YhvW t1 r _ _ loc 0 pc0 Hfe(sr_regs _ _ _ _ Hs Er)Hl)eq_refl).
Qed.
Theorem weigh_Call_none dest F s:
(forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock s)) ->wcredited(Ypf W)R(Yhvs R(Yhvp W dest)F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(prog a* (N*N)) =NONE)))with false in He
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s=? 0)eqn:Ec0.
- injection He as<- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(call_paid s t1 dest prog0 Hs Ef ltac:(eassumption))as(loc&pc0&El&Hl&Hstep).
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0' &Hcp0&Hl0). rewrite Hl in Hl0. injection Hl0 as<-.
set(t1' :=upd_pc pc0(labSem.dec_clock t1)).
apply(Yhwm(Yhvp W dest)F s _ _ t1 t1' _(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))_ _ _ loc[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+exact Hstep.
+specialize(IH _ eq_refl Ec0). exact(IH true res s' loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl;reflexivity)).
Qed.
Theorem weigh_RawCall i F s:
(forall x y,lookup i(code s)=Some(Seq x y) ->clock s<>0 ->wcredited(Ypf W)R F(y,dec_clock s)) ->wcredited(Ypf W)R(Yhvs R(k_jump W)F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
destruct prog0 as[| | | | | |p1 body| | | | | | | | | | | | | | | | | | | | | | | | | | | ];cbn[dest_Seq]in He;try(injection He as<- <-;congruence).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s=? 0)eqn:Ec0.
- injection He as<- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0&Hcp0&Hl0).
cbn[call_args]in Hca0. apply Bool.andb_true_iff in Hca0 as[_ Hcab].
cbn[flatten]in Hcp0.
destruct(flatten false p1 i(stack_alloc.next_lab(Seq p1 body)2) [] [])as[xs[nr1 m1]]eqn:F1.
destruct(flatten false body i m1[] [])as[ys[nr2 m2]]eqn:F2.
cbn[FST fst]in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite<- ?app_assoc in Hcp0. cbn[app]in Hcp0.
apply code_installed_append_imp in Hcp0 as[_ Hcp0]. cbn[code_installed is_Label]in Hcp0.
destruct Hcp0 as[Hl1 Hcy].
set(P1:=pc0+LENGTH(FILTER(negb ∘ is_Label) (append xs))).
set(t1' :=upd_pc P1(labSem.dec_clock t1)).
apply(Yhwm(k_jump W)F s _ _ t1 t1' _(append ys)_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+exact(YhvT _ t1 _(upd_pc P1 t1) (YhvY t1 i 1 _ _ _ P1 ltac:(eassumption)Hl1)eq_refl).
+specialize(IH _ _ eq_refl Ec0). destruct(IH false res s' i m1[] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hcab
ltac:(cbn[fst];rewrite F2;exact Hcy)ltac:(subst t1';cbn;rewrite Hl0;reflexivity))as(b&X&t2&Ch&bound&Hp).
cbn[fst]in Hp. rewrite F2 in Hp. exists b,X,t2;auto.
Qed.
Theorem weigh_JumpLower r1 r2 i F s:
(forall p,lookup i(code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock s)) ->wcredited(Ypf W)R(Yhvt W R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
destruct(FLOOKUP(regs s)r1)as[[x|]|]eqn:E1;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s)r2)as[[y|]|]eqn:E2;try(injection He as<- <-;congruence).
pose proof(sr_regs _ _ _ _ Hs E1)as R1. pose proof(sr_regs _ _ _ _ Hs E2)as R2.
fl_norm Hci. ci_split.
destruct(asm.word_cmp Lower x y)eqn:Elw.
- cbn[find_code]in He. destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s=? 0)eqn:Ec0.
+injection He as<- <-. congruence.
+apply N.eqb_neq in Ec0.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0&pc0&Hcp0&Hl0).
set(t1' :=upd_pc pc0(labSem.dec_clock t1)).
rewrite(Yhwk W R F res Eb).
apply(Yhwm(k_cmp W)F s _ _ t1 t1' _(append(FST(flatten true prog0 i(stack_alloc.next_lab prog0 2) [] [])))_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
*refine(YhvT _ t1 _(upd_pc pc0 t1) (YhvZ t1 Lower r1(Reg r2)i 0 _ _ _ pc0 ltac:(eassumption)_ Hl0)eq_refl).
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
*specialize(IH _ eq_refl Ec0). exact(IH true res s' i(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl0;reflexivity)).
- injection He as<- <-.
exists(Z.of_N(k_cmp W)),(k_cmp W),(inc_pc t1). split; [reflexivity|]. split; [unfold spent;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+refine(paid_step _ t1 _(inc_pc t1) (Yhva t1 Lower r1(Reg r2)_ _ _ _ ltac:(eassumption)_)_); [|cbn;lia].
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
+split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),Hs.
Qed.
End WeightedTailCalls.
End QcJ2.
Module QcJ3.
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
Import ZArith.
Import Qa3i Qa3j QcIM QcIN QcIW QcIm QcIn.
Open Scope N_scope.
 
Lemma Yhwn {a} (W:kinds a)R dest F Q(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(Yhvu W R dest F Q None)r=Some e/\ (ofw(k_loc W+Yhvp W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yhvu. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite charge_pmax,charge_pshift,EQ. apply zmax_right. reflexivity.
Qed.
 
Definition Yhwo {a} (W:kinds a) (r:option(result a)) :Z:=match r with None=>ofw(k_jump W) |Some _=>0 end.
Lemma Yhwp {a} (W:kinds a)R dest F Q K(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(Yhvu W R dest F Q(Some K))r=Some e/\ (ofw(k_loc W+Yhvp W dest)-R+b+d+Yhwo W r<=e)%Z.
Proof.
intros EF EQ. unfold Yhvu. cbv zeta. rewrite EF. cbn[zshift option_map after].
assert(EN:charge(Yhu2(ofw(k_jump W))Q)r=Some(Yhwo W r+d)%Z).
{ destruct r as[x|]; [destruct x;cbn[charge Yhu2 Yhwo p_return p_raise p_halt p_break p_continue]in*;rewrite ?Z.add_0_l;exact EQ|].
cbn[charge Yhu2 Yhwo p_next]in*. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift,EN.
match goal with|- context[zmax ?u(zmax(zshift ?x(Some ?y)) ?v)] =>destruct(zmax_left(zshift x(Some y))v _ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Yhwq {a} (W:kinds a)R dest F Q K(r:option(result a))b d:p_raise F=Some b ->charge K r=Some d ->exists e,charge(Yhvu W R dest F Q(Some K))r=Some e/\ (ofw(k_loc W+Yhvp W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yhvu. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite !charge_pmax, !charge_pshift,EQ.
match goal with|- context[zmax ?u(zmax ?v(zshift ?x(Some d)))] =>destruct(zmax_right v(zshift x(Some d))_ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Yhwr {a} (W:kinds a)R dest F Q(w:word_loc a)b:p_raise F=Some b ->exists e,charge(Yhvu W R dest F Q None) (Some(Exception w))=Some e/\ (ofw(k_loc W+Yhvp W dest)-R+b<=e)%Z.
Proof. intros EF. unfold Yhvu. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn[charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma Yhws {a} (W:kinds a)R dest F Q H(r:option(result a))b:halt_view r<>None ->charge F r=Some b ->r<>Some TimeOut ->exists e,charge(Yhvu W R dest F Q H)r=Some e/\ (ofw(k_loc W+Yhvp W dest)-R+b<=e)%Z.
Proof.
intros view EF T. unfold Yhvu. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as[[]|];try congruence;try(contradiction view;reflexivity);cbn[charge p_halt]in EF|-*;rewrite EF;reflexivity.
Qed.
Section AmortizedFlatten.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Variables(W:kinds a) (R:Z).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
|H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H
end
end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in
let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in
let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in
let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in
let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in
let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in
let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in
let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in
let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in
let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in
destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in
let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end
end.
 
Lemma Yhwt s t1 dest regs0 prog0:state_rel s t1 -> (forall r,dest=inr r ->FLOOKUP regs0 r=FLOOKUP(regs s)r) ->find_code dest regs0(code s) =SOME prog0 ->asm_fetch_aux(pc t1) (labSem.code t1) =SOME(compile_jump dest) ->exists loc pc0,lookup loc(code s) =SOME prog0/\ loc_to_pc loc 0(labSem.code t1) =SOME pc0/\
paid(Ypf W)t1(upd_pc pc0(labSem.dec_clock t1)) (Yhvp W dest).
Proof.
intros Hs Hreg Hf Hfe. destruct dest as[d|r];cbn[find_code compile_jump]in Hf,Hfe.
- destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YhvT(Ypf W)t1 _ _(YhvY t1 d 0 _ _ _ pc0 Hfe Hl)eq_refl).
- rewrite(Hreg r eq_refl)in Hf.
destruct(FLOOKUP(regs s)r)as[[w|loc k]|]eqn:Er;try discriminate.
destruct(k=? 0)eqn:Ek; [|discriminate]. apply N.eqb_eq in Ek;subst k.
destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YhvT(Ypf W)t1 _ _(YhvW t1 r _ _ loc 0 pc0 Hfe(sr_regs _ _ _ _ Hs Er)Hl)eq_refl).
Qed.
 
Lemma Yhwu cost res s' t1 t1' t2 V X(L L' :list(line a))n cs bs n' cs' bs' :bad_fun_return res=false ->paid cost t1 t1' V ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->link_reg t1' =link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') ->wpost cost res s' t1' t2 X L' n' cs' bs' ->wpost cost res s' t1 t2(V+X)L n cs bs.
Proof.
intros Hb Hstep E1 E2 E3 E4 E5 Hpre Hp. destruct res as[x|]; [|discriminate Hb].
assert(Hv:forall nn cc bb,result_view x nn cc bb=result_view x n' cs' bs')by(destruct x;try discriminate Hb;reflexivity).
unfold wpost in*. destruct(halt_view(SOME x))as[res|].
- destruct Hp as[Hh Hffi]. split; [exact(YhvQ _ _ _ _ _ _ _ Hstep Hh)|exact Hffi].
- cbn[OPTION_MAP]in*. rewrite Hv. destruct Hp as(P&F1&F2&F3&F4&F5&Hpre' &Hm).
post_split;try congruence;try exact Hm.
+exact(paid_trans _ _ _ _ _ _ Hstep P).
+exact(isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.
 
Theorem Yhwv ret_handler lr l1 l2 dest handler F Q HK s:
(handler=None<->HK=None) ->
(forall p,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Result(Loc l1 l2)),u) ->wcredited(Ypf W)R Q(ret_handler,u)) ->
(forall h k1 k2 K,handler=Some(h,(k1,k2)) ->HK=Some K ->forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Exception(Loc k1 k2)),u) ->wcredited(Ypf W)R K(h,u)) ->wcredited(Ypf W)R(Yhvu W R dest F Q HK) (Call(Some(ret_handler,(lr,(l1,l2))))dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca Hcah].
apply Bool.andb_true_iff in Hca as[Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn[fst flatten]in Hci|- *.
destruct(flatten false ret_handler n l cs bs)as[xs[nr1 m1]]eqn:F1.
assert(Hci_pre:True ->code_installed(pc t1)
([LabAsm(labLang.LocValue(link_reg t1) (Lab l1 l2)) (n2w 0) []0;compile_jump dest;Label l1 l2 0]
++append xs) (labSem.code t1)).
{ intros _. destruct handler as[[p2[k1 k2]]|].
- destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]. cbn[FST fst]in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as[Hci _].
exact Hci.
- cbn[FST fst]in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof(Hci_pre Logic.I)as Hcp. cbn[app]in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct(clock s=? 0)eqn:Ec0.
{ injection He as<- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set(s' :=set_var(link_reg t1) (Loc l1 l2)s).
set(ta:=inc_pc(upd_reg(link_reg t1) (Loc l1 l2)t1)).
assert(Hsa:state_rel s' ta)by(apply(state_rel_with_pc(pc t1+1)),set_var_upd_reg,Hs).
assert(Ef' :find_code dest(regs s') (code s') =SOME prog0).
{ destruct dest as[d|rr]; [exact Ef|]. cbn[find_code]in Ef|- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct(decide(link_reg t1=rr))as[E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn[regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct(decide(link_reg t1=rr)); [contradiction|exact Ef]. }
match goal with Hl:loc_to_pc l1 l2(labSem.code t1) =SOME ?P|- _=>rename Hl into Hll end.
destruct(Yhwt s' ta dest(regs s')prog0 Hsa(fun _ _=>eq_refl)Ef'
ltac:(subst ta;cbn[pc inc_pc set_pc upd_reg labSem.set_regs labSem.code];eassumption))as(loc&pc0&El&Hl0&Hstep).
assert(Hl0t:loc_to_pc loc 0(labSem.code t1) =SOME pc0)by exact Hl0.
set(t1' :=upd_pc pc0(labSem.dec_clock ta)).
set(V:=k_loc W+Yhvp W dest).
assert(Hpre_sim:paid(Ypf W)t1 t1' V).
{ apply(paid_trans _ _ ta); [|exact Hstep].
apply(paid_step(Ypf W)t1(inr(labLang.LocValue(link_reg t1) (Lab l1 l2))));
[eapply Yhvb;eassumption|subst ta;cbn;lia]. }
assert(Hs1' :state_rel(dec_clock s')t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hsa).
destruct(sr_code _ _ _ _ Hsa El)as(Hca0&pc0' &Hcp0&Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as<-.
destruct(evaluate(prog0,dec_clock s'))as[res sP]eqn:Ep.
assert(total:forall z,spent s z=(1+spent(dec_clock s')sP+spent sP z)%Z)by(intros z;apply Yhuh; [exact Ec0|reflexivity]).
assert(HPa:res<>SOME Error ->res<>SOME TimeOut ->exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s')sP)%Z/\ wpost(Ypf W)res sP t1' t2 ck(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))loc[] []).
{ intros Hre Hrt. specialize(callee _ eq_refl Ec0). fold s' in callee.
exact(callee true res sP loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta;exact Hca0)ltac:(subst t1' ta;exact Hcp0)ltac:(subst t1' ta;cbn;rewrite Hl0t;reflexivity)). }
assert(T:len_reg t1' =len_reg t1/\ ptr_reg t1' =ptr_reg t1/\ len2_reg t1' =len2_reg t1/\
ptr2_reg t1' =ptr2_reg t1/\ link_reg t1' =link_reg t1/\ labSem.code t1' =labSem.code t1)by(subst t1' ta;repeat split).
destruct T as(T1&T2&T3&T4&T5&T6).
 
assert(Hhd:forall p2 k1 k2 ys nr2 m2,handler=SOME(p2, (k1,k2)) ->flatten false p2 n m1 cs bs= (ys, (nr2,m2)) ->asm_fetch_aux(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (labSem.code t1) =SOME(LabAsm(Jump(Lab n m2)) (n2w 0) []0) /\
loc_to_pc k1 k2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) /\
code_installed(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 ->F2. clear -HciAll F2. rewrite F2 in HciAll. cbn[FST fst]in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite<- ?app_assoc in HciAll. cbn[app]in HciAll.
ci_split. repeat split;assumption. }
change(evaluate(prog0,dec_clock(set_var(link_reg t1) (Loc l1 l2)s)))with(evaluate(prog0,dec_clock s'))in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as[x|]; [|injection He as<- <-;congruence].
destruct x as[w|w|k|k|w| |f|].
-  
destruct(negb(bool_decide(w=Loc l1 l2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP). cbn[charge]in chargeP.
cbn[wpost halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hll HpreP))as HllP.
destruct(HwP _ HllP)as[HpcP HsP].
pose proof(paid_trans _ _ _ _ _ _ Hpre_sim HevP)as HsimP.
specialize(normal _ _ eq_refl Ec0 Ep).
destruct(normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcar)ltac:(cbn[fst];rewrite F1;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bR&ckR&tR&chargeR&boundR&HpR).
cbn[fst]in HpR. rewrite F1 in HpR. cbn[FST fst]in HpR.
cbn[snd]in boundR. rewrite total.
destruct handler as[[p2[k1 k2]]|].
+destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
destruct(Yhwp W R dest F Q K r bP bR chargeP chargeR)as(e&chargeE&big).
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
cbn[FST fst]. rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
set(TAIL:=LabAsm(Jump(Lab n m2)) (n2w 0) []0::Label k1 k2 0::append ys++ [Label n m2 0]).
destruct r as[r'|].
*exists e, ((V+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Yhwo]in*;unfold ofw in*;fold V in big;lia|].
apply(Yhvj _ _ _ t1 tP _(V+ckP)_ _(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- apply(Yhvl _ _ _ _ _ _(append xs)); [discriminate|exact HpR].
-- rewrite<- HpcP. subst TAIL. len_tac.
*pose proof HpR as HpR'. cbn[wpost halt_view OPTION_MAP]in HpR'.
destruct HpR' as(_&_&_&_&_&_&HpreR&HpcR&HsR).
pose proof(isPREFIX_trans' _ _ _ HpreP HpreR)as Hpre1R.
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre1R))as Hj'.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlm Hpre1R))as Hlm'.
exists e, ((V+ckP) + (ckR+ (k_jump W+0))),
(upd_pc(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))tR). split; [exact chargeE|]. split; [cbn[Yhwo]in*;unfold ofw in*;fold V in big;lia|].
apply(Yhvj _ _ _ t1 tP _(V+ckP)_ _(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- eapply(Yhvk _ _ _ _ _ _ _ _ _(append xs)TAIL(append xs++TAIL)); [exact HpR| |].
++eapply(Yhvn _ _ _ _ _(k_jump W)_ _[]TAIL).
**apply(paid_step(Ypf W)tR(inr(Jump(Lab n m2)))); [|cbn;lia]. eapply YhvY; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
**apply Yhvm,state_rel_with_pc,HsR.
**rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite<- HpcP. len_tac.
+destruct HK as[K|]; [discriminate(proj1 same eq_refl)|].
destruct(Yhwn W R dest F Q r bP bR chargeP chargeR)as(e&chargeE&big).
exists e, ((V+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Yhwo]in*;unfold ofw in*;fold V in big;lia|]. cbn[FST fst]. rewrite ?append_Append, ?append_List. cbn[app].
apply(Yhvj _ _ _ t1 tP _(V+ckP)_ _(append xs)_ _ _ HsimP HpR);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
-  
destruct handler as[[p2[k1 k2]]|].
+destruct(negb(bool_decide(w=Loc k1 k2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP). cbn[charge]in chargeP.
cbn[wpost halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlk HpreP))as HlkP.
destruct(HwP _ HlkP)as[HpcP HsP].
pose proof(paid_trans _ _ _ _ _ _ Hpre_sim HevP)as HsimP.
cbn[call_args]in Hcah.
destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
specialize(exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct(exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcah)ltac:(cbn[fst];rewrite F2;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bH&ckH&tH&chargeH&boundH&HpH).
cbn[fst]in HpH. rewrite F2 in HpH. cbn[FST fst]in HpH.
cbn[snd]in boundH. rewrite total.
destruct(Yhwq W R dest F Q K r bP bH chargeP chargeH)as(e&chargeE&big).
exists e, ((V+ckP) +ckH),tH. split; [exact chargeE|]. split; [cbn[Yhwo]in*;unfold ofw in*;fold V in big;lia|]. cbn[FST fst].
rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
apply(Yhvj _ _ _ t1 tP _(V+ckP)_ _(append ys)_ _ _ HsimP HpH);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
+injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP).
destruct HK as[K|]; [discriminate(proj1 same eq_refl)|]. destruct(Yhwr W R dest F Q w bP chargeP)as(e&chargeE&big).
pose proof(Yhwu(Ypf W) (Some(Exception w))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest None)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in*;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP).
destruct(Yhws W R dest F Q HK(Some(stackSem.Halt w))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
pose proof(Yhwu(Ypf W) (Some(stackSem.Halt w))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in*;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP).
destruct(Yhws W R dest F Q HK(Some(FinalFFI f))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
pose proof(Yhwu(Ypf W) (Some(FinalFFI f))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in*;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
Qed.
 
Theorem Yhww q lr l1 l2 dest h F Q HK s:
(forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Ypf W)R Q(q,u)) ->match h,HK with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Ypf W)R K(k,u)
|_,_=>False end ->wcredited(Ypf W)R(Yhvu W R dest F Q HK) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Proof.
intros callee normal exceptional. apply Yhwv.
- destruct h as[(k&k1&k2)|],HK as[K|];try contradiction exceptional;split;congruence.
- exact callee.
- intros p u E C0 V. exact(normal p _ u E C0 V).
- intros k k1 k2 K -> ->p u E C0 V. exact(exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End QcJ3.
Module QcJ4.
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
Import ZArith.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n QcIM QcIN QcIX QcIm QcIn QcIR QcIy QcIz QcJ0 QcJ1 QcJ2 QcJ3.
Section WeightedState.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(W:kinds a) (R:Z) (T:table).
 
Lemma Yhwx p s r u:evaluate(p,s)=(r,u) ->Yhvv W R T s ->Yhvv W R T u.
Proof.
intros E[C O]. destruct(evaluate_code_bitmaps p s r u E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(C n q L)|].
apply in_map_iff in M as(x& <- &M);apply In_GENLIST_iff in M as(i&bound& ->).
cbn in L;rewrite O in L;discriminate.
- intro i;rewrite Eo;unfold shift_seq;apply O.
Qed.
 
Lemma Yhwy s i p F:Yhvv W R T s ->lookup i(code s)=Some p ->whole T i=Some F ->exists C,wcost W R T p=Some C/\ ple C F.
Proof.
intros[K _]L found. destruct(K i p L)as[(C&P&E&W1&le&_)_].
rewrite found in W1;injection W1 as<-. exists C;auto.
Qed.
Lemma Yhwz s i p F:Yhvv W R T s ->lookup i(code s)=Some p ->any T=Some F ->exists C,wcost W R T p=Some C/\ ple C F.
Proof.
intros[K _]L found. destruct(K i p L)as[(C&P&E&W1&le&up)_].
exists C;split;[exact E|exact(ple_trans _ _ _ le(up F found))].
Qed.
Lemma Yhx0 s i x y F:Yhvv W R T s ->lookup i(code s)=Some(Seq x y) ->raw T i=Some F ->exists C,wcost W R T y=Some C/\ ple C F.
Proof. intros[K _]L found. exact(proj2(K i _ L)x y F eq_refl found). Qed.
Lemma Yhx1 s(regs:fmap N(word_loc a)) (dest:(N+N)%type)p F:Yhvv W R T s ->find_code dest regs(code s)=Some p ->target T dest=Some F ->exists C,wcost W R T p=Some C/\ ple C F.
Proof.
intros K. destruct dest as[i|reg];cbn[find_code target]; [apply Yhwy;exact K|].
destruct(FLOOKUP regs reg)as[[|loc k]|];try discriminate.
destruct(k=?0); [apply Yhwz;exact K|discriminate].
Qed.
End WeightedState.
Section WeightedInduction.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(W:kinds a) (R:Z) (T:table).
Hypothesis pos: (0<=R)%Z.
Definition compound(p:prog a) :bool:=match p with|Seq _ _|If _ _ _ _ _|Loop _|Call _ _ _|RawCall _|JumpLower _ _ _=>true|_=>false end.
Hypothesis leaf:forall p s P,compound p=false ->wcost W R T p=Some P ->wcredited(Ypf W)R P(p,s).
Hypothesis seq:forall c1 c2 P Q s,wcredited(Ypf W)R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) ->wcredited(Ypf W)R Q(c2,u)) ->wcredited(Ypf W)R(pthen P Q) (Seq c1 c2,s).
Hypothesis cond:forall cmp r1 ri c1 c2 P Q s,wcredited(Ypf W)R P(c1,s) ->wcredited(Ypf W)R Q(c2,s) ->wcredited(Ypf W)R(Yhvq W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop:forall c1 B P s,Yhvr W R B=Some P ->wcredited(Ypf W)R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->wcredited(Ypf W)R P(Loop c1,dec_clock u)) ->wcredited(Ypf W)R P(Loop c1,s).
Hypothesis tail:forall dest F s,
(forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock s)) ->wcredited(Ypf W)R(Yhvs R(Yhvp W dest)F) (Call None dest None,s).
Hypothesis rawc:forall dest F s,
(forall x y,lookup dest(code s)=Some(Seq x y) ->clock s<>0 ->wcredited(Ypf W)R F(y,dec_clock s)) ->wcredited(Ypf W)R(Yhvs R(k_jump W)F) (RawCall dest,s).
Hypothesis lower:forall r1 r2 dest F s,
(forall p,lookup dest(code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock s)) ->wcredited(Ypf W)R(Yhvt W R F) (JumpLower r1 r2 dest,s).
Hypothesis call:forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Ypf W)R Q(q,u)) ->match h,H with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Ypf W)R K(k,u)
|_,_=>False end ->wcredited(Ypf W)R(Yhvu W R dest F Q H) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Theorem Yhx2:forall(x:prog a*stackSem.state a c ffi_t)C,wcost W R T(fst x)=Some C ->Yhvv W R T(snd x) ->wcredited(Ypf W)R C x.
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros C E K;cbn[fst snd]in*.
assert(short:forall(q:prog a) (u:stackSem.state a c ffi_t)D,clock u<=clock s -> (psize q<psize p)%nat ->wcost W R T q=Some D ->Yhvv W R T u ->wcredited(Ypf W)R D(q,u)).
{ intros q u D le S. apply(IH(q,u)). destruct(N.eq_dec(clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert(early:forall(q:prog a) (u:stackSem.state a c ffi_t)D F,clock u<clock s ->wcost W R T q=Some D ->ple D F ->Yhvv W R T u ->wcredited(Ypf W)R F(q,u)).
{ intros q u D F lt D' le U. apply(Yhvo(Ypf W)R D F); [exact le|]. apply(IH(q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p;try(apply leaf; [reflexivity|exact E]).
all:cbn[wcost]in E.
- match type of E with context[target T ?d]=>set(dest:=d)in*end.
destruct o as[[q[lr[l1 l2]]]|].
+apply bind_some in E as(F&EF&E). apply bind_some in E as(Q&EQ&E).
assert(after_call:forall(p:prog a)res(u:stackSem.state a c ffi_t) (q':prog a)D,wcost W R T q'=Some D ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Ypf W)R D(q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply Yhwx;[exact Ev|exact K]].
pose proof(evaluate_clock _ _ _ _ Ev)as le;cbn[set_var set_regs dec_clock set_clock clock]in le;lia. }
assert(body:forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->wcredited(Ypf W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))).
{ intros p L nz. destruct(Yhx1 _ _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early; [cbn[set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as[[h[k1 k2]]|].
*apply bind_some in E as(H&EH&E). injection E as<-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
*injection E as<-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+destruct o0; [discriminate E|]. apply bind_some in E as(F&EF&E). injection E as<-. apply tail.
intros p L nz. destruct(Yhx1 _ _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply seq.
+eapply short; [lia|cbn;lia|exact EP|exact K].
+intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply Yhwx;eassumption].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply cond;eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as(B&EB&E). apply(loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof(evaluate_clock _ _ _ _ Ev);cbn[dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change(Yhvv W R T u);eapply Yhwx;eassumption.
- apply bind_some in E as(F&EF&E). injection E as<-. apply lower.
intros p L nz. destruct(Yhwy _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(F&EF&E). injection E as<-. apply rawc.
intros x y L nz. destruct(Yhx0 _ _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End WeightedInduction.
 
Theorem Yhx3 {a c ffi_t} (W:kinds a)R T: (0<=R)%Z ->forall(x:prog a*stackSem.state a c ffi_t)C,wcost W R T(fst x)=Some C ->Yhvv W R T(snd x) ->wcredited(Ypf W)R C x.
Proof.
intro pos. apply Yhx2.
- intros p s P N E. apply(YhwX W R T); [exact pos| |exact E].
destruct p;try reflexivity;try discriminate N;discriminate E.
- intros;apply YhwY;assumption.
- intros;apply Yhwf;assumption.
- intros c1 B P s;apply Yhwj.
- intros;apply weigh_Call_none;assumption.
- intros;apply weigh_RawCall;assumption.
- intros;apply weigh_JumpLower;assumption.
- intros;apply Yhww;assumption.
Qed.
End QcJ4.
Module QcJ5.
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
Import Qa3i Qa3j QcIM QcIN QcIm QcIn QcIP QcIZ QcIw QcJ4.
Import ZArith FMapPositive.
Open Scope N_scope.
 
Definition Yhx4(R:N) (d:table_data) (start B:N) :bool:=let top:= (Z.of_N B+Z.of_N R)%Z in
match whole(YhuD d)start with|None=>false|Some P=>(match p_halt P with None=>true|Some h=>(h<=?top)%Z end&&match p_return P with None=>true|Some b=>List.forallb(fun x:row=>match p_halt(snd(fst x))with
None=>true|Some h=>(b+h<=?top)%Z end) (rows d)end)%bool end.
Section WeightedEntry.
Context {a:N} {c ffi_t:Type} (W:kinds a).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Variable(R:N) (d:table_data).
Lemma wsound p s C:Yhvv W(Z.of_N R) (YhuD d)s ->wcost W(Z.of_N R) (YhuD d)p=Some C ->wcredited(Ypf W) (Z.of_N R)C(p,s).
Proof. intros K E. exact(Yhx3 W(Z.of_N R) (YhuD d) (N2Z.is_nonneg R) (p,s)C E K). Qed.
Lemma Yhx5 i p s:Yhvv W(Z.of_N R) (YhuD d)s ->lookup i(code s)=Some p ->exists P,whole(YhuD d)i=Some P/\ wcredited(Ypf W) (Z.of_N R)P(p,dec_clock s) /\
wcredited(Ypf W) (Z.of_N R)P(p,s).
Proof.
intros H L. destruct(proj1 H _ _ L)as[(C&P&E&V&le&_)_]. exists P. split;[exact V|].
split; (eapply Yhvo;[exact le|]);apply wsound; [exact H|exact E|exact H|exact E].
Qed.
Theorem Yhx6 B start s1 r s2 t1 out:Yhvv W(Z.of_N R) (YhuD d)s1 ->Yhx4 R d start B=true ->evaluate(Call None(inl start)None,s1)=(r,s2) ->state_rel s1 t1 ->loc_to_pc start 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\
(forall u:stackSem.state a c ffi_t,subspt(code s1) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u/\ clock v=clock u-1)) ->exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2/\ YIg(Ypf W) (labSem.set_clock ticks t1) <=R*(clock s1-clock s2)+B.
Proof.
intros table side He Hs Hpc finish. assert(Hr:r<>Some Error)by(intros ->;destruct finish as[F|(n&F&_)];discriminate).
pose proof He as He0.
rewrite evaluate_eqn in He. cbn[evaluate_body find_code]in He.
destruct(lookup start(code s1))as[prog|]eqn:El; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(stackLang.prog a* (N*N)) =NONE)))with false in He
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s1=? 0)eqn:Ec0.
{ injection He as<- <-;destruct finish as[F|(n&F&_)];discriminate. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog,dec_clock s1))as[res' s']eqn:Ep.
destruct(bad_fun_return res')eqn:Eb;injection He as<- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca&pc0&Hci&Hl0). rewrite Hpc in Hl0. injection Hl0 as<-.
set(t1' :=labSem.set_clock(labSem.clock t1 - 1)t1).
assert(Hs1:state_rel(dec_clock s1)t1')by exact(state_rel_dec_clock _ _ Hs).
assert(Hev1:EVERY(fun k=>IS_SOME(loc_to_pc start k(labSem.code t1'))) ([] ++ [] ++ [0]))by(cbn[EVERY app];change(labSem.code t1')with(labSem.code t1);rewrite Hpc;reflexivity).
assert(Hto:res'<>Some TimeOut)by(intros ->;destruct finish as[F|(n&F&_)];discriminate).
destruct(Yhx5 _ _ _ table El)as(P&HP&price&_).
destruct(price true res' s' start(stack_alloc.next_lab prog 2) [] []t1' Ep Hr Hto Hs1 Hca Hci Hev1)as(b&X&t2&Ch&bound&Hp). cbn[fst snd]in bound,Hp.
unfold Yhx4 in side. rewrite HP in side. apply Bool.andb_true_iff in side as[halt_ok return_ok].
assert(Ht1' :forall K,labSem.set_clock(labSem.clock t1' +K)t1' =labSem.set_clock(labSem.clock t1 - 1+K)t1)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Ep)as C. change(clock s'<=clock s1-1)in C.
unfold spent in bound. change(clock(dec_clock s1))with(clock s1-1)in bound.
destruct finish as[halt|(n& -> & -> &Hh)].
{ unfold wpost in Hp;rewrite halt in Hp. destruct Hp as[(ck&exec&weigh)trace].
exists(labSem.clock t1-1+ck),t2. rewrite<-Ht1'. split; [exact exec|]. split; [exact trace|].
assert(top: (b<=Z.of_N B+Z.of_N R)%Z).
{ destruct res' as[[]|];cbn[halt_view]in halt;try discriminate halt;cbn[charge]in Ch;rewrite Ch in halt_ok;apply Z.leb_le;exact halt_ok. }
clear - bound weigh top C Ec0. nia. }
destruct Hp as(Hev&_&_&_&_&_&Hpre&HA&HB).
destruct(evaluate_mono _ _ _ _ He0)as[_ Hsub].
assert(Hck:clock(set_clock(clock s' +1)s') <>0)by(cbn;lia).
destruct(Hh(set_clock(clock s' +1)s') (conj Hsub Hck))as(tt&Ett&Hfft&Ctt).
rewrite evaluate_eqn in Ett. cbn[evaluate_body find_code]in Ett.
cbn[code set_clock]in Ett.
destruct(lookup n(code s'))as[prog'|]eqn:El'; [|discriminate Ett].
replace(negb(bool_decide(@NONE(stackLang.prog a* (N*N)) =NONE)))with false in Ett
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
cbn[clock set_clock]in Ett.
replace(clock s' +1=? 0)with false in Ett by(symmetry;apply N.eqb_neq;lia).
rewrite fix_clock_evaluate in Ett.
change(dec_clock(set_clock(clock s' +1)s'))with(set_clock(clock s' +1 - 1)s')in Ett.
replace(clock s' +1 - 1)with(clock s')in Ett by lia. rewrite sset_clock_same in Ett.
destruct(evaluate(prog',s'))as[r'' s'']eqn:Ep'.
destruct(bad_fun_return r'')eqn:Eb'; [discriminate Ett|]. injection Ett as -> ->.
assert(Hsome:IS_SOME(lookup n(code s')))by(rewrite El';reflexivity).
pose proof(HA n Hsome)as Hsome2.
destruct(loc_to_pc n 0(labSem.code t2))as[w2|]eqn:Ew2; [|discriminate Hsome2].
destruct(HB w2 eq_refl)as[->Hs2].
destruct(sr_code _ _ _ _ Hs2 El')as(Hca' &pc0' &Hci' &Hl0'). rewrite Ew2 in Hl0'. injection Hl0' as<-.
assert(Hne0:SOME(Halt(Word(n2w 0:word a))) <>SOME Error)by discriminate.
assert(Hev2:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t2))) ([] ++ [] ++ [0]))by(cbn[EVERY app];rewrite Ew2;reflexivity).
assert(tab' :Yhvv W(Z.of_N R) (YhuD d)s')by(eapply Yhwx;[exact Ep|exact table]).
destruct(Yhx5 _ _ _ tab' El')as(Q&HQ&_&price').
destruct(price' true _ tt n(stack_alloc.next_lab prog' 2) [] []t2 Ep' Hne0 ltac:(discriminate)Hs2 Hca' Hci' Hev2)as(h&Y&t3&Dh&bound' &Hp'). cbn[fst snd]in bound',Hp'. cbn[charge]in Ch,Dh.
rewrite Ch in return_ok. destruct(Yhuq _ _ _ HQ)as[G M].
pose proof(proj1(List.forallb_forall _ _)return_ok _ M)as top. cbn[fst snd]in top.
rewrite Dh in top. apply Z.leb_le in top. unfold spent in bound'.
change(clock tt=clock s'+1-1)in Ctt.
assert(same:clock tt=clock s')by lia. rewrite same,Z.sub_diag,Z.mul_0_r,Z.add_0_r in bound'.
cbn[wpost halt_view halt_word_view]in Hp'. destruct Hp' as[stop Hf'].
destruct(YhvQ _ _ _ _ _ _ _ Hev stop)as(ck&exec&weigh).
replace(bool_decide((n2w 0:word a)=n2w 0))with true in exec by(symmetry;apply bool_decide_spec;reflexivity).
exists(labSem.clock t1-1+ck),t3. rewrite<-Ht1'. split; [exact exec|]. split; [rewrite Hf';exact Hfft|].
clear - bound bound' weigh top C Ec0. nia.
Qed.
 
Theorem Yhx7 ds B start s1 r s2 t1 out:YhwT W(Z.of_N R)d ds=true ->Yhx4 R d start B=true ->code s1=fromAList ds -> (forall i,FST(SND(compile_oracle s1 i))=[]) ->evaluate(Call None(inl start)None,s1)=(r,s2) ->state_rel s1 t1 ->loc_to_pc start 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\
(forall u:stackSem.state a c ffi_t,subspt(code s1) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u/\ clock v=clock u-1)) ->exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2/\ YIg(Ypf W) (labSem.set_clock ticks t1) <=R*(clock s1-clock s2)+B.
Proof.
intros checked side code_ok empty. apply Yhx6; [split; [|exact empty]|exact side].
rewrite code_ok. exact(YhwV _ _ _ _ checked).
Qed.
End WeightedEntry.
 
End QcJ5.
Module QcJ6.
Import Base.
Import alist sptree.
Import ZArith.
Import QcIM QcIN QcIP QcIn QcIw QcJ5 QcIo.
Open Scope Z_scope.
 
Definition guest_wdata:table_data:=mk_data[
(0%N,body(Some(-1070009)) (Some(-27691)) (Some(-3364)),None);
(1%N,body None None(Some 4),None);
(2%N,body None None(Some 4),None);
(4%N,body(Some 8)None(Some 11),None);
(5%N,body None(Some 9)None,None);
(6%N,body(Some 16)None None,None);
(64%N,body(Some(-1068314)) (Some(-25996)) (Some(-1669)),None);
(65%N,body(Some(-1066632)) (Some(-24314)) (Some 13),None);
(66%N,body None(Some(-7496)) (Some 12),None);
(67%N,body(Some 24)None None,None);
(68%N,body(Some(-7510)) (Some(-13106)) (Some 7),None);
(69%N,body(Some 5)None None,None);
(70%N,body(Some 7)None None,None);
(71%N,body(Some(-7517)) (Some(-13111)) (Some 7),None);
(72%N,body(Some 5)None None,None);
(73%N,body(Some 7)None None,None);
(74%N,body(Some(-7518)) (Some(-13111)) (Some 7),None);
(75%N,body(Some 5)None None,None);
(76%N,body(Some 7)None None,None);
(77%N,body(Some(-15085))None None,None);
(78%N,body(Some(-15086))None None,None);
(79%N,body(Some(-5648))None None,None);
(80%N,body(Some(-5653))None None,None);
(81%N,body(Some 14)None None,None);
(82%N,body(Some 30)None None,None);
(83%N,body(Some 14)None None,None);
(84%N,body(Some 38)None None,None);
(85%N,body(Some(-3731))None None,None);
(86%N,body(Some 12)None None,None);
(87%N,body(Some(-7464))None(Some 15),None);
(88%N,body(Some 12)None None,None);
(89%N,body(Some(-5583))None(Some 7),None);
(90%N,body(Some(-22561)) (Some(-15002)) (Some 7),None);
(91%N,body(Some(-5657))None(Some(-3762)),None);
(92%N,body(Some(-1885))None None,None);
(93%N,body(Some(-1885))None None,None);
(94%N,body(Some(-5648)) (Some(-13115)) (Some 7),None);
(95%N,body(Some(-9390)) (Some(-16855)) (Some 13),None);
(96%N,body(Some(-9391)) (Some(-16855)) (Some 13),None);
(97%N,body(Some(-5654))None None,None);
(98%N,body(Some(-3761)) (Some(-18726)) (Some 7),None);
(99%N,body(Some 4)None None,None);
(100%N,body(Some 1)None None,None);
(101%N,body(Some(-1881))None None,None);
(102%N,body(Some(-1880))None None,None);
(103%N,body(Some(-1884))None None,None);
(104%N,body(Some(-1878))None(Some 7),None);
(105%N,body(Some(-1876))None None,Some(body(Some(-1876))None None));
(106%N,body(Some(-3769))None None,None);
(107%N,body(Some(-5643))None None,None);
(108%N,body(Some(-3769))None None,None);
(109%N,body(Some(-5643))None None,None);
(110%N,body(Some(-9380))None(Some 21),None);
(111%N,body(Some 5)None None,None);
(112%N,body(Some 5)None None,Some(body(Some 5)None None));
(113%N,body(Some 5)None None,Some(body(Some 5)None None));
(114%N,body(Some 5)None None,None);
(115%N,body(Some 28)None None,None);
(116%N,body(Some 27)None None,Some(body(Some 27)None None));
(117%N,body(Some 31)None None,Some(body(Some 31)None None));
(118%N,body(Some 35)None None,Some(body(Some 35)None None));
(119%N,body(Some 61)None None,None);
(120%N,body(Some(-5558))None(Some 7),None);
(121%N,body(Some(-58571))None(Some 22),None);
(122%N,body(Some(-18817))None None,None);
(123%N,body(Some(-5653))None None,None);
(124%N,body(Some 49)None None,None);
(125%N,body(Some 18)None None,Some(body(Some 18)None None));
(126%N,body(Some(-5651))None None,None);
(127%N,body(Some(-7524))None(Some 7),None);
(128%N,body(Some(-31868))None(Some 34),Some(body(Some(-31871))None(Some 31)));
(129%N,body(Some(-1861)) (Some(-33756)) (Some 7),None);
(130%N,body(Some(-5603)) (Some(-37496)) (Some 13),None);
(131%N,body(Some(-5601)) (Some(-37496)) (Some 13),Some(body(Some(-5604)) (Some(-37499)) (Some 10)));
(132%N,body(Some(-3735))None None,None);
(133%N,body(Some(-1869)) (Some(-59940)) (Some 7),None);
(134%N,body(Some(-1869)) (Some(-59940)) (Some 7),None);
(135%N,body(Some(-1869)) (Some(-48731)) (Some 7),None);
(136%N,body(Some(-1869)) (Some(-50566)) (Some 7),None);
(137%N,body(Some(-22611))None None,Some(body(Some(-22611))None None));
(138%N,body(Some(-28236))None(Some 7),None);
(139%N,body(Some(-31977))None(Some 13),None);
(140%N,body(Some(-37597))None(Some 37),None);
(141%N,body(Some(-1876))None None,None);
(142%N,body(Some(-1876))None None,None);
(143%N,body(Some(-3756))None(Some 7),None);
(144%N,body(Some(-1875))None(Some 7),None);
(145%N,body(Some(-1878))None(Some 7),None);
(146%N,body(Some(-15071))None(Some 7),Some(body(Some(-15074))None(Some(-7522))));
(147%N,body(Some(-16697))None(Some 7),None);
(148%N,body(Some(-41367))None(Some 18),None);
(149%N,body(Some(-22500)) (Some(-16846)) (Some 14),None);
(150%N,body(Some 45)None None,None);
(151%N,body(Some 4581)None(Some 7),None);
(152%N,body(Some(-5648))None(Some 7),None);
(153%N,body(Some(-71581))None(Some 21),None);
(154%N,body(Some 7475)None(Some 7),None);
(155%N,body(Some(-33566)) (Some(-16846)) (Some 14),None);
(156%N,body(Some(-5538))None(Some 7),None);
(157%N,body(Some(-18709))None(Some 7),None);
(158%N,body(Some(-88324))None(Some 24),None);
(159%N,body None(Some(-1875))None,None);
(160%N,body(Some(-15076)) (Some(-13145)) (Some 7),None);
(161%N,body(Some(-5645)) (Some(-7493)) (Some 7),None);
(162%N,body(Some(-13157)) (Some(-11232)) (Some 14),None);
(163%N,body(Some(-5645)) (Some(-7493)) (Some 7),None);
(164%N,body(Some(-5644)) (Some(-16868)) (Some 7),None);
(165%N,body(Some(-16868)) (Some(-24343)) (Some 15),None);
(166%N,body(Some(-13156)) (Some(-11232)) (Some 14),None);
(167%N,body(Some(-5647)) (Some(-18730)) (Some 7),None);
(168%N,body(Some(-1877)) (Some(-26309)) (Some 7),None);
(169%N,body(Some(-26300)) (Some(-22469)) (Some 15),None);
(170%N,body(Some(-18843)) (Some(-7495)) (Some 7),None);
(171%N,body(Some(-18838)) (Some(-13147)) (Some 7),None);
(172%N,body(Some(-5656))None None,None);
(173%N,body(Some(-5656))None None,None);
(174%N,body(Some(-1877))None(Some 7),None);
(175%N,body(Some(-1878))None(Some 7),None);
(176%N,body(Some(-3762))None(Some 7),None);
(177%N,body(Some(-1877))None(Some 7),None);
(178%N,body(Some(-3761))None(Some(-1877)),None);
(179%N,body(Some(-7531))None(Some 7),None);
(180%N,body(Some(-3764))None(Some(-1879)),None);
(181%N,body(Some(-1878))None(Some 7),None);
(182%N,body(Some(-48749)) (Some(-16841)) (Some 17),None);
(183%N,body(Some(-48781)) (Some(-16846)) (Some 17),None);
(184%N,body(Some(-5656))None None,None);
(185%N,body(Some(-5653))None None,None);
(186%N,body(Some(-11275))None(Some 15),None);
(187%N,body(Some(-11276))None(Some 15),None);
(188%N,body(Some(-1872)) (Some(-26224)) (Some 7),None);
(189%N,body(Some(-24410)) (Some(-29960)) (Some 16),None);
(190%N,body(Some(-5597)) (Some(-29960)) (Some 15),None);
(191%N,body(Some(-90208)) (Some(-16832)) (Some 25),None);
(192%N,body(Some(-24411)) (Some(-44969)) (Some 20),None);
(193%N,body(Some(-11270))None(Some 19),None);
(194%N,body(Some(-5646))None(Some 7),None);
(195%N,body(Some 2)None None,None);
(196%N,body(Some 2)None None,None);
(197%N,body(Some(-1878))None None,None);
(198%N,body(Some(-16894)) (Some(-16834)) (Some 23),None);
(199%N,body(Some(-120304)) (Some(-16839)) (Some 20),None);
(200%N,body(Some(-120336)) (Some(-16844)) (Some 20),None);
(201%N,body(Some 2)None None,None);
(202%N,body(Some(-7446))None(Some 13),None);
(203%N,body(Some(-14982))None(Some 21),None);
(204%N,body(Some(-7496))None(Some 17),None);
(205%N,body(Some(-11226))None(Some 26),Some(body(Some(-11229))None(Some 23)));
(206%N,body(Some(-2386))None(Some 7),None);
(207%N,body(Some(-2811))None(Some(-4709)),None);
(208%N,body(Some(-5630))None(Some 7),None);
(209%N,body(Some(-7507))None(Some(-1870)),None);
(210%N,body(Some(-7487))None(Some 21),None);
(211%N,body(Some(-1869))None(Some 7),None);
(212%N,body(Some(-14966))None(Some 25),None);
(213%N,body(Some(-9364))None(Some(-1856)),None);
(214%N,body(Some(-7506))None(Some(-1869)),None);
(215%N,body(Some(-3741)) (Some(-52438)) (Some(-1865)),None);
(216%N,body(Some(-3741)) (Some(-50603)) (Some(-1865)),None);
(217%N,body(Some(-5630)) (Some(-61797)) (Some 7),None);
(218%N,body(Some(-7502)) (Some(-63669)) (Some(-1865)),None);
(219%N,body(Some(-9359))None(Some(-1851)),None);
(220%N,body(Some 28)None None,None);
(221%N,body(Some 20)None None,None);
(222%N,body(Some(-3761))None None,None);
(223%N,body(Some(-7496))None(Some 23),None);
(224%N,body(Some(-11201))None(Some 34),None);
(225%N,body(Some(-7494))None(Some 25),None);
(226%N,body(Some(-41319))None(Some 26),None);
(227%N,body(Some(-75125)) (Some(-97572)) (Some 42),None);
(228%N,body(Some(-7493))None(Some 23),None);
(229%N,body(Some(-34160))None(Some 21),None);
(230%N,body(Some(-7462))None(Some 7),None);
(231%N,body(Some(-7488)) (Some(-61888)) (Some 28),None);
(232%N,body(Some(-129635)) (Some(-20587)) (Some 15),None);
(233%N,body(Some(-3763)) (Some(-24335)) (Some 7),None);
(234%N,body(Some(-1875)) (Some(-20615)) (Some 7),None);
(235%N,body(Some(-45132)) (Some(-48783)) (Some 18),None);
(236%N,body(Some(-26294))None(Some 23),None);
(237%N,body(Some(-78954)) (Some(-20587)) (Some 16),None);
(238%N,body(Some(-112736)) (Some(-24323)) (Some 16),None);
(239%N,body(Some(-176606)) (Some(-24312)) (Some 16),None);
(240%N,body(Some(-122192)) (Some(-20585)) (Some 16),None);
(241%N,body(Some(-48903)) (Some(-16838)) (Some 20),None);
(242%N,body(Some(-39539)) (Some(-28085)) (Some 7),None);
(243%N,body(Some(-139044)) (Some(-24313)) (Some 17),None);
(244%N,body(Some(-37656))None(Some 18),None);
(245%N,body None(Some(-1875))None,None);
(246%N,body(Some(-1877))None(Some 6),None);
(247%N,body(Some(-22480))None(Some 14),None);
(248%N,body(Some(-3762)) (Some(-13155)) (Some 7),None);
(249%N,body(Some(-346896)) (Some(-16896)) (Some 13),None);
(250%N,body(Some(-1878)) (Some(-16930)) (Some 7),None);
(251%N,body(Some(-1876)) (Some(-11266)) (Some 7),None);
(252%N,body(Some(-16931)) (Some(-16855)) (Some 14),None);
(253%N,body(Some(-50357)) (Some(-7497)) (Some 7),None);
(254%N,body(Some(-129589)) (Some(-7495)) (Some 7),None);
(255%N,body(Some(-11268)) (Some(-14998)) (Some 17),None);
(256%N,body(Some(-309304)) (Some(-7496)) (Some 7),Some(body(Some(-309307)) (Some(-7499)) (Some(-1871))));
(257%N,body(Some(-235102)) (Some(-20587)) (Some 15),None);
(258%N,body(Some(-78915)) (Some(-52520)) (Some 15),None);
(259%N,body(Some(-1235131)) (Some(-20585)) (Some 17),None);
(260%N,body(Some(-255813)) (Some(-20587)) (Some 15),None);
(261%N,body(Some(-195583)) (Some(-20587)) (Some 15),None);
(262%N,body(Some(-197465)) (Some(-20587)) (Some 15),None);
(263%N,body(Some(-214412)) (Some(-20587)) (Some 15),None);
(264%N,body(Some(-154182)) (Some(-20587)) (Some 15),None);
(265%N,body(Some(-140859)) (Some(-20574)) (Some 18),None);
(266%N,body(Some(-867678)) (Some(-20587)) (Some 15),None);
(267%N,body(Some(-2313223)) (Some(-20587)) (Some 15),None);
(268%N,body(Some(-30020))None(Some 19),None);
(269%N,body(Some(-20695)) (Some(-11227)) (Some 18),None);
(270%N,body(Some(-33864)) (Some(-14962)) (Some 16),None);
(271%N,body(Some(-47030)) (Some(-14968)) (Some 13),None);
(272%N,body(Some(-16928)) (Some(-11227)) (Some 18),None);
(273%N,body(Some(-13155)) (Some(-11229)) (Some 17),None);
(274%N,body(Some(-738699)) (Some(-14973)) (Some 13),None);
(275%N,body(Some(-71344)) (Some(-20577)) (Some 18),None);
(276%N,body(Some(-311487)) (Some(-16843)) (Some 16),None);
(277%N,body(Some(-414784)) (Some(-24323)) (Some 15),None);
(278%N,body(Some(-37584)) (Some(-3755)) (Some 7),None);
(279%N,body(Some(-41091)) (Some(-72982)) (Some 17),None);
(280%N,body(Some(-44829)) (Some(-76718)) (Some 17),None);
(281%N,body(Some(-1871)) (Some(-84216)) (Some 7),None);
(282%N,body(Some(-15010)) (Some(-20588)) (Some 18),None);
(283%N,body(Some(-24391)) (Some(-22497)) (Some 20),None);
(284%N,body(Some(-1875)) (Some(-20615)) (Some 7),None);
(285%N,body(Some(-643991)) (Some(-3754)) (Some 7),None);
(286%N,body None(Some(-1875))None,None);
(287%N,body(Some(-240400)) (Some(-16846)) (Some 14),None);
(288%N,body(Some(-11316))None None,None);
(289%N,body(Some(-33828)) (Some(-7495)) (Some 7),None);
(290%N,body(Some(-9419))None None,None);
(291%N,body(Some(-11273))None(Some 19),None);
(292%N,body(Some(-48906)) (Some(-16839)) (Some 19),None);
(293%N,body(Some(-63797)) (Some(-26230)) (Some 7),None);
(294%N,body(Some(-16899))None(Some 13),None);
(295%N,body(Some(-11238)) (Some(-16842)) (Some 16),None);
(296%N,body(Some(-11223)) (Some(-16836)) (Some 19),Some(body(Some(-11226)) (Some(-16839)) (Some 16)));
(297%N,body(Some(-11227)) (Some(-16838)) (Some 18),Some(body(Some(-11230)) (Some(-16841)) (Some 15)));
(298%N,body(Some(-30082)) (Some(-16846)) (Some 14),None);
(299%N,body(Some 11)None None,None);
(300%N,body(Some(-13137)) (Some(-11211)) (Some 24),None);
(301%N,body(Some(-20657)) (Some(-14961)) (Some 23),None);
(302%N,body(Some(-5636)) (Some(-22450)) (Some 7),None);
(303%N,body(Some(-9379)) (Some(-26185)) (Some 14),None);
(304%N,body(Some(-20599)) (Some(-33658)) (Some 16),None);
(305%N,body(Some(-11264)) (Some(-41299)) (Some 22),None);
(306%N,body(Some(-5644)) (Some(-11256)) (Some 7),Some(body(Some(-5647)) (Some(-11259)) (Some(-5635))));
(307%N,body(Some(-24465)) (Some(-30077)) (Some 21),None);
(308%N,body(Some(-11243)) (Some(-16840)) (Some 17),Some(body(Some(-11246)) (Some(-16843)) (Some 14)));
(309%N,body(Some(-30023)) (Some(-35620)) (Some 14),None);
(310%N,body(Some(-30080)) (Some(-20614)) (Some 7),None);
(311%N,body(Some(-50683)) (Some(-28088)) (Some 16),None);
(312%N,body(Some(-41338)) (Some(-20569)) (Some 21),None);
(313%N,body(Some(-13131)) (Some(-43070)) (Some 7),None);
(314%N,body(Some(-45100)) (Some(-20566)) (Some 24),None);
(315%N,body(Some(-5640)) (Some(-13121)) (Some 7),None);
(316%N,body(Some(-18842)) (Some(-15032)) (Some 7),None);
(317%N,body(Some(-1878)) (Some(-15035)) (Some 7),None);
(318%N,body(Some(-11292)) (Some(-13132)) (Some 7),None);
(319%N,body(Some(-22510)) (Some(-20603)) (Some 17),None);
(320%N,body(Some(-50733)) (Some(-24349)) (Some 16),None);
(321%N,body(Some(-3754)) (Some(-18717)) (Some 7),None);
(322%N,body(Some(-50705)) (Some(-20652)) (Some 7),None);
(323%N,body(Some(-1882))None None,None);
(324%N,body(Some(-31895)) (Some(-20593)) (Some 14),None);
(325%N,body(Some(-1877)) (Some(-11268)) (Some 7),None);
(326%N,body(Some(-13186))None(Some(-5648)),None);
(327%N,body(Some(-1878)) (Some(-15040)) (Some 7),None);
(328%N,body(Some(-1878)) (Some(-11269)) (Some 7),None);
(329%N,body(Some(-1876)) (Some(-15040)) (Some 7),None);
(330%N,body(Some(-1878)) (Some(-18778)) (Some 7),None);
(331%N,body(Some(-20706)) (Some(-26288)) (Some 7),None);
(332%N,body(Some(-52574)) (Some(-24319)) (Some 16),None);
(333%N,body(Some(-140932)) (Some(-14958)) (Some 26),None);
(334%N,body(Some(-71058))None(Some 26),None);
(335%N,body(Some(-20695)) (Some(-11227)) (Some 18),None);
(336%N,body(Some(-47057)) (Some(-14967)) (Some 13),None);
(337%N,body(Some(-33860)) (Some(-14959)) (Some 17),None);
(338%N,body(Some(-13155)) (Some(-11229)) (Some 17),None);
(339%N,body(Some(-16928)) (Some(-11227)) (Some 18),None);
(340%N,body(Some(-15041)) (Some(-11229)) (Some 17),None);
(341%N,body(Some(-13155)) (Some(-11229)) (Some 17),None);
(342%N,body(Some(-46947)) (Some(-26208)) (Some 15),None);
(343%N,body(Some(-46952)) (Some(-26208)) (Some 15),None);
(344%N,body(Some(-46947)) (Some(-26208)) (Some 15),None);
(345%N,body(Some(-498411)) (Some(-3755)) (Some 7),None);
(346%N,body(Some(-502155)) (Some(-7493)) (Some 13),None);
(347%N,body(Some 2)None None,None);
(348%N,body(Some 6)None None,None);
(349%N,body(Some 2)None None,None);
(350%N,body(Some 6)None None,None);
(351%N,body(Some 4)None None,None);
(352%N,body(Some 6)None None,None);
(353%N,body(Some 6)None None,None);
(354%N,body(Some(-1882))None None,None);
(355%N,body(Some 2)None None,None);
(356%N,body(Some 3)None None,None);
(357%N,body(Some(-71344)) (Some(-20577)) (Some 18),None);
(358%N,body(Some(-37602))None(Some 14),None);
(359%N,body(Some(-1881))None(Some(-5649)),None);
(360%N,body(Some(-5647))None(Some 7),None);
(361%N,body(Some(-22542))None(Some 18),None);
(362%N,body(Some(-13145))None(Some 24),None);
(363%N,body(Some(-135269))None(Some 19),None);
(364%N,body(Some(-5647))None(Some 7),None);
(365%N,body(Some(-22542)) (Some(-191487)) (Some 18),None);
(366%N,body(Some(-18767))None(Some 17),None);
(367%N,body(Some(-322935)) (Some(-39359)) (Some 16),None);
(368%N,body(Some(-324819)) (Some(-41243)) (Some(-1868)),None);
(369%N,body(Some(-92063))None(Some 17),None);
(370%N,body(Some(-426226)) (Some(-46833)) (Some 17),None);
(371%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None);
(372%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None);
(373%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None);
(374%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None);
(375%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None);
(376%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None);
(377%N,body(Some(-1876)) (Some(-22565)) (Some 7),None);
(378%N,body(Some(-75195)) (Some(-9359)) (Some 35),None);
(379%N,body(Some(-112669)) (Some(-20583)) (Some 16),None);
(380%N,body(Some(-129635)) (Some(-20587)) (Some 15),None);
(381%N,body(Some(-274155)) (Some(-26210)) (Some 15),None);
(382%N,body(Some(-268524)) (Some(-20581)) (Some 16),None);
(383%N,body(Some(-5654))None None,None);
(384%N,body(Some(-26279))None(Some 21),None);
(385%N,body(Some(-65810)) (Some(-33776)) (Some 14),None);
(386%N,body(Some(-479906)) (Some(-16839)) (Some 18),None);
(387%N,body(Some(-431168)) (Some(-16846)) (Some 14),None);
(388%N,body(Some(-77003)) (Some(-28136)) (Some 16),None);
(389%N,body(Some(-16900)) (Some(-31909)) (Some 15),None);
(390%N,body(Some 5)None None,None);
(391%N,body(Some(-5647)) (Some(-54350)) (Some 7),None);
(392%N,body(Some(-37646))None(Some 21),None);
(393%N,body(Some(-11224)) (Some(-16832)) (Some 21),None);
(394%N,body(Some(-14957)) (Some(-20563)) (Some 22),None);
(395%N,body(Some(-30080)) (Some(-16843)) (Some 16),None);
(396%N,body(Some(-28147)) (Some(-48702)) (Some 20),None);
(397%N,body(Some(-139008)) (Some(-20588)) (Some 14),None);
(398%N,body(Some(-144635)) (Some(-24328)) (Some 13),None);
(399%N,body(Some(-150259)) (Some(-28068)) (Some 13),None);
(400%N,body(Some(-16893)) (Some(-63818)) (Some 21),None);
(401%N,body(Some(-165272)) (Some(-31808)) (Some 14),None);
(402%N,body(Some(-11267)) (Some(-37559)) (Some 19),None);
(403%N,body(Some(-165278)) (Some(-31809)) (Some 13),None);
(404%N,body(Some(-45048)) (Some(-48701)) (Some 21),None);
(405%N,body(Some(-52561)) (Some(-52442)) (Some 13),None);
(406%N,body(Some(-45048)) (Some(-48701)) (Some 21),None);
(407%N,body(Some(-52561)) (Some(-52442)) (Some 13),None);
(408%N,body(Some(-11265)) (Some(-140831)) (Some 21),None);
(409%N,body(Some(-16898))None(Some 14),None);
(410%N,body(Some(-92060)) (Some(-90096)) (Some 15),None);
(411%N,body(Some(-16889)) (Some(-95634)) (Some 22),None);
(412%N,body(Some(-58289))None(Some 13),None);
(413%N,body(Some(-50675)) (Some(-52441)) (Some 13),None);
(414%N,body(Some(-18778)) (Some(-90012)) (Some 20),None);
(415%N,body(Some(-58186)) (Some(-56181)) (Some 14),None);
(416%N,body(Some(-1877))None(Some 7),None);
(417%N,body(Some(-50675)) (Some(-52441)) (Some 13),None);
(418%N,body(Some(-50675)) (Some(-52441)) (Some 13),None);
(419%N,body(Some(-80739)) (Some(-31869)) (Some 20),None);
(420%N,body(Some(-163342)) (Some(-52435)) (Some 19),None);
(421%N,body(Some(-16892)) (Some(-60086)) (Some 21),None);
(422%N,body(Some(-105121)) (Some(-56248)) (Some 14),None);
(423%N,body(Some(-93873)) (Some(-35605)) (Some 15),None);
(424%N,body(Some(-208385)) (Some(-63825)) (Some 14),None);
(425%N,body(Some(-28147)) (Some(-48702)) (Some 20),None);
(426%N,body(Some(-69532)) (Some(-67626)) (Some 17),None);
(427%N,body(Some(-394175)) (Some(-56173)) (Some 19),None);
(428%N,body(Some(-191454)) (Some(-56178)) (Some 18),None);
(429%N,body(Some(-187740)) (Some(-56178)) (Some 18),None);
(430%N,body(Some(-187750)) (Some(-56182)) (Some 14),None);
(431%N,body(Some(-304231)) (Some(-16840)) (Some 18),None);
(432%N,body(Some(-5647)) (Some(-59978)) (Some 7),None);
(433%N,body(Some(-52597)) (Some(-63712)) (Some 20),None);
(434%N,body(Some(-3760))None None,None);
(435%N,body(Some(-22493)) (Some(-16841)) (Some 17),None);
(436%N,body(Some(-22509)) (Some(-16846)) (Some 17),None);
(437%N,body(Some(-3755)) (Some(-18716)) (Some 7),None);
(438%N,body(Some(-168719)) (Some(-20580)) (Some 15),None);
(439%N,body(Some(-16896)) (Some(-35636)) (Some 19),None);
(440%N,body(Some(-5637)) (Some(-28108)) (Some 7),None);
(441%N,body(Some(-48793)) (Some(-39370)) (Some 19),None);
(442%N,body(Some(-48796)) (Some(-39375)) (Some 14),None);
(443%N,body(Some(-30002)) (Some(-39365)) (Some 18),None);
(444%N,body(Some(-30052)) (Some(-39370)) (Some 16),None);
(445%N,body(Some(-30011)) (Some(-39371)) (Some 16),None);
(446%N,body(Some(-20639)) (Some(-39376)) (Some 13),None);
(447%N,body(Some(-16894)) (Some(-71228)) (Some 20),None);
(448%N,body(Some(-22511)) (Some(-76848)) (Some 22),None);
(449%N,body(Some(-46932)) (Some(-86313)) (Some 21),None);
(450%N,body(Some(-65755)) (Some(-110747)) (Some 23),None);
(451%N,body(Some(-5646))None(Some 7),None);
(452%N,body(Some(-16890))None(Some 22),None);
(453%N,body(Some(-16893))None(Some 21),None);
(454%N,body(Some(-11295)) (Some(-101322)) (Some 7),None);
(455%N,body(Some(-71386)) (Some(-82498)) (Some 13),None);
(456%N,body(Some(-3767))None None,None);
(457%N,body(Some(-1878)) (Some(-24345)) (Some 7),None);
(458%N,body(Some(-26256)) (Some(-20573)) (Some 14),None);
(459%N,body(Some(-324974)) (Some(-35549)) (Some 22),None);
(460%N,body(Some(-86384)) (Some(-28147)) (Some 7),None);
(461%N,body(Some(-22554)) (Some(-22543)) (Some 7),None);
(462%N,body(Some(-1880))None None,None);
(463%N,body(Some(-1883))None None,None);
(464%N,body(Some(-1879))None(Some 7),None);
(465%N,body(Some(-5621))None(Some 13),None);
(466%N,body(Some(-22378))None(Some 23),None);
(467%N,body(Some(-18812))None(Some 14),None);
(468%N,body(Some(-1882))None None,None);
(469%N,body(Some(-3767)) (Some(-3755))None,None);
(470%N,body(Some(-3758)) (Some(-3754))None,None);
(471%N,body(Some(-1871)) (Some(-15036)) (Some 7),None);
(472%N,body(Some(-5600))None(Some 20),None);
(473%N,body(Some 7)None None,None);
(474%N,body(Some 20)None None,None);
(475%N,body(Some(-3755)) (Some(-3754))None,None);
(476%N,body(Some(-7517)) (Some(-5635)) (Some 7),None);
(477%N,body(Some(-11257)) (Some(-9372)) (Some 16),None);
(478%N,body(Some(-15027)) (Some(-11256)) (Some 7),None);
(479%N,body(Some(-14934))None(Some 13),None);
(480%N,body(Some(-7484))None(Some 25),None);
(481%N,body(Some(-13095))None(Some 21),None);
(482%N,body(Some(-1878)) (Some(-26260)) (Some 7),None);
(483%N,body(Some(-29981)) (Some(-24347)) (Some 22),None);
(484%N,body(Some(-22597))None(Some 7),None);
(485%N,body(Some(-35738)) (Some(-16844)) (Some 20),None);
(486%N,body(Some(-1880))None None,None);
(487%N,body(Some(-30084)) (Some(-16846)) (Some 14),None);
(488%N,body(Some(-30092)) (Some(-16851)) (Some 14),None);
(489%N,body(Some(-185796)) (Some(-24338)) (Some 14),None);
(490%N,body(Some 9)None None,None);
(491%N,body(Some 6)None None,None);
(492%N,body(Some(-3765)) (Some(-3753))None,None);
(493%N,body(Some(-15012))None(Some 19),None);
(494%N,body(Some(-28147)) (Some(-48702)) (Some 20),None);
(495%N,body(Some(-20639))None(Some 13),None);
(496%N,body(Some(-3764)) (Some(-54326)) (Some 7),None);
(497%N,body(Some(-41224)) (Some(-7495)) (Some 13),None);
(498%N,body(Some(-46809)) (Some(-7495)) (Some 13),None);
(499%N,body(Some(-41220)) (Some(-7495)) (Some 13),None);
(500%N,body(Some(-46854)) (Some(-7495)) (Some 13),None);
(501%N,body(Some(-43120)) (Some(-7495)) (Some 13),None);
(502%N,body(Some(-46852)) (Some(-7495)) (Some 13),None);
(503%N,body(Some(-43120)) (Some(-7495)) (Some 13),None);
(504%N,body(Some(-50617)) (Some(-7495)) (Some 13),None);
(505%N,body(Some(-50617)) (Some(-7495)) (Some 13),None);
(506%N,body(Some(-114571)) (Some(-7495)) (Some 13),None);
(507%N,body(Some(-48749)) (Some(-7495)) (Some 13),None);
(508%N,body(Some(-52530)) (Some(-7495)) (Some 13),None);
(509%N,body(Some(-54404)) (Some(-7495)) (Some 13),None);
(510%N,body(Some(-52530)) (Some(-7495)) (Some 13),None);
(511%N,body(Some(-54404)) (Some(-7495)) (Some 13),None);
(512%N,body(Some(-50637)) (Some(-7495)) (Some 13),None);
(513%N,body(Some(-43144)) (Some(-7495)) (Some 13),None);
(514%N,body(Some(-37499)) (Some(-7495)) (Some 13),None);
(515%N,body(Some(-37499)) (Some(-7495)) (Some 13),None);
(516%N,body(Some(-37499)) (Some(-7495)) (Some 13),None);
(517%N,body(Some(-30002)) (Some(-7495)) (Some 13),None);
(518%N,body(Some(-52490)) (Some(-7495)) (Some 13),None);
(519%N,body(Some(-48750)) (Some(-7495)) (Some 13),None);
(520%N,body(Some(-48750)) (Some(-7495)) (Some 13),None);
(521%N,body(Some(-50630)) (Some(-7495)) (Some 13),None);
(522%N,body(Some(-65729)) (Some(-7495)) (Some 13),None);
(523%N,body(Some(-210213)) (Some(-7495)) (Some 13),None);
(524%N,body(Some(-3726))None(Some 21),None);
(525%N,body(Some(-24392)) (Some(-7495)) (Some 13),None);
(526%N,body(Some(-33739)) (Some(-7495)) (Some 13),None);
(527%N,body(Some(-26244)) (Some(-7494)) (Some 14),None);
(528%N,body(Some(-26244)) (Some(-7494)) (Some 14),None);
(529%N,body(Some(-11241)) (Some(-7494)) (Some 14),None);
(530%N,body(Some(-78507)) (Some(-7495)) (Some 13),None);
(531%N,body(Some(-58073)) (Some(-7495)) (Some 13),None);
(532%N,body(Some(-80663)) (Some(-7495)) (Some 13),None);
(533%N,body(Some(-26244)) (Some(-7494)) (Some 14),None);
(534%N,body(Some(-80551)) (Some(-7495)) (Some 13),None);
(535%N,body(Some(-18747)) (Some(-7495)) (Some 13),None);
(536%N,body(Some(-90163)) (Some(-9377)) (Some 7),None);
(537%N,body(Some(-26265)) (Some(-7491)) (Some 16),None);
(538%N,body(Some 31)None None,None);
(539%N,body(Some(-18726)) (Some(-7491)) (Some 16),None);
(540%N,body(Some(-1874))None None,None);
(541%N,body(Some(-5645)) (Some(-9410))None,None);
(542%N,body(Some(-41287)) (Some(-7494)) (Some 14),None);
(543%N,body(Some(-33746)) (Some(-7494)) (Some 14),None);
(544%N,body(Some(-43174)) (Some(-7494)) (Some 14),None);
(545%N,body(Some(-7491)) (Some(-22451)) (Some 17),None);
(546%N,body(Some(-178221)) (Some(-7494)) (Some 14),None);
(547%N,body(Some(-56409))None(Some 13),None);
(548%N,body(Some(-69544)) (Some(-90099)) (Some 13),None);
(549%N,body(Some(-210185)) (Some(-7495)) (Some 13),None);
(550%N,body(Some(-504894)) (Some(-7494)) (Some 13),None);
(551%N,body(Some(-112479)) (Some(-7495)) (Some 13),None);
(552%N,body(Some(-127465)) (Some(-7494)) (Some 13),None);
(553%N,body(Some(-45064)) (Some(-7494)) (Some 14),None);
(554%N,body(Some(-144343)) (Some(-7495)) (Some 13),None);
(555%N,body(Some(-45063)) (Some(-7494)) (Some 14),None);
(556%N,body(Some(-45064)) (Some(-7494)) (Some 14),None);
(557%N,body(Some(-22500)) (Some(-7494)) (Some 14),None);
(558%N,body(Some(-99522)) (Some(-7495)) (Some 13),None);
(559%N,body(Some(-26243)) (Some(-7494)) (Some 14),None);
(560%N,body(Some(-74944)) (Some(-7492)) (Some 16),None);
(561%N,body(Some(-78679)) (Some(-11224)) (Some 21),None);
(562%N,body(Some(-26244)) (Some(-7494)) (Some 14),None);
(563%N,body(Some(-78680)) (Some(-11225)) (Some 20),None);
(564%N,body(Some(-22499)) (Some(-7494)) (Some 14),None);
(565%N,body(Some(-71315)) (Some(-56181)) (Some 14),None);
(566%N,body(Some(-166841)) (Some(-7495)) (Some 13),None);
(567%N,body(Some(-215532)) (Some(-7495)) (Some 13),None);
(568%N,body(Some(-26244)) (Some(-7494)) (Some 14),None);
(569%N,body(Some(-89975)) (Some(-7495)) (Some 13),None);
(570%N,body(Some(-153740)) (Some(-7495)) (Some 13),None);
(571%N,body(Some(-78810)) (Some(-7494)) (Some 14),None);
(572%N,body(Some 7)None None,None);
(573%N,body(Some(-26248)) (Some(-7494)) (Some 14),None);
(574%N,body(Some(-39392)) (Some(-7495)) (Some 13),None);
(575%N,body(Some(-74829)) (Some(-7494)) (Some 14),None);
(576%N,body(Some(-46897)) (Some(-7495)) (Some 13),None);
(577%N,body(Some(-48812)) (Some(-7494)) (Some 14),None);
(578%N,body(Some(-29991)) (Some(-7494)) (Some 14),None);
(579%N,body(Some(-29991)) (Some(-7494)) (Some 14),None);
(580%N,body(Some(-29991)) (Some(-7494)) (Some 14),None);
(581%N,body(Some(-29991)) (Some(-7494)) (Some 14),None);
(582%N,body(Some(-45070)) (Some(-7494)) (Some 14),None);
(583%N,body(Some(-29991)) (Some(-7494)) (Some 14),None);
(584%N,body(Some(-221538)) (Some(-20587)) (Some 14),None);
(585%N,body(Some(-7496)) (Some(-26235)) (Some 24),None);
(586%N,body(Some(-50552)) (Some(-7494)) (Some 14),None);
(587%N,body None(Some(-7494)) (Some 14),None);
(588%N,body(Some(-699984)) (Some(-7493)) (Some 14),None);
(589%N,body(Some(-7506))None(Some 15),None);
(590%N,body(Some(-7529)) (Some(-73160)) (Some 7),None);
(591%N,body(Some(-82567)) (Some(-59920)) (Some 15),None);
(592%N,body(Some(-76961)) (Some(-56176)) (Some 17),None);
(593%N,body(Some(-148174)) (Some(-20568)) (Some 26),None);
(594%N,body(Some(-67576)) (Some(-58060)) (Some 7),None);
(595%N,body(Some(-13122)) (Some(-16888)) (Some 7),None);
(596%N,body(Some(-219608)) (Some(-28071)) (Some 21),None);
(597%N,body(Some(-7477))None(Some 15),None);
(598%N,body(Some(-7527)) (Some(-41288)) (Some 7),None);
(599%N,body(Some(-15032)) (Some(-45024)) (Some 16),None);
(600%N,body(Some(-3760)) (Some(-59967)) (Some 7),None);
(601%N,body(Some(-69382)) (Some(-13116)) (Some 7),None);
(602%N,body(Some(-5650)) (Some(-30039)) (Some 7),None);
(603%N,body(Some(-253375)) (Some(-7516)) (Some 7),None);
(604%N,body(Some 18)None None,None);
(605%N,body(Some(-75082)) (Some(-26185)) (Some 7),None);
(606%N,body(Some(-262797)) (Some(-3754)) (Some 7),None);
(607%N,body(Some(-368079)) (Some(-5637)) (Some 7),None);
(608%N,body(Some(-527471)) (Some(-67563)) (Some 15),None);
(609%N,body(Some 23)None None,None);
(610%N,body(Some(-22498)) (Some(-37407)) (Some 15),None);
(611%N,body(Some(-18777))None(Some 18),None);
(612%N,body(Some(-37511)) (Some(-20549)) (Some 37),None);
(613%N,body(Some(-1862)) (Some(-22492)) (Some 7),None);
(614%N,body(Some(-169018)) (Some(-20584)) (Some 17),None);
(615%N,body(Some(-270602)) (Some(-20582)) (Some 19),None);
(616%N,body(Some(-91943)) (Some(-3753)) (Some 7),None);
(617%N,body(Some(-420364)) (Some(-7493)) (Some 14),None);
(618%N,body(Some(-504765)) (Some(-7493)) (Some 14),None);
(619%N,body(Some(-22465)) (Some(-20580)) (Some 40),None);
(620%N,body(Some(-22547))None(Some 18),None);
(621%N,body(Some(-459503)) (Some(-7494)) (Some 14),None);
(622%N,body(Some(-442493)) (Some(-7494)) (Some 14),None);
(623%N,body(Some(-389807)) (Some(-7494)) (Some 14),None);
(624%N,body(Some(-389812)) (Some(-7494)) (Some 14),None);
(625%N,body(Some(-95762)) (Some(-16843)) (Some 17),None);
(626%N,body(Some(-1875)) (Some(-20614)) (Some 7),None);
(627%N,body(Some(-1881))None None,None);
(628%N,body(Some(-1882))None None,None);
(629%N,body(Some(-1881))None None,None);
(630%N,body(Some(-11219))None(Some 7),None);
(631%N,body(Some(-82614))None(Some 7),None);
(632%N,body(Some(-1875)) (Some(-20614)) (Some 7),None);
(633%N,body(Some 44)None None,None);
(634%N,body(Some(-52701))None(Some 27),None);
(635%N,body(Some(-11314))None None,None);
(636%N,body(Some(-5656))None None,None);
(637%N,body(Some(-11312))None None,None);
(638%N,body(Some(-7521))None(Some 7),None);
(639%N,body(Some(-24422))None(Some 21),None);
(640%N,body(Some(-5650))None(Some 7),None);
(641%N,body(Some(-63886)) (Some(-20573)) (Some 21),None);
(642%N,body(Some(-7440))None(Some 14),None);
(643%N,body(Some(-14980))None(Some 22),None);
(644%N,body(Some(-11215))None(Some 32),Some(body(Some(-11218))None(Some 29)));
(645%N,body(Some(-23021))None(Some 7),None);
(646%N,body(Some(-23449))None(Some 7),None);
(647%N,body(Some(-9359))None(Some(-1851)),None);
(648%N,body(Some 28)None None,None);
(649%N,body(Some 20)None None,None);
(650%N,body(Some(-7495))None(Some 24),None);
(651%N,body(Some(-11199))None(Some 35),None);
(652%N,body(Some(-78891))None(Some 43),None);
(653%N,body(Some(-7492))None(Some 24),None);
(654%N,body(Some(-137103))None(Some 22),None);
(655%N,body(Some(-7481)) (Some(-285163)) (Some 35),None);
(656%N,body(Some(-20623)) (Some(-7486)) (Some 22),None);
(657%N,body(Some(-1875)) (Some(-20614)) (Some 7),None);
(658%N,body(Some(-14916))None(Some 14),None);
(659%N,body(Some(-14980))None(Some 22),None);
(660%N,body(Some(-7495))None(Some 18),None);
(661%N,body(Some(-8776))None(Some 2461),Some(body(Some(-8779))None(Some 2458)));
(662%N,body(Some(-10638))None(Some 599),None);
(663%N,body(Some(-10658))None(Some 579),None);
(664%N,body(Some(-23732))None(Some 38),None);
(665%N,body(Some(-31989))None(Some 28),None);
(666%N,body(Some(-87314))None(Some 634),None);
(667%N,body(Some(-5649))None(Some 7),None);
(668%N,body(Some(-52615)) (Some(-20583)) (Some 17),None);
(669%N,body(Some(-52617)) (Some(-20585)) (Some 16),None);
(670%N,body(Some(-14384)) (Some(-31861)) (Some 7),None);
(671%N,body(Some(-21895)) (Some(-26205)) (Some 7),None);
(672%N,body(Some(-5647))None(Some 7),None);
(673%N,body(Some(-5647))None(Some 7),None);
(674%N,body(Some(-5648))None(Some 7),None);
(675%N,body(Some(-5647))None(Some 7),None);
(676%N,body(Some(-7536))None None,None);
(677%N,body(Some(-7530))None None,None);
(678%N,body(Some(-18825))None(Some 17),None);
(679%N,body(Some(-18795))None(Some 18),None);
(680%N,body(Some(-67639))None(Some 18),None);
(681%N,body(Some(-9419))None None,None);
(682%N,body(Some(-456622)) (Some(-20573)) (Some 19),None);
(683%N,body(Some(-31975)) (Some(-50667)) (Some 23),None);
(684%N,body(Some(-176628)) (Some(-20570)) (Some 29),None);
(685%N,body(Some(-191414)) (Some(-20556)) (Some 22),None);
(686%N,body(Some(-24479))None(Some 18),None);
(687%N,body(Some(-18796))None(Some 18),None);
(688%N,body(Some(-5648))None(Some 7),None);
(689%N,body(Some(-5649))None(Some 7),None);
(690%N,body(Some(-5643))None(Some 7),None);
(691%N,body(Some(-214196)) (Some(-20586)) (Some 16),None);
(692%N,body(Some(-28182)) (Some(-52502)) (Some 21),None);
(693%N,body(Some(-889987)) (Some(-20584)) (Some 18),None);
(694%N,body(Some(-56365)) (Some(-24348)) (Some 17),None);
(695%N,body(Some(-46979))None(Some 18),None);
(696%N,body(Some(-107017)) (Some(-200068)) (Some 18),None);
(697%N,body(Some(-26320))None(Some 26),None);
(698%N,body(Some(-82593)) (Some(-20586)) (Some 16),None);
(699%N,body(Some(-71337)) (Some(-20585)) (Some 16),None);
(700%N,body(Some(-191425)) (Some(-24352)) (Some 16),None);
(701%N,body(Some(-153931)) (Some(-7487)) (Some 21),None);
(702%N,body(Some(-142674)) (Some(-7486)) (Some 22),None);
(703%N,body(Some(-249670)) (Some(-16847)) (Some 22),None);
(704%N,body(Some(-1875)) (Some(-20612)) (Some 7),None);
(705%N,body(Some(-1878))None None,None);
(706%N,body(Some(-1872))None None,Some(body(Some(-1872))None None));
(707%N,body(Some(-3769))None None,None);
(708%N,body(Some 40)None None,None);
(709%N,body(Some 46)None None,None);
(710%N,body(Some(-9240))None(Some 14),None);
(711%N,body(Some(-5580))None(Some 14),None);
(712%N,body(Some(-7487))None(Some 20),None);
(713%N,body(Some(-11120))None(Some(-1866)),None);
(714%N,body(Some(-268939))None(Some 41),Some(body(Some(-268942))None(Some 38)));
(715%N,body(Some(-270819))None(Some(-1839)),None);
(716%N,body(Some(-270789))None(Some(-1809)),None);
(717%N,body(Some(-270819))None(Some(-1839)),None);
(718%N,body(Some 17)None None,Some(body(Some 17)None None));
(719%N,body(Some(-3749))None(Some 7),None);
(720%N,body(Some(-7490))None(Some 20),None);
(721%N,body(Some(-283910))None(Some 14),None);
(722%N,body(Some(-5600))None(Some 7),None);
(723%N,body(Some(-274560))None(Some 14),Some(body(Some(-274563))None(Some 11)));
(724%N,body(Some(-282037))None(Some 14),None);
(725%N,body(Some 245)None(Some 7),None);
(726%N,body(Some(-55953))None(Some 22),None);
(727%N,body(Some(-11274))None(Some 18),None);
(728%N,body(Some(-353070))None(Some 23),None);
(729%N,body(Some(-18826))None(Some 15),None);
(730%N,body(Some(-18827))None(Some 15),None);
(731%N,body(Some 57)None None,None);
(732%N,body(Some(-1860))None None,None);
(733%N,body(Some(-7480))None(Some 30),None);
(734%N,body(Some(-25880))None(Some 60),None);
(735%N,body(Some(-18560))None(Some 60),None);
(736%N,body(Some(-22405))None(Some 35),None);
(737%N,body(Some(-27765))None(Some(-1825)),None);
(738%N,body(Some(-11187))None(Some 35),None);
(739%N,body(Some(-871674))None(Some 68),None);
(740%N,body(Some(-580522))None(Some 41),None);
(741%N,body(Some(-22237))None(Some 41),None);
(742%N,body(Some(-545289))None(Some 47),None);
(743%N,body(Some(-1406225))None(Some 41),None);
(744%N,body(Some(-84460)) (Some(-20584)) (Some 18),None);
(745%N,body(Some(-280164))None(Some 28),None);
(746%N,body(Some(-18826))None(Some 15),None);
(747%N,body(Some(-18827))None(Some 15),None);
(748%N,body(Some(-48833))None(Some 15),None);
(749%N,body(Some(-88864))None(Some 17),None);
(750%N,body(Some(-66904))None(Some 17),None);
(751%N,body(Some(-78445))None(Some 16),None);
(752%N,body(Some(-8127175)) (Some(-20583)) (Some 17),None);
(753%N,body(Some(-112425)) (Some(-20585)) (Some 16),None);
(754%N,body(Some(-11264352)) (Some(-20585)) (Some 16),None);
(755%N,body(Some(-18826))None(Some 15),None);
(756%N,body(Some(-75149))None(Some 15),None);
(757%N,body(Some(-107019)) (Some(-20587)) (Some 15),None);
(758%N,body(Some(-24946755)) (Some(-20583)) (Some 17),None);
(759%N,body(Some(-24948640)) (Some(-22468)) (Some(-1868)),None);
(760%N,body(Some(-104757))None(Some 16),None);
(761%N,body(Some(-44079505)) (Some(-20585)) (Some 16),None);
(762%N,body(Some(-4466659))None(Some 16),None);
(763%N,body(Some(-159672)) (Some(-20586)) (Some 16),None);
(764%N,body(Some(-271918)) (Some(-24324)) (Some 15),None);
(765%N,body(Some(-317771308)) (Some(-20584)) (Some 16),None);
(766%N,body(Some 100)None None,None);
(767%N,body(Some(-3757))None None,None);
(768%N,body(Some(-18826))None(Some 15),None);
(769%N,body(Some(-14953))None(Some 24),None);
(770%N,body(Some(-3190310))None(Some 53),None);
(771%N,body(Some(-30058))None(Some 32),None);
(772%N,body(Some(-84421)) (Some(-20584)) (Some 18),None);
(773%N,body(Some(-838539))None(Some 30),None);
(774%N,body(Some(-838487))None(Some 26),Some(body(Some(-838490))None(Some 23)));
(775%N,body(Some(-16896))None(Some 16),None);
(776%N,body(Some(-1574647)) (Some(-20585)) (Some 16),None);
(777%N,body(Some(-114397)) (Some(-20586)) (Some 15),Some(body(Some(-114400)) (Some(-20589)) (Some 12)));
(778%N,body(Some(-29949))None(Some 15),None);
(779%N,body(Some(-3745))None None,None);
(780%N,body(Some(-18826))None(Some 15),None);
(781%N,body(Some(-29916))None(Some 7),None);
(782%N,body(Some(-8973783)) (Some(-20585)) (Some 16),None);
(783%N,body(Some(-31939)) (Some(-43113)) (Some 18),None);
(784%N,body(Some(-80646)) (Some(-20584)) (Some 18),None);
(785%N,body(Some(-46935)) (Some(-20585)) (Some 16),None);
(786%N,body(Some(-2114787)) (Some(-20586)) (Some 16),Some(body(Some(-2114790)) (Some(-20589)) (Some 13)));
(787%N,body(Some(-16896)) (Some(-123834)) (Some 16),None);
(788%N,body(Some(-1496671)) (Some(-20585)) (Some 16),None);
(789%N,body(Some(-110610)) (Some(-20586)) (Some 15),None);
(790%N,body(Some(-7998271)) (Some(-20585)) (Some 16),None);
(791%N,body(Some(-11470557)) (Some(-20583)) (Some 18),None);
(792%N,body(Some(-26108659)) (Some(-20574)) (Some 28),None);
(793%N,body(Some(-271852)) (Some(-20574)) (Some 28),None);
(794%N,body(Some(-9378)) (Some(-43123)) (Some 18),None);
(795%N,body(Some(-1664034))None(Some 26),None);
(796%N,body(Some(-5856067))None(Some 67),None);
(797%N,body(Some(-5595))None(Some 7),None);
(798%N,body(Some(-1697410)) (Some(-20585)) (Some 16),None);
(799%N,body(Some(-7667849)) (Some(-20571)) (Some 21),None);
(800%N,body(Some(-3665023)) (Some(-20584)) (Some 17),None);
(801%N,body(Some(-18795603)) (Some(-20585)) (Some 16),None);
(802%N,body(Some(-80767)) (Some(-20583)) (Some 19),None);
(803%N,body(Some(-6249905)) (Some(-20586)) (Some 16),None);
(804%N,body(Some(-25156121)) (Some(-20585)) (Some 16),None);
(805%N,body(Some(-1871)) (Some(-24347)) (Some 7),None);
(806%N,body(Some(-11263)) (Some(-31852)) (Some 7),None);
(807%N,body(Some(-26287))None(Some 17),None);
(808%N,body(Some(-318548224)) (Some(-20584)) (Some 18),None);
(809%N,body(Some(-5617)) (Some(-24351)) (Some 14),None);
(810%N,body(Some(-56274)) (Some(-20586)) (Some 16),None);
(811%N,body(Some(-67517)) (Some(-20585)) (Some 17),None);
(812%N,body(Some(-56274)) (Some(-20586)) (Some 16),None);
(813%N,body(Some(-67517)) (Some(-20585)) (Some 17),None);
(814%N,body(Some(-146415)) (Some(-20585)) (Some 17),None);
(815%N,body(Some(-46889)) (Some(-20586)) (Some 16),None);
(816%N,body(Some(-50654)) (Some(-20586)) (Some 16),None);
(817%N,body(Some(-127842)) (Some(-20586)) (Some 16),None);
(818%N,body(Some(-1875)) (Some(-29979)) (Some 7),None);
(819%N,body(Some(-1882))None None,None);
(820%N,body(Some(-1882))None None,None);
(821%N,body(Some(-86305)) (Some(-3750)) (Some 7),None);
(822%N,body(Some(-125729)) (Some(-3750)) (Some 7),None);
(823%N,body(Some(-86305)) (Some(-3750)) (Some 7),None);
(824%N,body(Some(-125729)) (Some(-3750)) (Some 7),None);
(825%N,body(Some(-189605)) (Some(-3750)) (Some 7),None);
(826%N,body(Some(-76919)) (Some(-3750)) (Some 7),None);
(827%N,body(Some(-80684)) (Some(-3750)) (Some 7),None);
(828%N,body(Some(-157872)) (Some(-3750)) (Some 7),None);
(829%N,body(Some(-11276))None(Some 16),None);
(830%N,body(Some(-16846)) (Some(-16849)) (Some 22),None);
(831%N,body(Some(-103432)) (Some(-16852)) (Some 22),None);
(832%N,body(Some(-138996)) (Some(-7486)) (Some 22),None);
(833%N,body(Some(-133296)) (Some(-16852)) (Some 22),None);
(834%N,body(Some(-129598)) (Some(-3750)) (Some 7),None);
(835%N,body(Some(-56440))None(Some 19),None);
(836%N,body(Some(-248218)) (Some(-54532)) (Some 27),None);
(837%N,body(Some(-33789)) (Some(-13109)) (Some 7),None);
(838%N,body(Some(-116453)) (Some(-20583)) (Some 17),None);
(839%N,body(Some(-24477)) (Some(-46901)) (Some 19),None);
(840%N,body(Some(-33833))None(Some 19),None);
(841%N,body(Some(-5653))None None,None);
(842%N,body(Some(-43224))None(Some 7),None);
(843%N,body(Some(-163442)) (Some(-26240)) (Some 19),None);
(844%N,body(Some(-24281))None(Some 45),None);
(845%N,body(Some(-73101)) (Some(-16842)) (Some 17),None);
(846%N,body(Some(-16901)) (Some(-16842)) (Some 17),None);
(847%N,body(Some(-99705)) (Some(-20576)) (Some 17),None);
(848%N,body(Some(-362621)) (Some(-3755)) (Some 7),None);
(849%N,body(Some(-16897)) (Some(-50600)) (Some 15),None);
(850%N,body(Some(-251699)) (Some(-20572)) (Some 21),None);
(851%N,body(Some(-22386))None(Some 17),None);
(852%N,body(Some(-375981)) (Some(-16845)) (Some 15),None);
(853%N,body(Some(-356529)) (Some(-24320)) (Some 16),None);
(854%N,body(Some(-929275)) (Some(-16839)) (Some 21),None);
(855%N,body(Some(-1882))None None,None);
(856%N,body(Some(-1882))None None,None);
(857%N,body(Some(-66069))None(Some 21),None);
(858%N,body(Some(-7524)) (Some(-14978)) (Some 7),None);
(859%N,body(Some(-30082)) (Some(-16845)) (Some 15),None);
(860%N,body(Some(-860962)) (Some(-20582)) (Some 17),None);
(861%N,body(Some(-1393482)) (Some(-20584)) (Some 15),None);
(862%N,body(Some(-240698)) (Some(-9358)) (Some 40),None);
(863%N,body(Some(-3302746)) (Some(-20582)) (Some 16),None);
(864%N,body(Some(-13130)) (Some(-20593)) (Some 15),None);
(865%N,body(Some(-515700)) (Some(-20584)) (Some 15),None);
(866%N,body(Some(-30053)) (Some(-16838)) (Some 19),None);
(867%N,body(Some(-5624650)) (Some(-16833)) (Some 25),None);
(868%N,body(Some(-9566495)) (Some(-16838)) (Some 22),None);
(869%N,body(Some(-12334768)) (Some(-7487)) (Some 20),None);
(870%N,body(Some(-12338510)) (Some(-11224)) (Some 14),None);
(871%N,body(Some(-12342252)) (Some(-14961)) (Some 14),None);
(872%N,body(Some(-12345994)) (Some(-18698)) (Some 14),None);
(873%N,body(Some(-12349736)) (Some(-22435)) (Some 14),None);
(874%N,body(Some(-12353478)) (Some(-26172)) (Some 14),None);
(875%N,body(Some(-12357220)) (Some(-29909)) (Some 14),None);
(876%N,body(Some(-12360962)) (Some(-33646)) (Some 14),None);
(877%N,body(Some(-41158)) (Some(-37381)) (Some 16),None)
]None.
Theorem guest_wtable_checked:YhwT Yhvy(Z.of_N 1888)guest_wdata StackNames.renamed=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem guest_wentry_checked:Yhx4 1888 guest_wdata 0 0=true.
Proof. vm_compute;reflexivity. Qed.
End QcJ6.
Module QcJ7.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa4N.
Import Qa4q.
Import QcIP QcIm QcIn QcIo QcIw QcJ5 QcJ6.
Import ZArith.
Open Scope N_scope.
Local Opaque StackNames.renamed.
 
Definition weighted_entry_rate(c F:Type) (cost:work 64->N) (R B:N) :Prop:=forall(s1:stackSem.state 64 c F)r s2 t1 out,code s1=fromAList StackNames.renamed ->
(forall i,FST(SND(compile_oracle s1 i))=[]) ->evaluate(Call None(inl 0)None,s1)=(r,s2) ->state_rel s1 t1 ->loc_to_pc 0 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\
(forall u:stackSem.state 64 c F,subspt(code s1) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u/\ clock v=clock u-1)) ->exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2/\ YIg cost(labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.
Theorem guest_weighted_entry_table {c F} W R d B:YhwT W(Z.of_N R)d StackNames.renamed=true ->Yhx4 R d 0 B=true ->weighted_entry_rate c F(Ypf W)R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact(Yhx7 W R d StackNames.renamed B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.
 
Theorem guest_weighted_entry_tight {c F} :weighted_entry_rate c F(Ypf Yhvy)1888 0.
Proof. exact(guest_weighted_entry_table Yhvy 1888 guest_wdata 0 guest_wtable_checked guest_wentry_checked). Qed.
Theorem stack_to_lab_at_weight {c F} cost R B(s:stackSem.state 64 c F) (t:labSem.state 64 c F)limit out:weighted_entry_rate c F cost R B ->code s=fromAList StackNames.renamed -> (forall i,FST(SND(compile_oracle s i))=[]) ->state_rel s t ->loc_to_pc 0 0(labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit/\ evaluate(Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YUE wr out) ->exists ticks u,labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
YIg cost(labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start(fuel&wr&v&bound&exec&result).
destruct(rate(set_clock fuel s)_ v(labSem.set_clock fuel t)out cod empty exec(state_rel_with_clock fuel s t related)start(word_flatten_finish(set_clock fuel s)wr out cod result))as(ticks&u&run&trace&total).
exists ticks,u. split;[exact run|].
change(YIg cost(labSem.set_clock ticks t)<=R*(fuel-clock v)+B)in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End QcJ7.
Module QcJ8.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Q0B Qa1v QmX Qaj Qfi Qa4P Qa4t.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QcIL QcIh.
Import QcIi QcIm QcIn QcIo QcIp QcIq QcIv QcJ7.
 
Theorem weighted_native_rate cost R B:Yhw8 cost=true ->weighted_entry_rate lab_to_target.config HostMemory cost R B ->native_rate R B.
Proof.
intros checked rate input ms out fuel Rel(wr&v&run&outcome).
destruct(stack_to_lab_at_weight cost R B(named_start input ms) (guest_lab_start input ms)fuel out rate eq_refl(fun _=>eq_refl)
(named_start_related input ms) (named_entry_location input ms)
(ex_intro _ fuel(ex_intro _ wr(ex_intro _ v(conj(N.le_refl _) (conj run outcome))))))as(ticks&u&exec&total).
exact(YhvA input ms _ _ total(weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.
Theorem guest_native_rate:native_rate 1888 0.
Proof. exact(weighted_native_rate(Ypf Yhvy)1888 0 YhwA guest_weighted_entry_tight). Qed.
 
Definition weighted_score limit:=23077+(1888*limit+0).
Theorem weighted_run_certificate limit:renamed_run_budget limit ->Certificate(YV2 baselineSubmission(weighted_score limit)) (finite(weighted_score limit)).
Proof. exact(certificate_at_native_rate 1888 0 limit guest_native_rate). Qed.
End QcJ8.
Module QcJ9.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Q0B Qa1v QmX Qaj Qfi Qa4P Qa4t.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QcIK.
Import QcIL QcIa QcIh QcIi QcIb.
Import QcIl QcJ8.
 
Definition Yhx8 n:=YhvE Yhur 1888 0 n.
Theorem Yhx9 n:word_inputs n ->Certificate(YV2 baselineSubmission(Yhx8 n)) (finite(Yhx8 n)).
Proof. exact(YhvF Yhur 1888 0 n word_renamed_runs guest_native_rate). Qed.
End QcJ9.
Module QcJA.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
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
Import Qa4P Qa4Z.
Import Qa4a Qa4b.
Import stackSem.
Import Qa4c Qa4e Qa4d ExactAllocation.
Import Qa4f Qa3y Qa4g AllocationInit Qa4h.
Import Qa4i Qa4s.
Import Qa4t.
Import QcIK QcIe QcIf QcIg.
 
Lemma loop_budget_at_clock input mem target_mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YDX input mem)) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists fuel r u,fuel<=39*SUC cap/\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yakp input mem fuel target_mem)=(r,u) /\
Yakq r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Yhv8 input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QcId.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDX input mem)) ->loop_to_wordProof.state_rel(Yakp input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=39*SUC cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\
YUE r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=Yakp input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Yakq]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.
Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDX input mem)) ->loop_to_wordProof.state_rel(Yakp input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=39*SUC cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\
YUE r out/\ events=io_events(wordSem.ffi u).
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Q0B Qa1v QmX Qaj Qfi Qa4P Qa4t.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QcIK.
Import QcIL QcIa QcIh QcIi QcIb.
Import QcIl QcJ8 QcJ9 QcIe.
 
Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Yhv5 input out C.
Theorem clock_word_inputs C:covered_clock C ->word_inputs(39*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YTG));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y3o w out events C YalX(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.
Definition clock_quote C:=Yhx8(39*SUC C).
Theorem clock_certificate C:covered_clock C ->Certificate(YV2 baselineSubmission(clock_quote C)) (finite(clock_quote C)).
Proof. intro cost. exact(Yhx9 _(clock_word_inputs C cost)). Qed.
End QcJA.
Module QcJB.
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
Import Qa48 Qa4F Qa4J Qfi QG Qaj.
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
Import Qa4P Qa4Z.
Import Qa4a Qa4b.
Import stackSem.
Import Qa4c Qa4e Qa4d ExactAllocation.
Import Qa4f Qa3y Qa4g AllocationInit Qa4h.
Import Qa4i Qa4s.
Import Qa4t.
Import QcIK QcIe QcIf QcIg.
 
Lemma loop_budget_at_clock input mem target_mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YDX input mem)) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists fuel r u,fuel<=104*SUC cap/\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yakp input mem fuel target_mem)=(r,u) /\
Yakq r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Yhv8 input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QcIk.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDX input mem)) ->loop_to_wordProof.state_rel(Yakp input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=104*SUC cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\
YUE r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=Yakp input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Yakq]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.
Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDX input mem)) ->loop_to_wordProof.state_rel(Yakp input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->Yhv5 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=104*SUC cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\
YUE r out/\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)as(k&r&u&budget&run&answer&events_ok).
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)as(v&compiled&clk&trace&depth).
exists k,r,v;split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.
End QcJB.
Module QcJC.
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
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Q0B Qa1v QmX Qaj Qfi Qa4P Qa4t.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QcIK.
Import QcIL QcIa QcIh QcIi QcIb.
Import QcIl QcJ8 QcJ9 QcIe QcJB.
 
Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Yhv5 input out C.
Theorem clock_word_inputs C:covered_clock C ->word_inputs(104*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YTG));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y3o w out events C YalX(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.
Definition clock_quote C:=Yhx8(104*SUC C).
Theorem clock_certificate C:covered_clock C ->Certificate(YV2 baselineSubmission(clock_quote C)) (finite(clock_quote C)).
Proof. intro cost. exact(Yhx9 _(clock_word_inputs C cost)). Qed.
 
End QcJC.
Module QcJD.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Fixpoint flows(b:Z) (allow:funname->Z) (p:prog 64):Z*Z:=let own:=Z.of_N(YI p)in
match p with|Seq x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in(own+Z.min g(a+h),own+a+c)
|If _ x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in(own+Z.min 0(Z.min g h),own+Z.min a c)
|Dec _ _ _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0 g,own+a)
|While _ q=>let g:=own+Z.min 0(fst(flows b allow q)-b)in(g,g)
|Call k f _=>let g:=own+Z.min 0(allow f-b+match k with Some(_,Some(_,(_,h)))=>Z.min 0(fst(flows b allow h))|_=>0 end)in(g,g)
|DecCall _ _ f _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0(allow f-b+Z.min 0 g),own+allow f-b+a)
|Tick=>(own-b,own-b)
|_=>(own,own)end.
Definition surplus b allow p:=fst(flows b allow p).
Definition reserve_get(table:fmap funname Z)f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|Tick|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(YI p)+snd(flows b allow q))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& (allow f<=?surplus b allow p).
Local Open Scope N_scope.
Import QPk.
Local Opaque evaluate.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIR _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Open Scope Z_scope.
 
Definition rates:list Z:=[6;3;2;2;3;2;2;3;2;2;3;2;2;2;2;22;50;22;13;7;4;3;6;7;2;2;5;5;5;3;3;2;4;6;3;11;13;5;5;25;7;3;7;3;3;26;22;22;22;4;4;4;4;4;17;4;2;2;7;44;5;2;4;13;3;3;8;13;13;13;13;2;6;2;6;5;5;5;5;5;15;7; -1;0;6;27;2;3;27;0;5;2;2;3;14;5;3;5;2; -2;3;2;3;0;5;14;2;2;5;5;5;5;4;13;2;5; -1; -1;2;7;3;3;5;2;2;5;5;5;5;5;5;8;5;5;5;2;2;3;2;7;5;5;6;7;2;8;3;4;7;8;8;6;7;4;8;4;5;5;5;5;3;3;5;2;2;2; -3;3;5; -2;1; -2; -2; -2; -5;6;4; -2;1;3;2; -1;2; -3;5;5;3;4;5;4;5; -2; -1;3; -2; -2; -2; -2; -2; -2; -2; -2;2;14;4;4;14;14;1; -6; -1; -6;5;2;1;5;1;3;5;8;3;0;2;5;4;3;1;2;1; -1; -1; -1; -1;6;6;6;2;2; -2;1;2;2; -1; -4;8; -2; -5;5;5;2;2;5;2; -2;4;5;5;5; -3;5;2;5;5;5;5;5; -5;6;2;14;4;4;14;14;14;14; -2; -2; -2;5;2;5;5;5;5;10;5;5;8;5;7; -6; -1;5;2;0;4; -1;2;0;6;2;1;8; -2; -2; -2; -2; -2;
-2; -2;8;5; -3; -3;2; -4;2;5;3;0;0;1;1;2;5;2; -1;2; -1;8; -3; -6; -9;5; -12;1; -12;8;2;8;2;1;1;0;4;0;2;4; -1;8;2;2;4;2;5;3;3; -1;8;0; -1; -4; -4; -4; -1;5;10;8; -1; -1;5; -6;1;5; -2; -2; -2; -2; -2; -1;4; -1;2;2;5;1;1;2; -1;5;4;2;4;5;2;11;4;4;1;4;3;5;8;5;5;5;5;5;5;5;7;5; -2;2;0;5;0;2;7;11; -1; -1; -5;11;5;11;4;8;1;5;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;6;1;1;3;3;3;1;1;1;3;1;1;4;3;5;3;5;11;3;3;3;6;1;0;0;1;2;1;2;3;0;3;3;3;1;3;1;5;3;7;3; -1;0;1;3;1;0;3;8;3;1;3;1;3;3;3;3;3;3;3; -3;2;1;1;2;3;5; -4; -1;5;5;5; -7;2;2;2;8;2;2;2;14;2;6;5; -2;14;3;10;0;5; -3; -3;5;2;2;2;2;1;1;1;1;1;5;5;5;5;2;4;5;6;2;6;2;2;2;3;2; -2;2;3;7;5;5;4;8;4;5;5;3;5;2;2;5;5;2;3;2;5;7;7;4;5;3;2; -2; -2;5;2;2;2;2;2;2;3;3;3;4;6;2;4;2;2;1;1;2;2;2; -8;2;
-8; -6;3;3;5; -4; -3; -11;4;4;5;5;17;35;7;4;4;2;2;2;0;2;0;6;6;51;8;2; -1;8;2;2;347;5;0;3;2;1;10;3;3;3;3;3;2;3;3;3;3;3; -2;
-4;2;2;1;3;3;3;2; -2; -3; -2;2;1; -4; -2; -3;1; -2;2; -4; -5; -31;10;5;2;4;3;5; -4;1; -6; -2; -3; -4;3;2;2;5; -2; -1; -3; -4; -4; -2; -8; -4; -2;
-2; -3; -3;2; -3;5;9; -2; -3; -2; -2; -4; -2; -9;3;6;3; -9;2; -8; -6; -9; -11; -42; -6; -13; -5;5;5;5;5;5;5;5; -5;5;5;5;0;5;5;3;5;5;3;5;5; -3;1;5;5;5;2;50; -1;1; -2;4; -5;2;4;0; -6;5;8;8;6;5; -1; -12; -14;5; -3;1; -3;1; -11;5;5;2;2;2;2;2;2;2;2; -14].
Definition guest_allow:=reserve_get(FUPDATE_LIST FEMPTY(List.combine(List.map fst(functions guestAst))rates)).
Definition valid:=safe 5 guest_allow.
Example guest_rate:List.forallb(ok 5 guest_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example main_credit:guest_allow(strlit "main")= -14.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_allow.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ allow name<=surplus b allow p.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];split;[exact A|apply Z.leb_le,B].
Qed.
Lemma rate_lookup name args p rt:FLOOKUP Yh name=Some(args,(p,rt)) ->valid p=true/\ guest_allow name<=surplus 5 guest_allow p.
Proof. exact(checked_lookup(functions guestAst)5 guest_allow name args p rt guest_rate). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=Yh ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ guest_allow name<=surplus 5 guest_allow p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP Yh name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque Yh guest_allow YI evaluate.
End QcJD.
Module QcJE.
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
Import Qa3e QN Qat Qgu Qa1 QaE.
Open Scope N_scope.
Import ZArith.
Import QcJD.
Local Opaque Yh guest_allow YI evaluate.
Section Simulation.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=let balance:=(Z.of_N k+5*Z.of_N(clock(snd out))-5*Z.of_N(clock st))%Z in(fst(flows 5 guest_allow p)<=balance)%Z/\
(fst out=None -> (snd(flows 5 guest_allow p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=Yh ->f p st=Some k ->paid p st k(evaluate(p,st)).
Ltac cash:=unfold paid in*;cbn[fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;repeat match goal with H:_/\ _|-_=>destruct H end;split;[|let D:=fresh in intro D;try discriminate D];repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;lia.
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer YI lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YD9 q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer YI lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer YI lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer YI lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer YI lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yam in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer YI lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct r as[[]|];try solve[exfalso;apply No;reflexivity];cbn[Yk8]in W;try solve[injection W as<-;cash].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YhX in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YhX in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=Yh ->source_work YI p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbM YI d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QcJE.
Module QcJF.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qa3h Qpn QaE Qat QG Qaj QN Q0B Qa4u QmX.
Open Scope N_scope.
Import ZArith.
Import QcIe QhT Qke QcJC QcJD QcJE.
Local Opaque guest_allow evaluate.
Lemma YhxA:fst(flows 5 guest_allow entry_call)=(-18)%Z.
Proof. unfold entry_call;cbn[flows fst];rewrite main_credit;reflexivity. Qed.
Definition YhxB(budget:N):=(budget+18)/5.
Theorem YhxC input out budget:YajG input out budget ->Yhv5 input out(YhxB budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaL YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
assert(M:panSem.code(set_clock k s0)=Yh)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(priced_work_clock entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold paid in Paid;destruct Paid as[P _];rewrite YhxA in P.
cbn[snd clock set_clock]in P;unfold YhxB;lia.
Qed.
End QcJF.
Module QcJG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C Qaz QA4 QbK QlN QaAC Qgl QTw QgH QcQ Qas Qbq QzI Qbh Qa3 QuY Qcp QaA Q3A Q71 Qr1 QjS Qb9 QnQ QTb QAu QeQ Qbd QNG QiS Qoy Qa9 QeI Q1J QaI Qfq QgB QajJ Qby.
Import Qb1 Qcm Qbs Qcj Qea QlH QRk Qan QgT Qca.
Import Qcu QPO QgF.
Lemma YhxD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->YGO s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Gap BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| | |]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
assert(O:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
specialize(Apart _ _ _ _ O Seg);unfold YV in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(Gap hp old fresh Block Tx Group q I b len Seg)as Outside.
unfold YV,Yc6 in Outside;apply Keep;lia.
Qed.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma YhxE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->YGO s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
(exists hp stop,Yo s hp/\Yo t stop/\w2n hp<=w2n stop) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Yax s ->Yax t.
Proof.
intros Group Gap BoLo ArrLo(hp&stop&H&P&Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(YhK s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybn s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YhxD s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H Gap BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YhxD s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Gap BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcJG.
Module QcJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Definition region_key(env:bool):=if env then strlit "te" else strlit "m".
Definition YhxF(env:bool):=if env then transaction_environment else fresh_message.
Definition region_store env(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=region_key env) && (w2n off<=?192)
|_=>false end.
Definition YhxG env:=binding_before_sites(Yu0(region_key env))(region_store env)Ytr.
Definition YhxH env:=match YhxG env with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example region_bindings:forall env,YhxG env=Some(DecCall(region_key env)One(YfEL(YhxF env))[](YhxH env)) /\
keeps_local(region_key env)(YhxH env)&&nobind(region_key env)(YhxH env)=true.
Proof. destruct env;split;reflexivity. Qed.
Local Lemma YhxI env p:region_store env p=true ->exists off e,p=Store(Op asm.Add[Var Local(region_key env);Const off])e/\w2n off<=192.
Proof.
destruct p;try discriminate;unfold region_store;repeat match goal with| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K&N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto.
Qed.
Theorem YhxJ {F}(rows v:state 64 F)top frame env p:mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yjf rows Ytr v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->region_store env p=true ->Ydtg Ytr v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
destruct(region_bindings env)as(Cut&Keep).
destruct(YeaM _ _ _ _ v u p Cut Visit Mark)as(mid&Before&Rest).
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _(YCJ _ _ _ _ _ Before)))as At.
destruct(YhxI env p Mark)as(off&value& -> &Small).
destruct(Yl0 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as To.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_).
destruct(ProofBatch0082.QVR.factory_entries(YhxF env))as(Selected&ps&Fn).
assert(Eq:pc=YfEM(YhxF env))by(eapply(Yaj mid _ _ _ _ _ _ _ _ C Fn);exact Look);subst pc.
destruct(Yph ProofBatch0082.QVR.YfEO Yjf rows _ _(w2n top)ProofBatch0082.QVR.factory_floor_check(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To Selected)as(hp&Heap&Old&Limit).
assert(Return:val=ValWord hp).
{ destruct env.
- destruct(new_environment_heap_prefix(set_locals ls(dec_clock mid))last val C Run)as(ptr&P& -> &_);unfold Yo in Heap,P;congruence.
- destruct(Ybvq(set_locals ls(dec_clock mid))last val C Run)as(ptr&P& -> &_);unfold Yo in Heap,P;congruence. }
subst val.
pose proof(YiR _ _ _ _ _ Keep Tail)as Slot.
assert(A:eval u(Op asm.Add[Var Local(region_key env);Const off])=Some(ValWord(hp+off)%w)).
{ apply Ybe;unfold Ya;rewrite Slot;apply YaS. }
assert(Low:w2n top<=w2n(hp+off)%w).
{ rewrite<-(n2w_w2n off),Yq by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;cbn[ValWord]in E.
destruct(eval u value);[|injection E as _<-;reflexivity];destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- exact(Yr6 u z _ _ _(w2n top)(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ Visit)))A Low E a ltac:(lia)).
Qed.
End QcJH.
Module QcJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QaGF Q6p QuT QN3 QZw QaX Qbw.
Local Lemma lreach_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End QcJI.
Module QcJJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QcJH QcJI Q6p.
Definition YhxK(p:prog 64):=match p with|Store(Var Local k)_|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "al_addrs")
|_=>false end.
Definition YhxL p:=YdXr p|| (YfEQ p||
(region_store true p|| (region_store false p||YhxK p))).
End QcJJ.
Module QcJK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QcJJ QbI.
Definition access_cut:=binding_before_sites(Yu0(strlit "al_addrs"))YhxK Ytr.
Definition access_tail:=match access_cut with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example YbC9:exists args,access_cut=Some(DecCall(strlit "al_addrs")One(strlit "alloc")args access_tail) /\
keeps_local(strlit "al_addrs")access_tail&&nobind(strlit "al_addrs")access_tail=true.
Proof. eexists;split;reflexivity. Qed.
Local Example access_observer:forallb(YaG(Yu0(strlit "al_addrs"))QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhxM {F}(rows v u:state 64 F)top p:mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yjf rows Ytr v ->lreach Ytr v p u ->YhxK p=true ->exists hp,Ya u(strlit "al_addrs")hp/\w2n top<=w2n hp<=w2n Yz.
Proof.
intros M H Cap Path Visit Mark.
destruct YbC9 as(args&Cut&Keep).
destruct(YeaM _ _ _ _ v u p Cut Visit Mark)as(mid&Before&Rest).
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _(YCJ _ _ _ _ _ Before)))as At.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Yph(Yu0(strlit "al_addrs"))Yjf rows mid _(w2n top)access_observer(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])At eq_refl)as(hp&Heap&Old&Limit).
destruct(Yl0 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)].
{ subst p;discriminate Mark. }
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew Look)as(size&_&Arg& ->).
destruct(YdU(set_locals ls(dec_clock mid))last size val C Arg Run)as(ptr&Ptr&_&_& -> &_).
change(Yo mid ptr)in Ptr;unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
exists hp;split;[unfold Ya;rewrite(YiR _ _ _ _ _ Keep Tail);apply YaS|lia].
Qed.
Import Qb1q.
Theorem YhxN {F}(rows v:state 64 F)top frame rhs:mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yjf rows Ytr v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->Ydtg Ytr v(fun st=>holds frame(memory st))(Store(Var Local(strlit "al_addrs"))rhs).
Proof.
intros M H Cap Path Cells u z r Visit E Good Held.
destruct(YhxM rows v u top _ M H Cap Path Visit eq_refl)as(hp&Base&Low&High).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
exact(proj2(proj2(Yelc u z(Var Local(strlit "al_addrs"))rhs hp a r(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ Visit)))Base ltac:(lia)E))).
Qed.
End QcJK.
Module QcJL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QcJK QcJJ Qb1s Q4K QZw Qb1r Qb1q Qor QaT Qbw Qh0.
Local Example tail_after_access:collect_sites YhxK YuZ=[].
Proof. reflexivity. Qed.
Local Example address_stores:collect_sites YhxK Ytr=[Ybvd;Ybvc].
Proof. reflexivity. Qed.
Local Lemma YhxO {F}(en u:state 64 F)array(a:word 64):mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->lreach YXp en Ybvc u ->exists dst,eval u Y7T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite address_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad&_)|[Left|(v&Put&Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad&_)|(q&w&Edge&_)];[discriminate Bad|inversion Edge]. }
pose proof(Yeld en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YCp _ D)as(_&Limit);pose proof(YQ _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad&_)|(nkeys&V&Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad&_)|(idx&V&Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- eapply(Yelk _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact A]].
+exists 0;split;[apply YaS|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ YhxK Tail eq_refl)as InTail.
rewrite tail_after_access in InTail;contradiction.
Qed.
Theorem YhxP {F}(rows v:state 64 F)top frame p:mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yjf rows Ytr v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->YhxK p=true ->Ydtg Ytr v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Visit Mark)as Both;rewrite address_stores in Both.
destruct Both as[<-|[<-|[]]].
- exact(YhxN rows v top frame _ M H Cap Path Cells u z r Visit E Good Held).
- destruct(YhxM rows v u top _ M H Cap Path Visit Mark)as(hp&Base&Low&High).
destruct QcJK.YbC9 as(args&Cut&Keep).
destruct(YeaM _ _ _ _ v u _ Cut Visit Mark)as(mid&Before&Rest).
destruct(Yl0 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&Sh&Tail)];[discriminate Bad|].
set(en:=set_var(strlit "al_addrs")val(set_locals(locals mid)last))in*.
assert(A:Ya en(strlit "al_addrs")hp)by(unfold Ya in*;rewrite<-(YiR _ _ _ _ _ Keep Tail);exact Base).
assert(Mm:mapped mid)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Path(Yac _ _ _ _(YCJ _ _ _ _ _ Before))))).
assert(Me:mapped en)by(exact(YQ _ _ _ _ Run Mm)).
change(lreach YXp en Ybvc u)in Tail.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(YhxO en u hp a Me A ltac:(lia)Tail)as(dst&V&Bound).
exact(proj2(proj2(Yelc u z Y7T _ dst a r(path_mapped _ _ _ _ Me(Yac _ _ _ _ Tail))V ltac:(lia)E))).
Qed.
End QcJL.
Module QcJM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QcJL QcJJ QaVz QbI Qah QcD.
Definition YhxQ:=match Yi guestFn_udiv_small5 with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YhxR {F}(s t:state 64 F)x ret:code s=Yh ->Ya s(strlit "x")x ->evaluate(Yi guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros C X E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Ycmm en z v x(n2w 5)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yf7 no_reads Yhb YhxQ eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(f_equal(@fst _ _) (eq_trans R D)).
Qed.
End QcJM.
Module QcJN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QcJL QcJJ QcJM QVE Qbi QtE QuX QFx QjC Qdx Qab QdK QiA.
Local Example transaction_output_observer:forallb(cut_entry Yh2 Yvl Yvc)(functions guestAst)=true/\
Yfc Yh2 Yvl Yvc QG.entry_call=true/\
Yfc Yh2 Yvl Yvc Yai=false/\
forallb(YaG Yvl QcG.writer_family)(functions guestAst)=true/\
excludes_site Yvl QcG.writer_family YtE=true/\
forallb(YaG Yvl YOx)(functions guestAst)=true/\excludes_site Yvl YOx Yp7=true/\
Yvl Yas=false/\Yvl(Seq Yp7 Ysj)=false/\Yvl Yai=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcJN.
Module QcJO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QbJ2 QcV QaVz QbI QaT.
Import QtE QcJL QcJM QbJ3 QcJJ QcJN QahF QFx QjC QdK QCl QSY Q3B Qvh Qb0t QeA QlQ.
Definition creation_args:list(exp 64):=[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(increment(strlit "sa")(n2w 0));Const(n2w 1)];Var Local(strlit "ct")].
End QcJO.
Module QcJP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QagQ Qaai QagP Qb1q QaT.
Inductive account_edit:=credit_balance|replace_balance|bump_nonce|clear_account.
Definition YhxS k:=match k with credit_balance=>guestFn_create_ether|replace_balance=>guestFn_set_account_balance|bump_nonce=>guestFn_increment_nonce|clear_account=>guestFn_clear_account_preserving_balance end.
Definition YhxT k:=Yi(YhxS k).
Definition YhxU(p:prog 64):=match p with Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=strlit "a") &&(w2n off<=?48)|_=>false end.
Definition YhxV(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "acct_copy")|_=>false end.
Definition YhxW k:=binding_before_sites YhxV YhxU(YhxT k).
Definition YhxX k:=match YhxW k with Some(Seq _ b)=>b|_=>Skip end.
Local Example edits_checked:forall k,YhxW k=Some(Seq YY1(YhxX k)) /\
keeps_local(strlit "a")(YhxX k)&&nobind(strlit "a")(YhxX k)=true.
Proof. destruct k;split;reflexivity. Qed.
Definition edit_name k:=match k with credit_balance=>strlit "create_ether"|replace_balance=>strlit "set_account_balance"|bump_nonce=>strlit "increment_nonce"|clear_account=>strlit "clear_account_preserving_balance" end.
Definition YhxY f:=existsb(fun k=>bool_decide(f=k))(map strlit["destroy_storage";"get_account";"modify_state_commit"]).
Definition edit_calls f:=YhxY f||bool_decide(f=strlit "acct_copy") ||returning_memory_reader 4 f.
End QcJP.
Module QcJQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QagQ Qaai QagP Qb1q QaT QcJO QcJP QX1 QWj QcJJ QuX QjC QdK QcJN QtE QFx QdI QEH Qbv QiA.
Local Abbreviation YrY:=(Yi guestFn_get_code).
Definition YhxZ f:=bool_decide(f=strlit "htab_set").
Local Abbreviation txcheck:=(Yi guestFn_check_transaction).
Definition lookup_table_frames {F} root(start:state 64 F)frame:=YlF root start(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "get_account")) /\
(forall site u args body ls rt,lreach root start site u ->YN site(strlit "get_code")args ->QJ.entry_call u(strlit "get_code")args body ls rt ->YlF body(set_locals ls(dec_clock u))(fun st=>holds frame(memory st))YhxZ).
End QcJQ.
Module QcJR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QagQ Qaai QagP Qb1q QaT QcJO QcJP QX1 QWj QcJJ QuX QjC QdK QcJN QtE QFx QdI Qbv QiA QcJQ QEH Qsv QahF Qvu QbG.
Local Abbreviation acct:=(Yi guestFn_get_account).
Import QaeL.
Definition Yfuy f:=bool_decide(f=strlit "modify_state_commit")||bool_decide(f=strlit "destroy_storage").
Definition commit_body p:=p=Yi guestFn_destroy_storage \/p=Yi guestFn_modify_state_commit.
End QcJR.
Module QcJS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QcJJ QbI QaT QbB QeA Qzk QfH QaZ QLk QahF Qbi.
Definition Yhxa(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")|_=>false end.
Definition Yhxb:=binding_before_sites(Yu0(strlit "txh"))Yhxa Ytr.
Definition hash_tail:=match Yhxb with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QcJS.
Module QcJT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI QmO QbT QT Qav Qan QZ Qaj QaP Qcd Qet QQ QtE QahF Qsv Qab Qai QcJJ Qaf QJ QRK Qaa QN SiteTracker QG Qae QcJR QcJO QcJN QqZ QcJS QbJ3 Qam QVn QcJM Qad.
Open Scope N_scope.
Definition receipt_writers f:=existsb(fun k=>bool_decide(f=k))(map strlit["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"htab_set";
"keccak256";"process_message_call";"recover_sender_with_chain_id"]).
Local Opaque evaluate Yh guestAst.
End QcJT.
Module QcJU.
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
Import Parameters.
Import QY QT QU Qeo Qou QaJV QcQ QZ QaP QaZW Qo0 QQ Qab QJ QbWq Qoy Qiv QaI QN Qaq Qas Qae Qa3 Qad Qcl Qiw Qaf Qam Qao Qax Qaa QCw Qbs Qcq Qf0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition edit_member {F}(en:state 64 F)x r:=exists hp owns items,Yo en hp/\w2n hp<=w2n Yz/\
Yc1 en hp owns items/\List.In r items/\
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
exists b len,owns b len/\YB b len x.
End QcJU.
Module QcJV.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qc6 QY QT QU Qax Qak Qcl Qdu QbB Qac Qaf Qao QJ QN Qam QgP.
Import QcJP Qiw Qbd QaW QaQ QcJU.
Open Scope N_scope.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition Yhxc(xs:list(exp 64)):bool:=match xs with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>
(bool_decide(g=strlit "ts")&&(bool_decide(off=n2w 8)||bool_decide(off=n2w 24)))||
(bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))
|Var Local name::_=>bool_decide(name=strlit "t")
|_=>false end.
Definition Yhxd(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>YIS f&&negb(Yhxc xs)
|_=>false end.
Definition Yhxe:=Eval vm_compute in call_closure 5000[](map edit_name[credit_balance;replace_balance;bump_nonce;clear_account]).
Definition Yhxf f:=existsb(fun k=>bool_decide(k=f))Yhxe.
Local Opaque evaluate guestAst Yh.
End QcJV.
Module QcJW.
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
Import Parameters.
Import QY QT QU Qeo Qou QaJV QcQ QZ QaP QaZW Qo0 QQ Qab QJ QbWq Qoy Qiv QaI QN Qaq Qas Qae Qa3 Qad Qcl Qiw Qaf Qam Qao Qax Qaa Qbs Qcq Qf0 QcJU QcJV Qbq Qa9 Qb1 QaA QaW Qbd QaQ Qcm QbF QcJP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition Yhxg {F}(en:state 64 F)(x:word 64):=exists bs pl rows n bo arr tx log builder,
((88<=w2n x/\w2n x+8<=w2n bs) \/ (w2n bo<=w2n x/\w2n x+8<=w2n bo+72)) /\
(Ya1 en bs pl rows n bo arr tx log builder \/exists msg fence first,Yao en bs pl rows n bo arr tx log builder msg fence first).
End QcJW.
Module QcJX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2.
Local Opaque functions keeps_key Qag.entry_ok YEi forallb.
Import QQK Qcz Qjg Qii Qaz QEH QbT QxR.
Local Transparent Yh.
End QcJX.
Module QcJY.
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
Import Parameters.
Import Qc6 QbIl QiA Qbd QT QU QcJW QcJV QaP QQ Qiw Qab Qaf Qao QJ Qoy QN Qas SiteTracker QaQ QcJR Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Definition Yhxh {F}(s:state 64 F)x:=forall en t rv,reached getter s setter en ->evaluate(setter,en)=(Some(panSem.Return rv),t) ->Yhxg en x.
Definition getter_sites {F} root(s:state 64 F)x:=forall site u args body ls rt,lreach root s site u ->YN site(strlit "get_account")args ->QJ.entry_call u(strlit "get_account")args body ls rt ->Yhxh(set_locals ls(dec_clock u))x.
End QcJY.
Module QcJZ.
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
Import Parameters.
Import SourceSemantics.
Import QiA QbT Qas2 QT QdK QcJW QaP Qet QQ Qiw QcJX QEH Qab Qaf Qao QJ QcJY Qoy Qaa QN Qas SiteTracker QG Qae QcJR QcJQ QqZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Local Abbreviation check_body:=(Yi guestFn_check_transaction).
Definition Yhxi {F}(s:state 64 F)x:=forall en t rv,reached check_body s setter en ->evaluate(setter,en)=(Some(panSem.Return rv),t) ->Yhxg en x.
Definition check_sites {F}(v:state 64 F)x:=forall site u args body ls rt,lreach Ytr v site u ->YN site(strlit "check_transaction")args ->QJ.entry_call u(strlit "check_transaction")args body ls rt ->Yhxi(set_locals ls(dec_clock u))x.
End QcJZ.
Module QcJa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiA QuX QmO QbT QU QdK Qav Qan QZ Qaj QaP QjC Qet QQ QbS Qaw QtE QlQ QFx Qsv Qab Qai Qaf Qxk Qao QJ QcJT QCl Q3B Qaa QN QSY QhQ SiteTracker QG Qae QcJN QqZ QVE QbJ3 Qam Qvh Qad.
Import QcJZ QdX QcJR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Example transaction_digit_check:Ydun Yvl=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhxj f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "process_message_call").
End QcJa.
Module QcJb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Q7D Qcf QbT Qaw4 Qkg QSq Qag Q5i Qav Q2B Qan Qbp Qaj QaM QjC Q6u QaN QQ Qdu QtE Q5D Q4y Q7Q QFx Qab Qai QnD Qaf Qxk Qc2 QJ Qah QcJa Q3B Qaa QN QSY QhQ QG QN3 Qae QcJN QVE Qam Qvh.
Open Scope N_scope.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation price:= (Yfd "price").
Local Definition Yhxk:=before_mark price(Ydg false).
Local Definition Yhxl:=Eval vm_compute in fwd_iter 22(Qdu.callees Yhxk).
Local Definition recovery_member f:=List.existsb(fun g=>bool_decide(f=g))Yhxl.
Lemma Yhxm:List.forallb(Qag.entry_ok(strlit "ws")recovery_member)(functions guestAst)=true/\
keeps_key(strlit "ws")recovery_member Yhxk=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yh.
Theorem Yhxn input ctxt s0 k pre m p lower world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->lower<=clock p ->caller_path price YfS p(Ydg false)m ->w2n YG<=w2n world ->YhA start world ->FLOOKUP(globals p)(strlit "ws")=FLOOKUP(globals m)(strlit "ws") /\
forall alloc key,caller_path mark YC8 alloc(Ydg false)m ->Yo alloc key ->forall a,w2n world<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P Root Fresh Cut Path SB Dig.
assert(Step:reached Yai pre(Ydg false)m).
{ rewrite Yh9g;eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct ProofBatch0076.Q5D.admission_prefix_checks as(First&Slots&Read).
destruct(YwK mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YPw price YfS p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yemw _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>YejI start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(YxA _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YejK _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start YehV post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfJ _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory ProofBatch0076.Q5D.validation)by(intros f F;unfold ProofBatch0076.Q5D.validation in F;apply bool_decide_spec in F;subst;exact Yadx).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Yf7 _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(Yn _ _ _ _ _ _ Post E)as Rp.
split.
- destruct(YfJ _ _ _ _ _ Path)as(zDone&RunZ&Same).
rewrite<-(f_equal snd Same:globals zDone=globals p).
exact(Yar _ _(proj1 Yhxm)(Yhxk,m) (YP _ _(proj1 M)_ _ At)
(proj2 Yhxm)_ zDone RunZ).
- intros al w ToAlloc Ptr x Low EndX.
pose proof(YY6 _ _ _ _ _ _ Head ToAlloc)as ->.
unfold Yo in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(Ydup start pre Yvl Yai M Base(YGW _ _ D)QcJa.transaction_digit_check eq_refl Root)as(digits&W&Bind&_).
destruct(YSy _ _ start pre lower QcJN.transaction_output_observer M Base U P
Root ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(YaE _ _ _ _ Step);lia))as(other&init&Bo&Init&Ptr0&To).
destruct(YeUW start init Yas M Base(YGW _ _ D)eq_refl Init)as(ws&Stable&_).
rewrite(Stable _ _ To)in Bind;injection Bind as<-.
specialize(Dig ws W).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post).
lazymatch type of Rb with reached _ _ _ ?st=>destruct(YejD start st post lower hp key x ws M Base U P Rb Run
ltac:(pose proof(YaE _ _ _ _ E);lia)Sender Hptr ltac:(lia)ltac:(lia)EndX ltac:(lia)
(fun q v V=>Stable _ _(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Step(Yn _ _ _ _ _ _ A(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)V))))))as(_&Same)end.
rewrite Same,Mem;reflexivity.
Qed.
End QcJb.
Module Q2u.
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
Import extra.
Import Parameters.
Import Qb1 QPO Qar QY Qca QFg QpT Qan QZ QaN QQ QcEa QRk Qai QnD Qc2 QJ QXD QN QG QaQ Qae Qea Qam QaW QiB Qcu.
Open Scope N_scope.
Local Opaque guestAst Yh.
Definition Yhxo {F}(e:state 64 F):=forall tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->forall h,Yo e h ->w2n tx+72<=w2n h.
Lemma Yhxp input ctxt s0 k first pre m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n YG<=w2n pl ->w2n ws+8<=w2n bs ->YkJ bo arr pl rows n bs(fun c=>c=ws)pre ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Yhxo e.
Proof.
intros D start U P At Fresh ToE Time Mf Catalog Receipt Seed Sp Low Initial Ptr Gap.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws(fun c=>c=ws)D U P At Fresh ToE Time Mf Catalog Receipt Seed Sp(ex_intro _ ws eq_refl)ltac:(intros c ->;exact Low)Initial Ptr Gap ws eq_refl)as(tx&log&buf&dir&floor&key&storage&_&_&_&_&_&_&_&_&_&Layout&_).
destruct Layout as((hp&os&fs&Hp&_&_&_&Bound&_&Ts&_) &_).
intros t Name h H;rewrite Ts in Name;injection Name as<-.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;exact Bound.
Qed.
Lemma Yhxq {F}(e site:state 64 F)bs tx:YeoI e site ->Yhxo e ->
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->w2n YG<=w2n tx ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->Yax site ->Yb1 e tx/\(forall h,Yo e h ->w2n tx+72<=w2n h).
Proof.
intros((hp&top&Ptr&_) &_&_&_&Keys)Heap Mem Floor Bs Ts Links.
pose proof(proj1(Links bs tx Bs Ts))as Fields.
rewrite(Keys _(or_introl eq_refl))in Ts.
specialize(Heap tx Ts);split;[|exact Heap].
intros spec tab I Slot;apply(Fields spec tab I).
assert(Fit:record_offset spec+8<=72).
{ cbn[tx_rows List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
specialize(Heap hp Ptr).
unfold Yj;rewrite(Mem hp _ Ptr);[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia..].
Qed.
End Q2u.
Module QMn.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY Qdz QtA Qawy QcQ QLX Qr8 QaD Qxm QtH QEX QaH Qa9 Qb4G QaI QaxY Qas QaQ Qbq QaW Qtn.
Open Scope N_scope.
Lemma Yhxr {F}(s:state 64 F)hp r:YaB s hp r ->Yd7 s(Yx r) ->Yan s(Yx r)24(n2w 0).
Proof.
intros(_&_&_&_&_&_&_&_&Shape)Zero.
destruct Shape as[(Lay&_)|(pos&next& (_&root&live&tag& (Tree&_) &Range) &_)].
- destruct Lay as(_&_&_&_&_&_&_&_&_&Count&_);exact Count.
- destruct Tree as(_&_&_&_&_&_& (_&Root) & (_&Alive&_) &_).
unfold Yd7 in Zero;rewrite Zero in Root;injection Root as<-.
pose proof(Range _ Alive)as B;change(0<0<w2n next)in B;lia.
Qed.
Lemma Yhxs {F}(s:state 64 F)tx fresh address tab off:List.Forall2(YaR s tx)tx_rows fresh ->List.NoDup(map Yx fresh) ->Yj s tx 32=Word address ->List.In off[16;48;64] ->Yj s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a/\record_offset a=off/\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32)
|exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];repeat split;discriminate. }
destruct Row as(i&a&A& <- &Diff).
destruct(YDQ _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YDQ _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v&V& (_&Sv) &_).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Definition Yzm {F}(s:state 64 F)tx log:=Yt2 s tx log/\exists rn,FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbH/\
YsE s log(w2n rn)(fun tab _=>exists off,List.In off[16;48;64] /\Yan s tx off tab).
Theorem Yhxt {F}(s:state 64 F)bs pl rows count bo arr tx log builder msg fence first:YcW s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YJ<=w2n tx ->Ybt s log ->storage_before s tx fence ->Yzm s tx log ->exists address,Ybw s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)[].
Proof.
intros Active Base LogBound(Journal&Cap) (address&_& (_&Addr) &EmptyRoot&Low&_)
(History&rn&Count&Limit&Targets).
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybn s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yan s tx 32(Yx outer))in Slot.
assert(address=Yx outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
assert(Zero:Yan s(Yx outer)24(n2w 0))by exact(Yhxr s hp outer(proj1(proj1 Group outer I))EmptyRoot).
assert(Address:w2n log+YJ<=w2n(Yx outer))by lia.
destruct(YeLC s hp outer(proj1(proj1 Group outer I))Zero)as(Row&Empty&Terminal).
assert(Dir:YmL s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
assert(NotOuter:forall i,w2n i<w2n rn ->Yj s(Yg2 log i)0=Word(Yx outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite EqI in Cell;injection Cell as<-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(Yhxs s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yx outer),[];split;[|apply YetJ].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));
[lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&Key&Old&Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y4k s hp _ _ Group)(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_);exact Gr.
- intros p(q&Bad&_);contradiction.
Qed.
End QMn.
Module QcJc.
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
Import Qcf Qaw4 QY Qag QNT QFg QNb Q2B Qan QZ Qbp QaD QtH QkZ QaN Qdu QRk QnD QMn QQe Qa4 QN Qaq Qas QN3 QaQ Qae Qea QaW.
Open Scope N_scope.
Local Definition warm_cut:=before_mark Ym6 Yeb.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qdu.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma Yhxu:List.forallb(Qag.entry_ok journal_key warm_member)(functions guestAst)=true/\
keeps_key journal_key warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yh.
Lemma Yhxv {F}(e site:state 64 F):code e=Yh ->caller_path Ym6 YcP site Yeb e ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key.
Proof.
intros C Path;destruct(YfJ _ _ _ _ _ Path)as(t&Run&E).
rewrite<-(f_equal snd E:globals t=globals site).
exact(Yar _ _(proj1 Yhxu)(warm_cut,e)C(proj2 Yhxu)_ t Run).
Qed.
Theorem Yhxw {F}(e site:state 64 F)tx log:code e=Yh ->caller_path Ym6 YcP site Yeb e ->YeoI e site ->Yb1 e tx ->w2n YG<=w2n log ->w2n log+YJ<=w2n tx ->
(forall h,Yo e h ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->
(forall h,Yo e h ->w2n tx+72<=w2n h) ->Yzm e tx log ->Yzm site tx log.
Proof.
intros C Path((hp&top&Ptr&Last&Grow&Cap) &_&D&B&_)Fields Low Below Keep Bound(Old&n&Count&Room&Targets).
specialize(Bound hp Ptr);specialize(Keep hp Ptr).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite(Yhxv e site C Path).
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yj site(Yg2 log i)off=Yj e(Yg2 log i)off).
{ intros i off Lt Fit.
destruct(Yx5 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YeZm e site tx log hp n top n Ptr Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
+intros off r I S T b len x Seg In.
destruct(YB0 e hp r b len T Seg)as(L&_&H).
pose proof(Yt4 e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YB in In;apply Keep;lia.
+intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
 
Lemma Yhxx {F}(mid e site:state 64 F)tx log:code e=Yh ->caller_path YeE Yeb e(Ydg false)mid ->caller_path Ym6 YcP site(Ydg false)mid ->YeoI e site ->
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Yb1 e tx ->w2n YG<=w2n log ->w2n log+YJ<=w2n tx ->
(forall h,Yo e h ->w2n tx+72<=w2n h) ->Yzm e tx log ->Yzm site tx log.
Proof.
intros C ToE Path Frame Mem Fields Low Before Bound Old.
assert(First:first_before YeE Ym6(Ydg false)=Some Yeb)by(vm_compute;reflexivity).
destruct(YwK YeE Ym6 _ _ _ _ _ Path First)as(other&Head&Tail).
pose proof(YY6 _ _ _ _ _ _ Head ToE)as ->.
exact(Yhxw e site tx log C Tail Frame Fields Low Before(fun h H a=>Mem h a H)Bound Old).
Qed.
End QcJc.
Module QLK.
Import Qaf Q2u.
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
Import Qkg QFg Qan QaD Q6u QaN QQ QRk QnD Qc2 QJ QMn QcJc Qa4 QG Qae Qea Qam.
Open Scope N_scope.
Definition Y4S {F}(start site e:state 64 F)lower:=exists pre mid,reached QG.entry_call start Yai pre/\
evaluate(Qc2.fresh_tx_call,pre)=(None,mid) /\
caller_path YeE Yeb e(Ydg false)mid/\
caller_path Ym6 YcP site(Ydg false)mid/\
lower<=clock e/\Yhxo e/\YeoI e site/\
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
Definition Yhxy {F}(e:state 64 F)tx log:=Yb1 e tx/\(forall h,Yo e h ->w2n tx+72<=w2n h) /\
Yzm e tx log.
Lemma Yhxz {F}(start site e:state 64 F)lower tx log:mapped start ->Y4S start site e lower ->w2n YG<=w2n log ->w2n log+YJ<=w2n tx ->Yhxy e tx log ->Yzm site tx log.
Proof.
intros M(pre&mid&Root&Fresh&ToE&Path&Time&_&Fr&Keep)Low Before(Fields&Bound&Old).
assert(R:reached QG.entry_call start(Ydg false)mid).
{ rewrite Yh9g in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
exact(Yhxx mid e site tx log(YP _ _(YP _ _(proj1 M)_ _ R)_ _(cut_path_reaches _ _ _ _ _ ToE))ToE Path Fr Keep Fields Low Before Bound Old).
Qed.
End QLK.
Module QcJd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.
Import Qag Qax QaJ QaT Qa7 Qmp Qbi Qaf QJ Qb8 QN QG Qne Qij Q8D QUe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Lemma Yhy0 input ctxt s0 k sys ws kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals sys)Yef=Some(ValWord kb) ->Yba start ws/\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws Key.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YfaI input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
rewrite(proj2(Yal _ _(proj1(proj2(proj2 evm_startup_checks)))Yeo st _ sys Cs eq_refl From))in Key.
rewrite Named in Key;injection Key as<-;rewrite Other in Ws;injection Ws as<-;exact Room. }
destruct(Y5G input ctxt s0 k st D Visit)as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.
End QcJd.
Module Qfm.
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
Import list.
Import pan_commonProps.
Import QlS QcI Qjp QhH QbNb QY QaJ Qwo Qb8 QcJd QaR Qas QG Qaxn Qaq Qa6 Qaz QJ.
Open Scope N_scope.
Local Opaque evaluate guestAst.
 
Definition Yto(bs tx msg:word 64)item:=forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\
YV tx 72 c k/\YV msg 176 c k.
 
Definition Ykw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=exists ws item,Yto bs tx msg item/\Ycf s ws bs/\YaC s ws item/\
Y7 s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first).
Theorem Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->Yak bs tx/\ exists ws item,w2n ws<=w2n bs/\Yba start ws/\
w2n kb+128<=w2n ws/\Yto bs tx msg item/\Ycf s ws bs/\
YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first/\
(forall b len,YnZ ws item b len ->YV b len bs 80).
Proof.
intros D start Site(ws&item&Loc&Placed&Cache&Group)Kb.
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(Yhy0 input ctxt s0 k s ws kb D Site Name Kb)as(Work&PW).
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(KeyLo&KeyHi).
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YnZ ws item b len ->w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(YRp s top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
split;[exact(conj KeyLo KeyHi)|].
assert(Low:w2n ws<=w2n bs)by lia.
exists ws,item;refine(conj Low(conj Work(conj PW(conj Loc(conj Placed _))))).
split.
- refine(YPq s ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YV;lia.
+intros b len R;specialize(Band b len R);unfold YV;lia.
- intros b len R;specialize(Band b len R);unfold YV;lia.
Qed.
End Qfm.
Module QcJe.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzF Qa2 QU QZ QbD QQ QFP Qwh Qb3r QaR QN Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem Yhy1 {F}(s t:state 64 F)packet rv bs tx msg fence first owns bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->Ybh s ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->evaluate(Ys6,s)=(Some(panSem.Return rv),t) ->Yax s ->Yax t.
Proof.
intros Owned End M Out Empty AfterMsg Tables Run.
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k 5)Ys6(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YWh ->scalar_field[]e).
{ intros d e I;cbn[YWh List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRh YWh s t packet rv Out Empty Fields Run)as(_&Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YWh List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yq in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(Yf3e s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top(N.le_refl _)AfterMsg(or_introl Owned)_ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End QcJe.
Module QcJf.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa2 QU QZ QQ QmJ QFP Qwh Qc0 QaR QN Qae Qbo Qcu Qauw Qaut.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yhy2 {F}(s t:state 64 F)bs tx msg fence first hp stop owns:YaT s bs tx msg fence first owns ->table_heap_frame s t hp stop ->Yax s ->Yax t.
Proof.
intros Group[H P A Span B T D E Keep].
pose proof Group as(h&_&_&_&Heap&_&_&_&_&_&Msg&Bound&_).
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as<-.
exact(Yf3e s t bs tx msg fence first hp stop owns hp 0(YAE s bs tx msg fence first owns Group)H P(proj1 Span)ltac:(lia) (or_intror eq_refl)B T D E(fun a Bound _=>Keep a Bound)).
Qed.
Theorem Yhy3 {F}(s t:state 64 F)packet rv bs tx msg fence first(owns:word 64->N->Prop)bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->evaluate(YkN,s)=(Some(panSem.Return rv),t) ->Yax s ->Yax t.
Proof.
intros Owned End M Out AfterMsg Tables Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k 5)YkN(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeFn s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(Yf3e s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top(N.le_refl _)AfterMsg(or_introl Owned)_ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End QcJf.
Module Qko.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import QaB QayW QT Qag Qav QUe QaJ QaT Qaj Qa7 QeB Qdl Qmp Qbi QfS Qcd QaN QQ Qab Qe8 Qc9 Qaf QJ QfC QbE QbC Qaa Q8D QN QG Qda Qam Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition Yhy4 {F}(s:state 64 F):=exists bs key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yef=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem Yhy5 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_state_init)s ->evaluate(Yi guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Yhy4 t.
Proof.
intros M Base Site Run;set(root:=Yi guestFn_state_init)in*.
destruct(YgK _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(A:reached QG.entry_call start(Yls(strlit "bs")80)u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(YeYV start u(Yls(strlit "bs")80)M Base eq_refl A)as(ws&BaseW&AlW&_&W&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaD(Yls(strlit "bs")80)YBc u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ysx u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrC _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact BaseW|];split;[exact AlW|];split;[rewrite Gl,(Yar _ _(proj1 block_pointer_after_init) (YBc,mid) (proj1(YQ _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yar _ _(proj1(proj2(proj2 evm_startup_checks))) (YBc,mid)(proj1(YQ _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
Theorem Yhy6 input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->Yhy4 st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkH _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Yhy5 start _ _ _ M(Yae _ _ _ D)E Run).
Qed.
Theorem Yjv input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yhy4 s.
Proof.
intros D start Site;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yhy6 input ctxt s0 k st D Reach)as(bs&ws&BaseW&Al&B&W&Room).
pose proof(YP _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact BaseW|];split;[exact Al|];split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yal _ _(proj1(proj2(proj2 evm_startup_checks)))Yeo st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qko.
Module QLY.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import QQK Qag QaJ QaT Qa7 Qmp Qj5 Qbi Qcz Qc9 Qaf QJ Qaa Qjg QN QG Qii.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Yhy7 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys p u ->Ycvj u YaH 64.
Proof.
intros D start Root Later;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycx2 input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Lemma YBN {F}(s t:state 64 F)p:code s=Yh ->reached YA s p t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C Path.
exact(proj2(Yal _ _(proj1 block_pointer_after_init)YA s p t C
ltac:(vm_compute;reflexivity)Path)).
Qed.
End QLY.
Module QcJg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaA Qb5 QY QT QBQ QU QdI FirstDirectRows Qvl QCy QZ Qap QQ Qa6 QgH Qaw QaC Qac Qby Qoy QaI Qav4 QN Qaq Qas Qaz Qbv QFs QaQ Qae Qay.
Import QzJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Definition Yhy8(bs msg ptr:word 64):=ptr=(msg+n2w 32)%w \/ (88<=w2n ptr/\w2n ptr+8<=w2n bs).
Lemma Yhy9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o spec tab key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall ptr,Yhy8 bs msg ptr ->memory t ptr=memory s ptr.
Proof.
intros R Member Field M T K V Run ptr Protect.
destruct(YeGN s bs pl rows n bo arr tx log builder msg fence first
o spec tab R Member Field)as(hp&row&Hp&Hi&Address&Ready&Apart&Bounds).
subst tab.
pose proof R as(h&_&_&_&H&_&_&_&_&FM&Top&Fit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct Protect as[->|[Low High]].
2:{ assert(Older:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Older)as(Lb&Sz&HiB).
refine(Ykr s t hp row key value ret Ready Hp Hi M T K V Run(n2w 88)_ ptr Lb Sz HiB(proj1(Yfk _ _)Apart _ _ Older)_).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo&Size&End).
assert(Cell:YB fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(Ykr s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End(proj1(Yfk _ _)Apart _ _ Own)Cell).
Qed.
Lemma YhyA {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->forall ptr,Yhy8 bs msg ptr ->memory t ptr=memory c ptr.
Proof.
intros M Fr Ev Sk Links Order Rx Run ptr Protect.
pose proof(proj1 M)as C.
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Rx as(h&_&_&_&_&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof Fr as(EvLo&EvHi&_);change scratchEnd with 2965299200 in EvHi.
change(w2n h<=scratchStart)in Hy.
destruct Order as(KL&KH).
assert(Lw:w2n(YE bs)+52<=w2n(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Lm:forall i,i<=176 ->w2n(YE bs)+52<=w2n(msg+n2w i)%w)by(intros i I;rewrite Yq by(pose proof(w2n_lt first);lia);lia).
assert(Link:Yaa(memory x1)ev 176=Yaa(memory x1)msg 160).
{ change(memory x1)with(memory z1);unfold Yaa;rewrite !U1 by(right;first[exact Lw|apply Lm;lia]);exact(proj2 Links). }
assert(Field:Yj e msg 160=Word tab)by exact(Y8U x1 _ _ tab Slot Link).
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
pose proof(Yhy9 e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)tab _ _ v2 Re warm160 Field Me T K V Run2 ptr Protect)as Keep.
unfold Yj in*;rewrite(f_equal memory Final:memory(YcQ c u1(strlit "k"))=memory u2),Keep.
destruct Protect as[->|[Lo Hi]].
- exact(U1 _(or_intror(Lm 32 ltac:(lia)))).
- apply U1;left;lia.
Qed.
Lemma YhyB {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yj t msg 32=Yj c msg 32.
Proof.
intros M Fr Ev Sk Links Order Rx Run.
exact(YhyA c t bs pl rows n bo arr tx log builder msg fence first ev v M Fr Ev Sk Links Order Rx Run _(or_introl eq_refl)).
Qed.
End QcJg.
Module QcJh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGo Qjp QIx QbTq QbZK QbTt QbTu QbZI QbZJ QT Qa2 Quw FirstDirectRows Qvl Qap Qh2 Qet QdE QQ Qa6 QmA Qbb Qs4 Q5I Qab Qao QJ Qac Qah QcJg QaI QN SiteTracker Qaz Qbv Qea Qad.
Import Q9Q Qbgh.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YhyC {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall u site args,lreach opcode h site u ->YN site(strlit "warm_storage_key")args ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
YbG u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
exists c d,Ydc u bs pl rows n bo arr tx log builder msg fence first ev c d) /\
(forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
YbG x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,Ygz h bs addr ->Ygz x bs addr) /\site=YoR/\Yfx h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
set(P:=fun u:state 64 F=>(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Yfx h u tx msg/\
YbG u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
forall addr,Ygz h bs addr ->Ygz u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(Sl&E&R&Cu&K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(YgG h u z tx msg R(Ygw u z tx msg Eq))|].
split;[exact(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YhU u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj(Ygw h h tx msg eq_refl)(conj Ch(fun addr A=>A))))]).
set(Q:=fun u:state 64 F=>P u/\exists c d,Ydc u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(Prior&c&d&L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(Yol u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F),
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~YgK3 ev ptr ->memory z ptr=memory u ptr) \/YdH u z(w2n kb)32 \/YdH u z(w2n(YE bs))52) ->forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite<-(Prior ptr L H).
- apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YN q f argv ->prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z/\(forall c d,Ydc u bs pl rows n bo arr tx log builder msg fence first ev c d ->exists c' d',Ydc z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(Sl&E&R&Cu&K).
destruct(YIl h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Ygni u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu Gl D B)as(Rz&_&_&Kz&Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split.
+split;[exact(PrefixSlab u z Sl Eff)|].
exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(YgG h u z tx msg R Rz)(conj Cz(fun addr A=>Kz addr(K addr A))))).
+intros c d Lu.
assert(Tables:Yao z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
exact(YgK4 u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlF opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as(Pu&c&d&Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz&Lz).
exact(MoveQ z(Yl z)eq_refl(conj Pz(Lz c d Lu))). }
split.
{ intros u site args At Here.
pose proof(YgJw h u Q site args(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls At Here)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as((_&E&_&Cu&_) &L).
exact(conj E(conj Cu L)). }
assert(Whole:YlF opcode h P YZ1).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
unfold YZ1 in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yl z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(Sl&E&R&Cu&K).
pose proof(YgJw h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as(_&c&d&Rm& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv7)as ->.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Ygng en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yiv u en fl ev c d eq_refl Car)L Order(YcK u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run)as(Rz&_&_&Kz&Cz).
apply(Move z(Yl z)eq_refl).
split.
{ intros ptr Lo Hi;assert(LowPtr:88<=w2n ptr)by lia;rewrite<-(Sl ptr Lo Hi).
exact(YhyA en z bs pl rows n bo arr tx log builder msg fence first ev v Mu Fr E(All q u Visit)L Order(YhM u en _ _ _ _ _ _ _ _ _ _ _ _ Rm eq_refl eq_refl eq_refl eq_refl)Run ptr(or_intror(conj LowPtr Hi))). }
split;[exact(eq_trans(YbI(strlit "ev")_(Ybx _ 8)_ ProofBatch0096.QbZK.warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(YgG h u z tx msg R(YgG u en z tx msg(Ygw u en tx msg eq_refl)Rz))
(conj Cz _)).
intros addr A;exact(Kz addr(YhU u en bs addr eq_refl(K addr A))). }
intros x site args At Here.
destruct(YgJy h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Whole At Here)as(End&Shape).
destruct(Move(Yl x)x eq_refl End)as(Sl&_&Rx&Cx&Kx).
exact(conj Sl(conj Cx(conj Kx(conj Shape Rx)))).
Qed.
Theorem YhyD {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
YbG x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,Ygz h bs addr ->Ygz x bs addr) /\site=YoR/\Yfx h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
exact(proj2(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Ch)).
Qed.
End QcJh.
Module QcJi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbgV QGo Qjp Qbgh Qb6 QbTq QbZK QbTt QbTu QbN7 QT Qa2 Quw Qvl Qap Qh2 Qet QdE QQ Qa6 Qab Qao Qac QcJh QiI QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem YhyE {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Yb8 h(set_locals ls(dec_clock x))bs tx msg fence first.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache x site args ls Lex Here.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Yb8 h u bs tx msg fence first).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(YeO h u z bs tx msg fence first R(Ya4 u z bs tx msg fence first E)). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Whole:YlF opcode h P YZ1).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Ru).
apply(Move z(Yl z)eq_refl).
unfold YZ1 in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIl h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[now rewrite G|].
refine(YeO h u z bs tx msg fence first Ru _).
refine(YJp u z kb bs pl rows n bo arr tx log builder msg fence first(Ru _(proj1 Links))Low Fit Order G D B _).
intros ptr Small A Z;destruct Eff as[S|[Early|Key]].
+apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);change scratchStart with(w2n Yz)in H;lia.
+exact(Early ptr A).
+exact(Key ptr Z).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv7)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbI(strlit "ev")_(Ybx _ 8)_ ProofBatch0096.QbZK.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(Ygnf en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yiv u en fl ev c d eq_refl Car)L Order(YcK u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YJp u e kb bs pl rows n bo arr tx log builder msg fence first(Ru _(proj1 Links))Low Fit Order G D B(fun ptr _ _ Z=>W ptr Z))as PreE.
refine(YeO h u z bs tx msg fence first Ru _).
refine(YeO u e z bs tx msg fence first PreE _).
refine(YeO e t z bs tx msg fence first _(Ya4 t z bs tx msg fence first Exit)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij e bs tx msg fence first base X(PreE _(Ru _(proj1 Links)))RX)as Tables.
apply(YdY t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YfyQ e t bs tx msg fence first d top _ _ rv Ow BsR TxR MsgR Me Tables(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgJy h x P site args(proj1 M)(Move h(Yl h)eq_refl(conj Ev(fun _ A=>A)))Whole Lex Here)as(End&_).
exact(proj2(Move(Yl x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcJi.
Module QcJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qhe Qb6 QbZe QbTa QDN QbTJ QY QU Qr8 QaD QEX QDL QQ Qac Qaws QGS Qawg QCX Qas Qax3 Qawr QEg Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YhyF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items in
mapped s ->R s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\Yl en=Yl s/\mapped en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros R M Rs Before After Addr Key Table Run.
pose proof Rs as(reg& (count&Count&Cap& (hp&outer&registry&Eq&Grow&Id&Live&Ptr&Keys&Inner)
&Targets&_&_&_&Cover) &Low).
subst address.
pose proof Live as(_&_&_&_&_&_&_&_& (Row&_) &Owned).
destruct(YeKu s t hp outer registry target ret M Row Owned Table Addr Run)as(en&fin&Frame&Exit&Loc&Body&Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(Yl en));now rewrite Frame|].
split;[exact(YcN s en bs pl rows n bo arr tx prior log kb(Yx outer)builder msg fence first lo items Before After Frame Rs)|].
split;[unfold Ya;rewrite Loc by discriminate;exact Addr|].
split;[unfold Ya;rewrite Loc by discriminate;exact Key|].
split;[unfold Ya;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold YFS.
assert(J:YsE s log(w2n count)(Ywg s tx(Yx outer)registry)).
{ intros i I;destruct(Targets i I)as(tab&key&old&A&B&C&T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _(conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals s);exact Count.
- exact(YeLX s en tx hp log kb outer registry Frame Live).
- change(YsE(Yl en)log(w2n count)(Ywg(Yl en)tx(Yx outer)registry));rewrite Frame;exact J.
- change(Yxz(Yl en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(Yk1(Yl en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(YWE(Yl en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
Theorem YhyG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros M R B L A Addr Key Table Pos Run.
destruct(YhyF s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
assert(Keep:Yj fin msg 32=Yj en msg 32).
{ refine(proj1(proj2(YgVu en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
Me Re Selected B L A Ad K T _ Update))).
destruct Pos as[Created|Pos];[left|now right].
exact(Yca s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created). }
unfold Yj in*;rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
End QcJj.
Module QcJk.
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
Import Qhe QbZd Qb6 Qc7x QY QU Qr8 QaD QQ Qb9 QcJj QaR Qaq Qas Qawr QaQ Qbq QaW Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YhyH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X ->
(forall q,List.In q items ->Yaw X q) ->forall base len watch,X base len ->w2n msg+176<=w2n base ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(YhyF s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhaU en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya4 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ destruct RX as(_&_&_&_&_&_&_&_&TF&FM&_);right;lia. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgVs en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya4 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QcJk.
Module QcJl.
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
Import list.
Import pan_commonProps.
Import Qhe Qc7v QKS Qb6 QDN QbTJ QT QU FirstDirectRows Qan Qr8 Qaj QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ QeI Qac QcJk Qaa QaI QaR QN Qaq Qas QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Definition YhyI {F}(s:state 64 F)msg watch:=exists bs pl rows n bo arr tx log builder fence first target kb X base len,Y7 s bs tx msg fence first X/\X base len/\w2n msg+176<=w2n base/\YB base len watch/\
Yao s bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
Ya s(strlit "addr")target/\Ya s(strlit "key")kb/\
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(Yi guestFn_get_account_optional)account ->Yl account=Yl s ->Ya account(strlit "addr")target ->evaluate(Yi guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->exists prior address lo items,(forall q,List.In q items ->Yaw X q) /\
Ybw after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem YhyJ input ctxt s0 k lower s t msg watch ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YhyI s msg watch ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t watch=memory s watch.
Proof.
intros D start Visit U P(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&target&kb&X&base&len&RT&Own&High&Cell&Tables&Sponge&B&L&Addr&Key&Route&Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
destruct(Post account after v At Entry Arg Read)as(prior&address&lo&items&Away&Ra).
pose proof(YhM s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Both:Yk6 account after bs tx msg fence first(fun _ _=>True) /\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca(YdO s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhaR(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split;[exact Pass|left].
apply(Yca after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split;[|right;exact Pos].
exact(YhaQ(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Ta). }
destruct Both as(Pass&Pos).
destruct(Pass X(Ya4 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s),
<-(Keep base len watch Own I High Cell),<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(YhyH en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X
Me Re B L Ad K Ox Pos Tail(Ya4 after en _ _ _ _ _ Frame X RaX)Away base len watch Own High Cell).
Qed.
End QcJl.
Module QcJm.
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
Import QaA QY QT Q2P QU QZ QaD QgU QQ Qab QJ Qac Qb2y Qkt Qi5 Qoy Qb00 QaI QaR QN Qaq Qas QaQ Qae Qbq QaW Qad Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\w2n msg+176<=w2n b/\YB b len addr.
 
Definition journal_word {F}(s:state 64 F)bs tx log msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\(w2n msg+176<=w2n b \/
(w2n(YE bs)+64<=w2n b/\YV log YJ b len)) /\
YB b len addr.
Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YQ4 s t hp stop log ->journal_word s bs tx log msg fence first addr ->journal_word t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(YqH s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YVB s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YB in Cell;apply W;[left;lia|].
destruct L as[L|(_& [A|A])];lia.
Qed.
Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:journal_word s bs tx log msg fence first addr ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybn s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ykr s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(Yfk _ _)Apart _ _ Own)Cell).
- apply(YvN s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YB,YV in*;lia.
Qed.
Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YDE root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yecx root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End QcJm.
Module QcJn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QcJg Qa3 Qap QaW QgH.
Import QaA Qbe QbEl Qbd QY QT QBQ QU Qhv FirstDirectRows Qb9C QzE Qvl QZ Qh2 QQ Qa6 Qab Qj0 QiF Qao QJ Qah Ql7 QzI Qoy Qjq Qbh QaI QN Qaq Qas QnQ QvT SiteTracker Qaz Qbv QaQ Qae Qfv Qbq Qad.
Import QaR Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Definition YhyK {F}(s:state 64 F)(watch:word 64):=exists hp bs q,Yo s hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
Yj s bs 72=Word(Yx q) /\table_stride q=24/\
(exists base len,88<=w2n base/\24<=len/\w2n base+len<=w2n hp/\
YB base len watch/\
YnJ base len(Yx q) (array_keys(table_arrays_at q)) (array_nodes(table_arrays_at q))
(array_order(table_arrays_at q)) (YcX(table_arrays_at q)) (table_stride q)) /\
Ybd s hp q.
Definition YhyL {F}(s:state 64 F)bs tx msg fence first addr:=exists owns base len,Y7 s bs tx msg fence first owns/\
owns bs 80/\owns base len/\YB base len addr.
Lemma YhyM {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->YhyL s bs tx msg fence first(msg+n2w 32)%w.
Proof.
intros R;pose proof R as(hp&_&_&_&_&_&_&_&_&FM&MF&FH&_).
exists(YS bs pl rows n bo arr tx log builder fence first),fence,(w2n first-w2n fence).
split;[exact R|split;[left;left;left;auto|split;[right;auto|]]].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YhyN {F}(s t:state 64 F)bs tx msg fence first tab key value ret addr:YhyL s bs tx msg fence first addr ->Yj s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YhyK t addr/\memory t addr=memory s addr.
Proof.
intros(owns&firstB&sizeB& (hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Block&Region&AtAddr)Slot M T K V Run.
destruct(Ybn _ _ _ _ YaF Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybn _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yj s tx 24=Word(Yx r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yj s bs 72=Word(Yx q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yx r<>Yx q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &Clear).
destruct(YoX s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
pose proof(Ykr s t hp r key value ret Ready H Lim M T K V Run)as Keep.
destruct(Bounds _ _ Region)as(LoB&SzB&EndB).
split.
2:{ exact(Keep firstB sizeB addr LoB SzB EndB(proj1(Yfk _ _)Apart _ _ Region)AtAddr). }
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")Yw1));exact Bs|].
split.
- destruct(Bounds _ _ Block)as(A&B&C).
unfold Yj in*;rewrite(Keep bs 80 _ A B C(proj1(Yfk _ _)Apart bs 80 Block));[exact Field|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split].
{ exists firstB,sizeB;split;[exact LoB|split;[exact SzB|split;[lia|exact(conj AtAddr(proj1(Yfk _ _)Clear _ _ Region))]]]. }
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YlA s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(Ycw s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(Yfk _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example receipt_mark_shapes:sget(QiF.params(strlit "htab_set"))(strlit "key")=Some One/\
sget(QiF.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhyO {F} {watch:word 64}(s t:state 64 F):YhyK s watch ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YhyK t watch.
Proof.
intros(hp&bs&q&H&L&B&G&Str&Region&Low&Width&Wide&Rep)Mem Gl D End.
exists hp,bs,q;unfold Yo,Yj in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|split;[exact Region|]]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(YlA s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma YhyP {F}(x z:state 64 F)bs tx msg fence first addr:mapped x ->YhyL x bs tx msg fence first addr ->evaluate(Yf5Q,x)=(None,z) ->YhyK z addr/\memory z addr=memory x addr.
Proof.
intros M R Run.
pose proof R as(owns&base&len&RT&Block&Region&Cell).
pose proof RT as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeXr x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvl.YeZ0)as ->.
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YhyL en bs tx msg fence first addr).
{ exists owns,base,len;exact(conj(Ya4 x en bs tx msg fence first eq_refl owns RT)
(conj Block(conj Region Cell))). }
destruct(YhyN en y bs tx msg fence first tab key value v addr
Re Slot M T K V Body)as(State&Keep).
split;[exact(YhyO y(set_locals(locals x)y)State eq_refl eq_refl eq_refl eq_refl)|exact Keep].
Qed.
Lemma YhyQ {F} {watch:word 64}(x z:state 64 F)v:mapped x ->YhyK x watch ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros M(hp&bs&q&H&L&Bs&Cell&Str& (base&len&Lo&Sz&Top&Own&Clear) &Ready)Run.
cbn[Yi guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeZ1 _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeXr x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvl.YeZ0)as ->.
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybd(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(YlA x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(Ykr(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body base len _ Lo Sz Top Clear Own).
Qed.
Lemma YhyR {F} {watch:word 64}(x y:state 64 F)p:code x=Yh ->YhyK x watch ->YlJ(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yh/\YhyK y watch.
Proof.
intros C Ready Check Run.
pose proof(Yf7 _(YbV 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(YhyO x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YhyS {F} {watch:word 64}(x y:state 64 F)dst args:code x=Yh ->YhyK x watch ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yh/\YhyK y watch.
Proof.
intros C Ready Run.
destruct(Yrh _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(YbV 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(YhyO x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YhyT {F}(u y:state 64 F)addr p args:code u=Yh ->YhyK u addr ->lreach YBs u p y ->YN p(strlit "record_pre_state_read")args ->YhyK y addr.
Proof.
intros Cu U L Here;cbn[YBs Yfz Yi guestFn_get_storage body]in L.
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(YhyO u x2 U Me Gl D B)as U2.
change(code x2=Yh)in C.
do 3(apply YeD in L;destruct L as[[E0 _]|[L|(next&Run&L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply YmK;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YhyS _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(YhyR _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YeXt _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> &_).
exact U2.
Qed.
End QcJn.
Module QcJo.
Import QaA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Import QbgV QaR Qb6 QcJm Qaq Qbb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import QbEi Qvl Qay Qamr QaC.
Import ListNotations.
Import QbEj Qab Qav4 QLr QdI Qad QzI Qh2 QvT QCy FirstDirectRows Qap Qb5 Qar.
Import Qah QbEk QbBg QdN QhC Qbe Qbn Qaa Qa2 Qg2.
Import QcJn QbEl QbHc QY QBQ Qac QZ Qbh QFs.
Definition YhyU {F}(s:state 64 F)(watch:word 64):=forall site x args b ls rt z v,lreach Yfz s site x ->YN site(strlit "ws_get_storage")args ->QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Definition YhyV {F}(s:state 64 F)(msg:word 64):=YhyU s(msg+n2w 32)%w.
Lemma storage_suffix_word {F}(s mid last:state 64 F)watch ret:mapped s ->YhyK mid watch ->YhyU s watch ->lreach Yfz s YBs mid ->evaluate(YBs,mid)=(Some(panSem.Return ret),last) ->memory last watch=memory mid watch.
Proof.
intros M State World Reach Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>memory x watch=memory mid watch).
assert(Same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H;unfold P;rewrite(f_equal fst D:memory y=memory x);exact H. }
refine(YfJh YBs mid P Same YfaZ _ Mm storage_read_checked
_ last eq_refl Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow.
assert(Full:lreach Yfz s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(Yc2 _ _ _ _(proj1 M)Full)as C.
unfold YfaZ in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/YfaY f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
unfold P in H|-*;rewrite<-H.
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:YeH f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Writer as[->| ->];[|exact(World site x args b ls rt z v Full Here En Body)].
pose proof(YhyT mid x watch site args(proj1 Mm)State At Here)as Q.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Full))as Mx.
assert(Fn:FLOOKUP Yh(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yi guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
exact(YhyQ(set_locals ls(dec_clock x))z v Mx(YhyO x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body).
Qed.
Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n(YE bs)+52<=w2n watch ->
(forall x,Yao x bs pl rows n bo arr tx log builder msg fence first ->globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->YdH s x(w2n(YE bs))52 ->YhyL x bs tx msg fence first watch) ->YhyU s watch ->evaluate(Yfz,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB _ s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDa)as ->.
pose proof(YhM s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHe(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v(proj1 M)Sk Order Rc Body)as Rz.
destruct(Yjw(set_locals ls(dec_clock s))z _ v(proj1 M)Sk Fit Body)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
pose proof(YhM z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
destruct(YhyP x mid bs tx msg fence first watch Mx(Arm x Rx G D B Words)Mark)as(State&Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_intror Above)).
Qed.
Theorem YhyW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->YhyV s msg ->evaluate(Yfz,s)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros M R Sk Order World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w ret
M R Sk Order _ _ World Run).
- rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia.
- intros x Rx _ _ _ _;exact(YhyM x _ _ _ _ _ _ _ _ _ _ _ _ Rx).
Qed.
Theorem YhyX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->216<=w2n bs ->packet_word s bs tx msg fence first watch ->YhyU s watch ->evaluate(Yfz,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Floor(owns&base&len&RT&Own&High&Cell)World Run.
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first watch ret M R Sk Order _ _ World Run).
- destruct R as(hp&_&_&_&_&_&_&_&TF&FM&_).
destruct Order;unfold YB in Cell;lia.
- intros x Rx G D B W.
pose proof(YJp s x(n2w 88)bs pl rows n bo arr tx log builder msg fence first R(N.le_refl 88)Floor Order G D B(fun p _ _ H=>W p H)owns RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/owns p n),base,len.
split;[exact(Yij x bs tx msg fence first base_regions owns Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
Qed.
End QcJo.
Module QRL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.
Import QT Qag Qax QaJ QaT Qa7 Qmp QlU Qbi QOh QdD Qcz Qai QaWw Qaf QJ Qb8 Qcn Qaa Qjg QN QG Qne Qb3P Qae Qad QCP QcF Qii.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yh.
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Theorem YhyY input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Visit)Stable Route)).
exact(Y3n input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:keeps_key(strlit "ws")Ynm root_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhyZ input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys root_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo en base ->w2n hp<=w2n base<=w2n Yz ->Yba start ws ->YbX en hp ws item ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yo last stop/\ w2n base<=w2n stop<=w2n Yz/\ YbX last stop ws item/\
(forall lo hi,YFJ en ws hp lo hi ->YFJ last ws hp lo hi) /\
YV3 start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YP _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(YhyY input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yhw root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yar _ _(proj1 decoder_keeps_ws) (root_read,en)Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YV3 start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YDL en last addr ret Ce);[|exact Run].
exact(YD1 input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YB8 en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Ycph en last ws hp lo hi Forest WsKeep Keep).
Qed.
End QRL.
Module QcJp.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QbMU QbMS QT Qou QRL Qax Qan QaJ Qaj Qbj QQ Qab Qai Q2M Qaf QfZ QJ QaV Qb8 Qac Qaa QN QG QbMT Qaqh Qaxu QbHa Qae Qad QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YEn;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycq=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
 
Theorem Yhya input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq before ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo before h ->w2n h<=w2n Yz ->YbX before h ws item ->lower<=clock(snd(evaluate(Ycq,before))) ->reached Ycq before YvT cache ->exists h',Yo cache h' /\YbX cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YxW,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yh)by exact Cb.
unfold YxW in Tail,R1;cbn[Yi guestFn_ws_get_storage body]in Tail,R1.
 
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfwg f=true)by(vm_compute;reflexivity);exact(Yer _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yi guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))before(Yi guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(Yn _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(YhyZ input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(Yn _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(YwO before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yh)by exact(proj1(YQ _ _ _ _ RootRun Me0)).
 
destruct(Ya2 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfwg f=true)by(vm_compute;reflexivity);exact(Yer _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yh(strlit "memeq")=Some(ps,(Yi guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(Y09 e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yh).
{ change(code(Yl u2)=Yh);change(code(Yl z2)=Yh);rewrite EqFr;exact Cu1. }
 
destruct(Ya2 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yh=>change(code z=Yh);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Yfwi _ _ _ _ Skip)as Same;subst w end.
 
destruct(Ya2 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yh=>change(code z=Yh);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfwg f=true)by(vm_compute;reflexivity);exact(Yer _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya2 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yo ?c _/\_=>assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);exists stop;split;[change(Yo(Yl c)stop);rewrite F0;exact Hz|exact(YwO z0 c stop ws item F0 Wz)]end.
- exfalso;unfold YvT in E5;cbn[Yi guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(Yfwh _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yh=>change(code z=Yh);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
Theorem Yhyb input ctxt s0 k sys h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yfws start h ->Yfwd h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Yfwr h en(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))Cache)as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(Yn _ _ _ _ _ _ At Mark)as Site.
destruct(Yhya input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QcJp.
Module QcJq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaeL Qarq QT Qag Qaxt QcJp Qav Qan QaJ Qaj QaP Qvu QQ Qcz Qab Qai Q2M Qaf QfZ QJ Qb8 Qoy Qaa Qjg QN Qaq Qas QG Qark Qarp Qars QbHa Qarj Qaro Qc1 QlG Qae Qad QcF Qii QdR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=Ycq.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Example suffix_keeps_nibble:keeps_key YaH Ys1 body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhyc input ctxt s0 k sys s entry t rv nib cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo s cap ->w2n cap<=w2n Yz ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n/\YB b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YEI s regions ->reached body s YxW entry ->evaluate(YxW,entry)=(Some(panSem.Return rv),t) ->lower<=clock(snd(evaluate(body,s))) ->memory t a=memory entry a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Enter Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdKY body s(YiE a(memory entry a))Ye7F 14 YxW C _ ltac:(vm_compute;reflexivity)entry t rv Enter Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory entry a);change(memory en a=memory entry a)in Earlier;rewrite<-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(Ywm _ _ _ _ Here)as Time.
unfold Ye7F in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yi guestFn_htab_set).
destruct(Ye7E s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yph YbjK body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ykr en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(Yfk _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yi guestFn_decode_account_from_leaf).
exact(Ye6x start s en z cap a lower val M Base Root U P(YZG _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yi guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye6w en z nib a val(YP _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yi guestFn_keccak256).
exact(Ye76 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yi guestFn_decode_witness_to_mpt).
exact(Ye6u start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yi guestFn_rlp_validate_items).
exact(Ye6v start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
Theorem Yhyd input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo s hp ->w2n hp<=w2n Yz ->Yba start ws ->YbX s hp ws item ->Yaw X item ->lower<=clock(snd(evaluate(Ycq,s))) ->YEI s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YeOX start s X lower M(Yae _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yhya input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yx item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QcJq.
Module QcJr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbMV QbEl QRL Qci QzE Qan QaJ QZ Qh2 Qai Q2M Qaf Qao QJ QaV Qb8 QcJo QcJq Qaa QN Qaq Qas SiteTracker QG QbHa Qae Qad QcF.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Local Example world_unique:List.filter world_mark(subs Yfz)=[Ycq].
Proof. vm_compute;reflexivity. Qed.
Definition Yhye(msg b:word 64)(n:N):=b=msg/\n=176.
Definition Yhyf {F}(start s:state 64 F)(msg:word 64):=exists ws item hp,Yba start ws/\
Yo s hp/\w2n hp<=w2n Yz/\YbX s hp ws item/\
w2n ws<=w2n msg/\w2n msg+176<=w2n hp/\Yaw(Yhye msg)item.
Import QY QbEj QbI2.
Definition Y86(base:word 64)(len:N)(b:word 64)(n:N):=b=base/\n=len.
Definition watched_cache {F}(start s:state 64 F)base len watch:=YB base len watch/\24<=len/\
exists ws item hp,Yba start ws/\
Yo s hp/\w2n hp<=w2n Yz/\YbX s hp ws item/\
w2n ws<=w2n base/\w2n base+len<=w2n hp/\Yaw(Y86 base len)item.
Lemma Yhyg {F}(start x:state 64 F)msg:Yhyf start x msg ->watched_cache start x msg 176(msg+n2w 32)%w.
Proof.
intros R;split;[|split;[lia|exact R]].
destruct R as(ws&item&hp&_&_&_&_&_&Top&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->watched_cache start x base len watch ->QJ.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YxW,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached Ycq x YxW(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell&Size&ws&item&hp&Work&H&Hi&Ready&Lo&Top&Apart).
pose proof Work as(Floor&_&_&nib&K&Nk).
pose proof(YhyY input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(Ycq,x))))by exact(N.le_trans _ _ _ Cut(YaO _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as[A B].
refine(Yhyc input ctxt s0 k sys x(set_locals ls(dec_clock x))z v nib hp watch lower(Y86 base len)D Sys Here U P H Hi(eq_trans Key K)ltac:(lia)ltac:(lia)_ _ Enter Run Time).
- exists base,len;change(w2n YG)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[lia|exact(conj Size Top)].
- exact(Yhyd input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.
Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->watched_cache start x base len watch ->evaluate(Ycq,x)=(Some(panSem.Return val),t) ->memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")
[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(YwB _ x x t _ _ _ _ _ val(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&_&End& ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.
Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->
(forall x,lreach Yfz s Ycq x ->watched_cache start x base len watch) ->YhyU s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=Ycq).
{ assert(In:List.In p(List.filter world_mark(subs Yfz))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[YN YZH]in Call|-*;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Here.
destruct Call as(_&Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut(Cache x L)En Run).
Qed.
Theorem Yhyh input ctxt s0 k lower sys s msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->
(forall x,lreach Yfz s Ycq x ->Yhyf start x msg) ->YhyV s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176(msg+n2w 32)%w D Sys At U P Cut(fun x L=>Yhyg _ _ _(Cache x L))).
Qed.
End QcJr.
Module QcJs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qmd QT Qax QcG Qfl QfE Q2M Qao QJ QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import list.
Import QbTA QbEl Qjp QZ4 QcI QcJo QcJr QaJ Qai QG Qb8 Qas Qa6 Qbv Qaz QY QQ Qaj Qab Qaa SiteTracker QaI Qd6.
Import ListNotations.
Theorem Yhyi {F}(s en:state 64 F)hp:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->reached Yfz s Ycq en ->exists top,Yo en top/\w2n hp<=w2n top<=w2n Yz.
Proof.
intros C H Lim At.
assert(Check:excludes_site Yl1 Ymb Yfz=true)by(vm_compute;reflexivity).
refine(Ynf Yfz s(w2n hp)C _ YgIo YgIp
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent.
Qed.
Import Qaq QcJm QaR QZ.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n base ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->YB base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->YhyU c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(Yfan c y ws item bs pl rows n bo arr tx log builder msg fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")]M Key(Yfap c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache)Sk Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Ready).
destruct R as(H&_&Lim&_&_&_&Size&First&_).
destruct(Yhyi c y hp(proj1 M)H Lim(Yac _ _ _ _ Inside))as(top&Ptr&Grow&Max).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.
Theorem Yhyj input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n msg ->Yaw(Yhye msg)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->Yj t msg 32=Yj c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(YhyW c t bs pl rows n bo arr tx log builder msg fence first v
M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order _ Run).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache Sk Order _ ltac:(lia)_).
- destruct R as(_&_&_&_&_&_&Size&First&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr&_&_&_&_&_&Size&First&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;lia.
Qed.
Theorem Yhyk input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n base ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->216<=w2n bs ->Y7 c bs tx msg fence first X ->X base len ->w2n msg+176<=w2n base ->YB base len watch ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
refine(YhyX c t bs pl rows n bo arr tx log builder msg fence first watch v M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order Floor _ _ Run).
- exists X,base,len;exact(conj RT(conj Own(conj High Cell))).
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QcJs.
Module QcJt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QGo Qjp QbSX QbNJ Qbd QY QT QU QaJ QZ Qaj QQ Qs4 Q5I Qab Qai QJ Qb8 QcJn QcJr Qaa QaI QN Qaq Qas QG Qae Qbq Q9Q Qbgf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import SourceSemantics.
Import Qb6 Qcn.
Lemma Yhyl {F}(s:state 64 F)bs tx msg fence first watch:YhyL s bs tx msg fence first watch ->YhyK s watch.
Proof.
intros(X&base&len&RT&_&Own&Cell).
destruct RT as(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
destruct(Ybn _ _ _ _ YaF Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready&Clear).
exists hp,bs,q;refine(conj H(conj Lim(conj Bs(conj Field(conj Str(conj _ Ready)))))).
destruct(Bounds _ _ Own)as(A&B&C).
exists base,len;exact(conj A(conj B(conj C(conj Cell(proj1(Yfk _ _)Clear _ _ Own))))).
Qed.
Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_storage_original)c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n base ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YhyL c bs tx msg fence first watch ->YB base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->Ygz c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yi guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YZ2 _ c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cm(YhU c mark bs addr Entry Key)Mk K Write)as Ck.
destruct Cm as(_&_&_&hm&o&f&w&R&_).
assert(OwnM:YhyL mark bs tx msg fence first watch).
{ destruct Own as(X&b&n0&RT&Block&Region&Part).
exists X,b,n0;exact(conj(Ya4 c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(YhyQ mark marked value Mk(Yhyl mark bs tx msg fence first watch OwnM)Write)as Keep.
pose proof R as(Ptr&_&Max&_).
assert(Hc:Yo c hm).
{ unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(Yhw(Yi guestFn_record_pre_state_read)mark marked(w2n hm)value(proj1 Mk)eq_refl eq_refl eq_refl(ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max)))Write)as(mid&Hp&Span).
destruct(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as((hp&H&_&Lim&_&WC) &_&_&top&_&_&_& (H1&_&_&_&_&_&Size&End&_) &_).
unfold Yo in H,H1;rewrite H in H1;injection H1 as<-.
assert(EqTop:hp=mid).
{ unfold Yo in H;rewrite(f_equal(@globals 64 _)Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys(Yn _ _ _ _ _ _ At AtWitness)U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last,
(f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.
Theorem Yhym input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_storage_original)c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n msg ->Yaw(Yhye msg)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yi guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->Yj t msg 32=Yj c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Key Addr Run.
pose proof Cache as(Live&Kg&Kg2&hp&o&f&w&R&Ap).
assert(Rt:Yao c bs pl rows n bo arr tx log builder msg fence first).
{ exists hp,o,f,w;exact R. }
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache(YhyM c _ _ _ _ _ _ _ _ _ _ _ _ Rt)_ ltac:(lia)_ Key Addr Run).
- destruct R as(_&_&_&_&_&_&Size&First&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr&_&_&_&_&_&Size&First&_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;lia.
Qed.
Import QaR.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_storage_original)c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->w2n ws<=w2n base ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Y7 c bs tx msg fence first X ->X base len ->YB base len watch ->Ygz c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yi guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
pose proof RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=YS bs pl rows n bo arr tx log builder fence first).
assert(B:Y7 c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists(fun p n=>Y p n \/X p n),base,len.
split;[exact(Yij c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QcJt.
Module Q9f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qei Qbe Qcf QbDK QjF QyR Qe0 Qkd Qap Qbp QCF QEe Qbn QpQ QbNL QjX QrR QpP QaN Qyw QQ Qab Qao QJ Qac Qah QhC QN SiteTracker QR9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YFs(writers:funname->bool)f:=YcH f||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||writers f.
Definition create_checked writers:=Yj9 YfZx(YFs writers).
Definition YND f:=bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "account_deployable").
Definition YZc f:=bool_decide(f=strlit "get_account").
Definition YPs f:=bool_decide(f=strlit "increment_nonce").
Example create_segments:create_checked YZc(before_mark gc_m1 YbF)=true/\
create_checked(fun _=>false)YfZy=true/\
create_checked YND(before_mark gc_m2 YgO)=true/\
create_checked YPs gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yhyn {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YN site f args ->Yhn q s(qbb o ev rec)site f args.
Lemma Yhyo {F}(s t o:state 64 F)ev rec stmt r writers:create_checked writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yhyn o ev rec stmt s writers ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Ypi o x y ev rec E)).
assert(Calls:forall site f args,YEP(YFs writers)f=true ->YN site f args ->Yhn stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytu;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YFs in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytu;exact(YVV stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytu;exact(YfzT stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;apply Ytu;exact(YfzF stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YevR stmt s Q(fun x y=>Ypi o x y ev rec) (fun p=>YfZx p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Ypi o x z ev rec(Ydq _(YbV 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YfZx,YfZX in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfZV in Rc;subst q.
exact(YfzU x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfyt x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfSl x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(YfzV x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
 
Lemma Yhyp {F}(en u last o:state 64 F)ev rec c a b ret writers:create_checked writers a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbF en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbF en a s ->Yhyn o ev rec a s writers) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhyo u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhyo u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
Lemma Yhyq {F}(en u last o:state 64 F)ev rec c a b ex writers:create_checked writers a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbF en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbF en a s ->Yhyn o ev rec a s writers) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhyo u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yhyo u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
 
Definition Yhyr {F}(o:state 64 F)ev rec(en:state 64 F):=Yhyn o ev rec(before_mark gc_m1 YbF)en YZc/\
(forall s,reached YbF en gc_col s ->Yhyn o ev rec gc_col s YPs) /\
(forall s,reached YbF en YgO s ->Yhyn o ev rec(before_mark gc_m2 YgO)s YND).
Lemma Yhys {F}(o:state 64 F)ev rec q s:Yhyn o ev rec q s(fun _=>false).
Proof. intros site f args H;discriminate H. Qed.
Theorem Yhyt {F}(en t o:state 64 F)ev rec ret:mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yhyr o ev rec en ->qbb o ev rec en ->evaluate(YbF,en)=(Some(panSem.Return ret),t) ->qbb o ev rec t \/exists u last,reached YbF en YcT u/\qbb o ev rec u/\
evaluate(YcT,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct create_segments as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YgK _ _ _ _ C1 _ _ _ _ _(reached_root YbF en)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhyo en pre o ev rec _ None YZc K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Ypi o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yhyp en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>Yhys _ _ _ _ _)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yg6 o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YgK _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(YjU _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfJ _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(Yhyo m pre2 o ev rec _ None YND K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Ypi o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(Yhyp en u2 last2 o ev rec _ _ _ _ YPs K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yg6 o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
 
Theorem Yhyu {F}(en t o:state 64 F)ev rec ex:mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yhyr o ev rec en ->qbb o ev rec en ->evaluate(YbF,en)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb o ev rec t \/exists u last,reached YbF en YcT u/\qbb o ev rec u/\
evaluate(YcT,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct create_segments as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YDJ _ _ _ C1 YbF en en t _ ex(reached_root YbF en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(Yhyo en t o ev rec _ _ YZc K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yhyo en pre o ev rec _ None YZc K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Ypi o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yhyq en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>Yhys _ _ _ _ _)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yg6 o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YDJ _ _ _ C2 YbF en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(Yg6 o last t ev rec Exit(Yhyo m last o ev rec _ _ YND K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(YjU _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfJ _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(Yhyo m pre2 o ev rec _ None YND K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Ypi o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(Yhyq en u2 last2 o ev rec _ _ _ _ YPs K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yg6 o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
End Q9f.
Module QZm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qpi QU QaJ QbK QQ Qbk Qil Qd3 Q9f QjX QGf QbRL Qap Qb0 Qj2 QJ Qac Qah QT QN QG QrR.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem Yhyv {F}(s t:state 64 F)ev rec op:List.In op YA5 ->eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->
(forall h,reached YA s(Yi(Yt7 op))h ->Yl h=Yl s ->mapped h ->qbb s ev rec h ->forall u r,evaluate(Yi(Yt7 op),h)=(r,u) ->QaU.Yaf r ->qbb s ev rec u) ->evaluate(YA,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(YiN _ s s t(n2w op)(proj1 M)(reached_root YA s)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(YgBT s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_&Bad&_)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached YA s(Yi(Yt7 op))h ->Yl h=Yl s ->evaluate(Yi(Yt7 op),h)=(o,t') ->Yl z=Yl t' ->QaU.Yaf o ->YdA s z ev rec/\YiQ z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
pose proof(Yg6 s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(Yg6 s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B&P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YzH _ s(YaZ s(n2w op))z op _ _ rv(YFW op Byte)(YFV op Byte)(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YzG _ s(YaZ s(n2w op))z op _ _ exn(YFW op Byte)(YFV op Byte)(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End QZm.
Module QcJu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbHn QbHp QT Q9f Qfa Qb0 QGZ QAS QGc QaJ Qap QbK QbNM QaD QaU Qor QjX QQ Qa6 Qgl QaI QN QZm SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Definition Yhyw f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "set_transient_storage").
Lemma Yhyx:create_checked Yhyw(Yi guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhyy {F}(h t o:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->qbb o ev rec h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(Yhyo h t o ev rec _ r Yhyw Yhyx M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yhyw in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank&Buf)En Body Flow.
pose proof(YcE x ev rec(proj1 Bank))as Floor.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt rv kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YCh o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank&Buf)En Body Flow.
pose proof(YcE x ev rec(proj1 Bank))as Floor.
refine(YCh o x z ev rec Fr Gap _ _ Bank Buf).
+exact(YfiV x z args b ls rt rv(Yc2 _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Floor Addr)).
Qed.
Theorem Yhyz {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(Yhyv s t ev rec 93 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycm s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
refine(Yhyy h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r
Mh Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);now rewrite G.
Qed.
End QcJu.
Module QcJv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qko Qb0 QaJ Qap QbK Qaj Qwo QCC QaD QjX QcJu QQ Qab QJ QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhz0(s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yao s bs pl rows n bo arr tx log builder msg fence first/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Theorem Yhz1 input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Yhz0 s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(Yhyz s t ev rec bs pl rows n bo arr tx log builder msg fence first kb(path_mapped _ _ _ _ M Site)Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run).
Qed.
End QcJv.
Module QVx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QJ9 QO6 QY Qd2 Qj2 Qes QaJ QZ QaF QSD QtV Qgv QQ QbO Qbk Qzq Qcr QJ QN QG QkJ Qtm.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qb0 Qt2 Qap FrameIterationWork QaE Qat Qe5 Qgx Qac QbZ QeF Qei QaU.
Lemma Y6F {F}(a:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->let x:=(ev+n2w 112)%w in
YlY ev rec x/\YeF ev rec x/\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:YlY ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeF ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.
Lemma Yhz2 {F}(s t:state 64 F)ev rec op fuel:YwC YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YA,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(Y6F s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yj;fold a.
set(en:=YaZ s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold YwC in Check.
destruct(YfU op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkY _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Y1Y leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good||contradiction. }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma Yhz3 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
(w2n op=53 \/exists c,w2n op=YFy c) ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->Yaz a ev rec ->evaluate(YA,a)=(None,out) ->YdA a out ev rec/\Yj out ev 112=Yj a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
destruct(Y6F a ev rec Fe Gap Sx)as(Cls&Hd&Cell).
set(x:=(ev+n2w 112)%w)in*.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:YdA a out ev rec/\memory out x=memory a x).
{ destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(conj(YfMh input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(YfNC input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfNB input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(YfLi c a out ev rec Fetch M Fe Gap Sx Call)
(YfMo c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
exact Post.
Qed.
End QVx.
Module QTG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qd2 Qfa Qb0 Qan QZ Qap QgB Qgv Qbk QaI QN QkJ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Definition Yhz4 {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first,Yao s bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs.
Lemma Yhz5 {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:Yhz4 s msg ->YdR s bs pl rows n bo arr tx log builder other fence first ->w2n YG<=w2n bs/\
exists p rs count b ar lg tag f j,YdR s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0&p&rs&count&b&ar&t0&lg&tag&f&j&R&Low)(T&Index).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&B&V&_).
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&G&H&_).
rewrite G in B;injection B as<-;rewrite H in V;injection V as<-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.
Lemma Yhz6 {F}(s:state 64 F)msg:Yhz4 s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&first&
(hp&_&_&_&_&_&Limit&_&_&_&Fit&Top&_) &_).
change(w2n hp<=scratchStart)in Limit.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YXw {F}(a:state 64 F)ev rec x v:w2n x+8<=scratchStart ->Yaz a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_&_&_&base&sp&cap&fp&top&B&_&_&_&_&Floor&_) &_).
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;left;lia.
Qed.
Lemma YUL {F}(a:state 64 F)ev rec x:YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->w2n x+8<=scratchStart ->YlY ev rec x/\YeF ev rec x/\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(YcE a ev rec Live)as Floor.
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(YXw a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QTG.
Module QcJw.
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
Import QaA Qbab QY QT QU QZ QaD QQ Qab QJ Qac Qkt Qi5 Qoy Qb00 QEY QaI QTW QN Qaq Qas QaQ Qae QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yhz7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Yj t msg 32=Yj s msg 32.
Proof.
intros R Member Field M T Body.
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab.
destruct R as(h&_&_&_&H&_&_&_&_&FM&Top&Fit&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo&Size&End).
assert(Cell:YB fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ykr s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End(proj1(Yfk _ _)Apart _ _ Own)Cell).
- apply(YvN s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YB,YV in*;lia.
Qed.
Lemma Yhz8 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YDE root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:Yao en bs pl rows n bo arr tx log builder msg fence first).
{ apply(YeXK s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yj(Yl t)msg 32=Yj s msg 32);rewrite End.
refine(eq_trans(Yhz7 en last bs pl rows n bo arr tx log builder msg fence first spec tab v
In Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))_).
exact(proj1(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp stop
Layout In Ptr After Domain Byte Frame)).
Qed.
Lemma Yhz9 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros Visit Run.
destruct(Yecx root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&_&_&_&_&_&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z(msg+n2w 32)%w)Early).
- change(Yj(Yl t)msg 32=Yj s msg 32);rewrite End.
exact(eq_trans(Yhz7 en last bs pl rows n bo arr tx log builder msg fence first spec tab v
Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))
(proj1(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp top
Layout Live Ptr After Dom Byte Frame))).
Qed.
End QcJw.
Module QcJx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QzJ QbI Qbe QaB QbHo QbEj Qd0 QY QT QtW QdI FirstDirectRows QIS Qsq Qvl QAS QZ Qap QmI Qh2 QaD QaU QQ Qa6 Qfb Qaw QdT QFp QiF Qao QJ QcJw QaI QN QvT SiteTracker Qaz Qbv QaQ Qae Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(QiF.params(strlit "jset"))(strlit "key")=Some One/\
sget(QiF.params(strlit "jset"))(strlit "value")=Some One/\
sget(QiF.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhzA {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:YeXd u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj u msg 32.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run.
destruct(YeXY u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YhM u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXa)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(Yhz8 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXb)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(Yhz9 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
Theorem YhzB {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yi guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->Yj t msg 32=Yj u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(YeXf e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(YhzA u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret
Owner Before After Kind Enter Run).
Qed.
Definition YhzC {F}(e:state 64 F)(msg:word 64):=forall u t g args ret,lreach YAj e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj u msg 32.
Lemma YhzD {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->YhzC e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
exact(YhzB e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
Theorem YhzE {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->Yj t msg 32=Yj e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(YhzD e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite<-Same.
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&_).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest)as Keep.
unfold Yj in Keep;fold a in Keep;rewrite Keep.
destruct(Y8S _ _ _ _ E5)as(_&_&_&Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[lia|].
change(w2n h+8*4<dimword 64);rewrite YE2 in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem YhzF {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->lreach(Yi guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->Yj t msg 32=Yj y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YeXn h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
exact(YhzE _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QcJx.
Module QUV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QXX Qei Qbe QbYA Qwd QbN2 QbHn QbHq QbHp QY QT QU Qko Qe5 Qd2 Qfa Qb0 QGZ QAS QGc QaJ QZ Qap QFy Qaj Qwo QCC QaD QaU Qgv Qor QcJv QQ Qa6 QB2 Qbk Qab QaE QJ Qgl Qac Qah QVx QhC Qil QN QGf SiteTracker QG Qat QkJ Qaz Qbv Qgx Qad.
Import QTG QcJx QaI.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
 
Lemma YhzG {F} main(start a out:state 64 F)ev rec op addr name body:
(exists n,YfU(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yh name=Some([], (body,One)) ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YeF ev rec addr ->
(forall h y r,reached main start body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) ->Yaf r ->cellP y ev rec addr(memory a addr)) ->evaluate(YA,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _(f_equal(@Yy _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnS entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_&Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.
Lemma YVP {F} main(start a out:state 64 F)ev rec op addr:List.In op YA5 ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YeF ev rec addr ->
(forall h y r,reached main start(Yi(Yt7 op))h ->Yl h=Yl a ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->cellP y ev rec addr(memory a addr)) ->evaluate(YA,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(YhzG main start a out ev rec op addr _ _(YFW op Byte)(YFV op Byte)).
Qed.
Theorem YhzH {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->scratchStart<=w2n rec ->Yaz h ev rec ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->w2n kb+32<=w2n bs ->YlY ev rec addr ->cellP h ev rec addr(memory h addr) ->
(w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by(pose proof R as(p&_&_&_&_&_&Lim&_&_&_&Size&End&_);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At Current En Body Flow.
exact(YCq _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YJy x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YNO x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(YXw z ev rec _ _ LowWord Stack(eq_trans(Words(msg+n2w 32)%w(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YJy x z ev rec Fr Gap(YfiV x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YNO x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(YXw z ev rec _ _ LowWord Stack(eq_trans(YhzF h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhzI input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcE s ev rec St)as Low.
assert(Cells:YlY ev rec addr/\YeF ev rec addr/\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(Y6F s ev rec Fr Gap St)|].
apply YUL;[exact Fr|exact Gap|exact St|].
change(w2n Yz)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear&Hand&Live).
refine(YVP _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycm s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaz h ev rec)by exact(Yep s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(YhzH h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YhzJ input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yhz0 s ev rec ->Yj t ev 112=Yj s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
exact(YhzI input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _
D Site Fetch Run St Fr Gap R Before After J Cap(or_introl eq_refl)).
Qed.
End QUV.
Module QcJy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qbe QyR Qe0 QT Q9f QZ Qap QaL QaG QbU Qbn QpQ QbNL QjX QrR Qyw QQ Qab Qao Qah QhC QN SiteTracker.
Import QkJ QVx QUH Q4s Qam QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhzK f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>Yvv[96]a e|_=>false end.
Lemma store_checked:Yj9 refund96(YFs YhzK)(Yi guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.
Import QTG Qgv.
Definition YhzL(ev addr:word 64):=addr=(ev+n2w 112)%w \/w2n addr+8<=scratchStart.
Lemma YhzM ev addr:YH ev ->YhzL ev addr ->forall i,i<=192 ->i<>112 ->addr<>(ev+n2w i)%w.
Proof.
intros(Floor&Top&_)W i B Ne Eq;change scratchEnd with 2965299200 in Top.
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct W as[->|Low].
- apply(f_equal(@w2n 64))in Eq;rewrite !E in Eq by lia;lia.
- rewrite Eq,E in Low by lia;lia.
Qed.
Lemma YhzN {F}(x z o:state 64 F)ev rec a e r addr:YhzL ev addr ->Yvv[96]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->qbb o ev rec z/\memory z addr=memory x addr.
Proof.
intros Watch Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
split.
2:{ apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run))).
apply(YhzM ev addr Fe Watch);cbn in In;intuition lia. }
clear addr Watch.
apply(YfzR x z o ev rec Fe Gap(proj2(Ybl _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Definition YhzO {F}(o:state 64 F)ev rec addr(x:state 64 F):=qbb o ev rec x/\memory x addr=memory o addr.
Lemma YhzP {F}(s t o:state 64 F)ev rec stmt r writers addr:YhzL ev addr ->Yj9 refund96(YFs writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->YN site f args ->Yhn stmt s(YhzO o ev rec addr)site f args) ->YhzO o ev rec addr s ->evaluate(stmt,s)=(r,t) ->YaX r ->YhzO o ev rec addr t.
Proof.
intros Watch Check M Fr Gap W Qs Run Flow.
set(Q:=YhzO o ev rec addr).
assert(Data:forall x y,Yy y=Yy x ->Q x ->Q y)by(intros x y Eq(B&Ptr);split;[exact(Ypi o x y ev rec Eq B)|rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w).
{ intros i I;apply(YhzM ev addr Fr Watch);cbn in I;intuition lia. }
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Data x y E)).
assert(Calls:forall site f args,YEP(YFs writers)f=true ->YN site f args ->Yhn stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytu;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YFs in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytu;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YVV stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
assert(Keep:YlY ev rec addr/\cellP x ev rec addr(memory x addr)).
{ destruct Watch as[->|Low].
- destruct(Y6F x ev rec Fr Gap(proj1(proj1 Ix)))as(A&_&Bx);exact(conj A Bx).
- destruct(YUL x ev rec addr Fr Gap(proj1(proj1 Ix))Low)as(A&_&Bx);exact(conj A Bx). }
destruct Keep as(Clear&Sx).
exact(eq_trans(proj2(proj2(YCq _ s ev rec _ _ M Fr Gap Clear site f args Se Here x b ls rt r0 z At Sx En Body Fl)))Ptr).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytu;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytu;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YfzT stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite<-Ptr;exact(YGH(set_locals ls(dec_clock x))z ev _ YbNz r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Ytu;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YfzF stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.YfZd Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite<-Ptr;exact(YGH(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }
refine(YevR stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(Ydq _(YbV 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
destruct(YhzN x z o ev rec _ _ r0 addr Watch Sp Fr Gap(proj1 Ix)Body Fl)as(Qz&Ptr).
exact(conj Qz(eq_trans Ptr(proj2 Ix))).
Qed.
Definition YhzQ {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yj x ev 112=Yj o ev 112.
End QcJy.
Module QcJz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbHr QbHm QbHb QbEk QbHc QbEl QbHn QT Qa2 Q9f Qfa FirstDirectRows Qvl Qap QFy QbNM Qh2 QaU Qor QjX QdE QQ Qa6 Qfb Qg2 QdT QJ QN SiteTracker Qaz Qbv Qad.
Import Qab QrR QZ QY Qbe Qei QbN2 QdN QhC QbYA QkJ QVx Qah QbK Qbn Qac Qao Qbu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YFr k))(Yi guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhzR f:=bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Local Lemma storage_lookup_body:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Definition YhzS f:=YcH f||arithmetic_reader 5 f||YhzR f.
Lemma YhzT:YeN Yqe YhzS(Yi guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhzU {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->qbb origin ev rec s ->Yj s ev 112=Yj origin ev 112 ->qbb origin ev rec t/\Yj t ev 112=Yj origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(YCh origin s t ev rec Fr Gap G W(proj1 Q)(proj2 Q))|].
rewrite<-Ptr;unfold Yj;apply W.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YhzV {F}(h x z:state 64 F):=exists site f args body ls rt r,YhzR f=true/\lreach(Yi guestFn_op_sload)h site x/\YN site f args/\
QJ.entry_call x f args body ls rt/\
evaluate(body,set_locals ls(dec_clock x))=(r,z) /\Yaf r.
Theorem YhzW {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) ->
(forall site f args,YcH f=true ->YN site f args ->YcF(Yi guestFn_op_sload)h(fun x=>qbb h ev rec x/\I x)site f args) ->
(forall x z,YhzV h x z ->qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->I h ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->qbb h ev rec t/\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y/\I y).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y _ Eq D By(B&Ptr);split;[exact(Ypi h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,YhzV h x z ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(YCh h x z ev rec Fr Gap G H(proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(Y06(Yi guestFn_op_sload)h Q Move YhzS _ M YhzT r t(conj Live Init)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzS in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply Ytu;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
pose proof Ch as Writer.
unfold YhzR in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Saved)En Body Flow.
assert(Call:YhzV h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywr guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Saved)En Body Flow.
assert(Call:YhzV h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+destruct(YfiU h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(YbI k _(@YmU F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhX(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(Yfid(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(Yfab(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(YcE x ev rec(proj1(proj1 W)))
(Yfhh(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcE x ev rec(proj1(proj1 W)))H)Body).
Qed.
Theorem YhzX {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,Yy y=Yy x ->I x ->I y) ->
(forall site f args,YcH f=true ->YN site f args ->YcF(Yi guestFn_op_sload)h(fun x=>qbb h ev rec x/\I x)site f args) ->
(forall x z,qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->I h ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->qbb h ev rec t/\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(YhzW I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames(fun x y Eq _ _=>Keep x y Eq)StackStep(fun x z _=>High x z)Init Live Run Good).
Qed.
Theorem YhzY {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(YhzX(fun x=>Yj x ev 112=Yj h ev 112)h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold Yj;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At(W&Ptr)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(Y6F x ev rec Fr Gap(proj1(proj1 W)))as(Clear&_&Sx).
exact(eq_trans(proj2(proj2(YCq _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(YhzU h x z ev rec Fr Gap G H W Ptr)).
Qed.
End QcJz.
Module QcK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QXX QbUj QbHn QiA Qpi QT QU QbRL Qj2 Qfa Qb0 Qvl QaJ Qap QFy QbK QbNM Qh2 QaU Qor QjX QrR QQ QbS Qfb Qbk QdT Qao QJ Qac Qil QN QGf SiteTracker Qaz Qbv QcJy.
Import QcJz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst dispatcher.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Lemma sstore_route:exists n,YfU(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Lemma sstore_fn:FLOOKUP Yh(strlit "op_sstore")=Some([], (Yi guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YhzZ {F}(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->
(forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->mapped h ->qbb s ev rec h ->forall u r,evaluate(Yi guestFn_op_sstore,h)=(r,u) ->QaU.Yaf r ->qbb s ev rec u) ->evaluate(YA,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Fetch M Fe Gap Sx Bf WW Call.
pose proof(YiN _ s s t(n2w 85)(proj1 M)(reached_root YA s)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w 85))(strlit "op")(n2w 85)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(YgBT s t ev rec(n2w 85)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_&Bad&_)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sstore,h)=(o,t') ->Yl z=Yl t' ->QaU.Yaf o ->YdA s z ev rec/\YiQ z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
pose proof(Yg6 s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(Yg6 s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B&P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YzH _ s(YaZ s(n2w 85))z 85 _ _ rv sstore_route sstore_fn(proj1 M)Hop DL Run)as(h&t' &value&At&En&Exec&End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YzG _ s(YaZ s(n2w 85))z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop DL Run)as(h&t' &At&En&Exec&End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
Definition Yhza {F}(s h:state 64 F)ev rec lower:=forall site f args x body ls rt v z,List.In f YgLC ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall k,List.In k QFy.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Import QZ.
Definition Yhzb {F}(s h:state 64 F)ev rec lower(watch:word 64):=forall site f args x body ls rt v z,List.In f YgLC ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z watch=memory x watch.
Theorem Yhzc {F}(s h t:state 64 F)ev rec kb bs lower r watch:YhzL ev watch ->w2n kb+32<=w2n watch ->w2n(YE bs)+52<=w2n watch ->Yhzb s h ev rec lower watch ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yhza s h ev rec lower ->YhzO s ev rec watch h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->YhzO s ev rec watch t.
Proof.
intros Watch KLow SLow Extra M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(YhzP h t s ev rec _ r YhzK watch Watch store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzK in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywr guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
split;[|exact(eq_trans(Words watch(or_intror KLow))Ptr)].
refine(YCh s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcE x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|exact(eq_trans(Words watch(or_intror SLow))Ptr)].
refine(YCh s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgLC)by(unfold YgLC;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
split;[exact(YCh s x z ev rec Fr Gap G Words(proj1 W)(proj2 W))|].
exact(eq_trans(Extra site f args x b ls rt v z In At Here W En Body ltac:(lia))Ptr).
Qed.
Theorem Yhzd {F}(s h t:state 64 F)ev rec kb bs lower r:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yhza s h ev rec lower ->YhzQ s ev rec h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->YhzQ s ev rec t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
pose proof(YcE h ev rec(proj1(proj1(proj1 Live))))as Floor.
assert(High:w2n rec<=w2n(ev+n2w 112)%w).
{ pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yhzc s h t ev rec kb bs lower r(ev+n2w 112)%w(or_introl eq_refl)ltac:(lia)ltac:(lia)_ M Fr Gap Kb Fit Fits All Frames Live Run Good Time).
intros site f args x body ls rt v z In At Here Q En Body Bound.
exact(proj2(Frames site f args x body ls rt v z In At Here Q En Body Bound)_ High).
Qed.
End QcK0.
Module QUo.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qd4 QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ QD8 Qbp Qcf QDy Qe8 Qcd Qau QbH QDz Qc9 QeB Qan Qab Qdl QaVg QdK.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl Qbi QaT QeL QbC QaB.
Import alignment.
Import QayW Q8D Qaww QUe Qmp QaJ Qyl QcO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QbBm QbBn Qb7 QaD QeH Qaz QgK Qa6 Qae QJi Qko.
Theorem Yhze input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\
w2n kb+32<=w2n Yz/\w2n(YE bs)+52<=w2n Yz.
Proof.
intros D start Site.
destruct(Yjv input ctxt s0 k s D Site)as(bs&kb&Lo&Al&Bs&Wk&Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YAU start st M(Yae _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct(YgQr input ctxt s0 k st D Visit)as(bs2&top&BB&Hp&High).
rewrite B in BB;injection BB as<-.
unfold Yo in Hp;rewrite Pt in Hp;injection Hp as<-.
lia.
Qed.
End QUo.
Module QcK1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qko Qb0 QaJ Qap QbK Qaj Qwo QCC QaD QjX QcJu QQ Qab QJ QaI QN QG QrR QUV QVx Qfa QY QaU QcJy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QT QcK0 QUo QLY QbS Qaz Qaa Qac.
Definition store_sites lower(s:S)(ev rec:word 64):=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->Yhza s h ev rec lower.
Theorem Yhzf input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yaz s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->YhzQ s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yhze input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Handler:forall h z r,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_sstore,h)=(r,z) ->Yaf r ->YhzQ s ev rec z).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:YhzQ s ev rec h).
{ split;[exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
unfold Yj;rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(Yhzd s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk.
}
split.
- refine(YhzZ s t ev rec Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y6F s ev rec Fr Gap St)as(_&Hand&_).
refine(YhzG YA s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack&Obs) &Bz) &Slot).
destruct(Y6F z ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yj in Slot;now rewrite<-Slot.
Qed.
End QcK1.
Module QcK2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbUE QbZg QbUj Qag Qb93 Qb9C QFy QjX QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import list.
Import ListNotations.
Definition Yhzg f:=Yf5R f||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma Yhzh:List.forallb Yhzg YgLC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhzi:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||List.forallb(Qag.entry_ok k Yhzg)(functions guestAst))QFy.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhzj {F}(s x z:state 64 F)ev rec f args body ls rt v:mapped x ->List.In f YgLC ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall k,List.In k QFy.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)Yhzi k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base&cap&top&_&_&Ptr&_).
assert(W:List.In f YVT)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(YgVz x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)Yhzh f In)as A.
exact(Qag.Yar k Yhzg Chk(body,set_locals ls(dec_clock x))(proj1 M)
(Qag.YAn k Yhzg Chk x f args body ls rt(proj1 M)En A)_ _ Run).
Qed.
End QcK2.
Module QcK3.
Import Qb6 QbgV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbHl QbTq QbTt QbTu QT QAS Qap Qet QdE QQ Qa6 Qao Qac Qah Q71 QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Yhzk {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b site args:mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yb8 h x bs tx msg fence first/\
exists c d,Ydc x bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros M Links Ev Fr Kb Lo Hi Order All At Here.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Yb8 h u bs tx msg fence first/\
exists c d,Ydc u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(Move:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(E&Pass&c&d&L).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[intros X R;exact(Ya4 u z _ _ _ _ _ Eq X(Pass X R))|exists c,d].
exact(Yol u z bs pl rows n bo arr tx log builder msg fence first ev c d(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Initial:Q h)by(split;[exact Ev|split;[exact(fun _ R=>R)|now exists a,b]]).
assert(Calls:YlF opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Pass&c&d&Lu).
destruct(YIl h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Move z(Yl z)eq_refl);split;[rewrite Gl;exact E|].
split.
{ intros X R.
refine(YJp u z kb bs pl rows n bo arr tx log builder msg fence first(proj1 Lu)Lo Hi Order Gl D B _ X(Pass X R)).
intros addr Low Clear KeyClear.
destruct Eff as[Stack|[Key|Sk]].
- apply Stack;intro Bad;pose proof(Yur ev addr Fr Bad).
change scratchStart with(w2n Yz)in Low;lia.
- exact(Key addr Clear).
- exact(Sk addr KeyClear). }
refine(YgK4 u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr Lo Hi Order Lu _ D B Eff).
pose proof(QbHl.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u(proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeXh u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr(Low&_);apply Stack;intro Bad;pose proof(Yur ev addr Fr Bad);change scratchStart with(w2n Yz)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeXh u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(Ydbo u z bs pl rows n bo arr tx log builder msg fence first(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move(Yl x)x eq_refl(YgJw h x Q site args(proj1 M)
(Move h(Yl h)eq_refl Initial)Calls At Here))).
Qed.
End QcK3.
Module QcK4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import QaA QgJ QbgV QKS Qb6 QbN7 QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qap QFY QQ Qa6 QgH Qaw Q2A QaC Qac Qby QiI QaI QN Qas Qaz Qbv QFs QaQ Qay.
Import QzJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Lemma Yhzl {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yk6 c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:YfyP b hp(YE bs)).
{ right;refine(YeeK hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Yb8 c e bs tx msg fence first).
{ refine(YJp c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(Yim c e _ bs tx msg fence first(fun _ _=>True) (YhPz c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(Yim e u2 _ bs tx msg fence first(fun _ _=>True)_(Yon u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfyQ e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(YdY u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End QcK4.
Module Qqu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbUj QbEk QT Qko QLY Qfa Qb0 FirstDirectRows Qvl QaJ Qap Qaj Qwo QCC Qh2 QjX QcK1 QdE QQ Qab Qao QJ Qac Qah Qaa QN SiteTracker QG Qaz Qbv QcK2 QcK3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import asm.
Import alignment.
Import Qb6 QKS QcK4.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Definition Yw2 lower(s:S)(ev rec:word 64):=forall h,reached YA s opcode h ->Yl h=Yl s ->forall site f args x body ls rt v z,List.In f(List.tl YgLC) ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.
Import QcK0 QcJg QY.
Lemma Yhzm input ctxt s0 k(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yaz s ev rec ->YH ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->forall h,reached YA s opcode h ->Yl h=Yl s ->forall site args x body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->qbb s ev rec x ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(Yb8 s x bs tx msg fence first/\
Yk6 x z bs tx msg fence first(fun _ _=>True)) /\
Yj z msg 32=Yj x msg 32/\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Vis))as Mx.
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yol s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u H;pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ H))as Path.
destruct(Ylm input ctxt s0 k s q u D Site Path)as(bl&Bh&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in Bh;injection Bh as<-;exact Sk. }
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
destruct(Yhzk h x bs pl rows n bo arr tx log builder msg fence first ev kb a b site args
Mh Rh ltac:(rewrite G;exact(proj1(proj1 Ex)))Fr ltac:(rewrite G;exact Key)ltac:(change sourceBase with 2701131776 in Lo;lia)Space Order All Vis Here)as(Pass&c&d&R&Car&Links).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
split.
{ split.
- intros X R0;exact(Pass X(Ya4 s h _ _ _ _ _ E X R0)).
- assert(Base:216<=w2n bs)by(change sourceBase with 2701131776 in Lo;lia).
destruct(Yol x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ev c d
eq_refl eq_refl eq_refl(conj R(conj Car Links)))as(_& (fl&Rows) &_).
pose proof(Yhzl(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first
ev fl c d v Base Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Rows Links Order R' Run)as Keep.
intros X R0;exact(Keep X(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X R0)). }
split.
- exact(YhyB(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Links Order R' Run).
- intros addr Low.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' (proj1(proj1(proj1(proj1 Q))))Fr Links(All site x Vis)Order Run addr(N.le_trans _ _ _(YcE x ev rec(proj1(proj1 Q)))Low)).
Qed.
Theorem Yhzn input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yaz s ev rec ->YH ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yw2 lower s ev rec ->store_sites lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Vis))as Mx.
split;[exact(Yhzj s x z ev rec f args body ls rt v Mx In Q En Run)|].
destruct In as[<-|Other].
2:{ exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time). }
exact(proj2(proj2(Yhzm input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
Qed.
Definition Yhzo {F} lower(s:state 64 F)(ev rec watch:word 64):=forall h,reached YA s opcode h ->Yl h=Yl s ->forall site f args x body ls rt v z,List.In f(List.tl YgLC) ->lreach opcode h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z watch=memory x watch.
Definition Yhzp {F} lower(s:state 64 F)(ev rec msg:word 64):=Yhzo lower s ev rec(msg+n2w 32)%w.
Theorem Yhzq input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yaz s ev rec ->YH ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yhzp lower s ev rec msg ->forall h,reached YA s opcode h ->Yl h=Yl s ->Yhzb s h ev rec lower(msg+n2w 32)%w.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- exact(proj1(proj2(Yhzm input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
Import QcJm.
Theorem Yhzr input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yaz s ev rec ->YH ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->packet_word s bs tx msg fence first watch ->Yhzo lower s ev rec watch ->forall h,reached YA s opcode h ->Yl h=Yl s ->Yhzb s h ev rec lower watch.
Proof.
intros D start Site Ex Fr L WordAt Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- destruct(proj1(Yhzm input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))as(Pass&Keep).
destruct WordAt as(X&base&len&RT&Own&High&Cell).
exact(proj2(Keep X(Pass X RT))base len watch Own I High Cell).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
End Qqu.
Module QcK5.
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
Import list.
Import pan_commonProps.
Import Qcy QbXh Qhe Qb6 Qbbb QZl QeI QaQ QaW QbXi QIx QDN QbTJ QY QT QU FirstDirectRows Qan Qr8 Qaj QaD QOL QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qac QcJj Qaa QaI QNe QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Definition Yhzs {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first target kb,Yao s bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
Ya s(strlit "addr")target/\Ya s(strlit "key")kb/\
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(Yi guestFn_get_account_optional)account ->Yl account=Yl s ->Ya account(strlit "addr")target ->evaluate(Yi guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->exists prior address lo items,Ybw after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Theorem Yhzt input ctxt s0 k lower s t msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yhzs s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yj t msg 32=Yj s msg 32.
Proof.
intros D start Visit U P(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&target&kb&Tables&Sponge&B&L&Addr&Key&Route&Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
destruct(Post account after v At Entry Arg Read)as(prior&address&lo&items&Ra).
pose proof(YhM s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Witness:forall x y rv,reached body s after_block_read x ->Yao x bs pl rows n bo arr tx log builder msg fence first ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->YGB bs pl rows n bo arr tx log builder msg fence first x y).
{
intros x y rv AtW Rm Wit.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(Yxk input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgRr bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Both:Yfx account after tx msg/\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca(YdO s account bs tx Entry Ix))as(Kp&Kb).
split.
+refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first body s M(fun z=>Yfx account z tx msg)_ _ _ _ account after target v At Ta Kp Kb Arg Read(Ygw account account tx msg eq_refl))).
*intros x y _ E I;exact(YgG account x y tx msg I(Ygw x y tx msg E)).
*intros x y addr R T Mx _ A Mark I.
exact(YgG account x y tx msg I(YgRo x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl)(or_introl eq_refl)Mx A Mark)).
*intros x y addr rv R T Mx _ _ Mark I.
exact(YgG account x y tx msg I(YgRp x y bs pl rows n bo arr tx log builder msg fence first rv R T Mx Mark)).
*intros x y rv Reach R Body I;destruct(Witness x y rv Reach R Body)as(T&Pass).
exact(conj T(YgG account x y tx msg I Pass)).
+left;refine(Yca after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)_).
refine(Yca account after bs tx msg fence first target _ Ca).
exact(YgaU input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta).
- split;[|right;exact Pos].
exact(proj2(YgRu bs pl rows n bo arr tx log builder msg fence first body s M Witness
account after target v At Ta(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Read)). }
destruct Both as(Pass&Pos).
pose proof(YgG s account after tx msg(Ygw s account tx msg Entry)Pass)as Save.
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
assert(Low:88<=w2n log)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YhyG en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
Me Re B Low L Ad K Ox Pos Tail)as Keep.
destruct Save as(Saved&_);unfold Yj in*.
rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Frame:memory en=memory after);exact Saved.
Qed.
End QcK5.
Module QcK6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qjp QbUj QbEl QiA QY QT QU QaJ QCC Qh2 QjX Qa6 Qs4 Qai Qaf Qao QJ Qb8 Qac QcJs QcJt QcJr Qaa QN Qas SiteTracker QG Qqu.
Import Q9Q.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Import QcK5.
Definition Yhzu {F}(start c:state 64 F)msg(original:bool):=exists ws item kb bs pl rows n bo arr tx log builder fence first,Yba start ws/\w2n ws<=w2n msg/\Yaw(Yhye msg)item/\
YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first/\
if original then exists addr,Ygz c bs addr/\Ya c(strlit "addr")addr
else Yak bs tx.
Definition Yhzv {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->forall site f args x body ls rt v z,List.In f(List.tl YgLC) ->lreach(Yi guestFn_op_sstore)h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->Yhzu start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->Yhzu start(set_locals ls(dec_clock x))msg false) /\
(f=strlit "set_storage" ->Yhzs(set_locals ls(dec_clock x))msg).
Theorem Yhzw input ctxt s0 k lower(s:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,s))) ->Yhzv start lower s ev rec msg ->Yhzp lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old&Current&Write).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Enter.
pose proof(Yn _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yh)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(Yc2 _ _ _ _(YP _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yh(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Work&Low&Sep&Cache&addr&Key&Addr).
exact(Yhym input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb
D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Work&Low&Sep&Cache&Order).
destruct(Ylm input ctxt s0 k s _ _ D Site Visit)as(b&Hb&Sk).
pose proof Cache as(_&_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Bs&_) &_).
rewrite Bs in Hb;injection Hb as<-.
exact(Yhyj input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb
D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP Yh(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yi guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(Yhzt input ctxt s0 k lower _ z msg v D(Yn _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End QcK6.
Module QcK7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qjp QbUj QbEl QiA QY QT QU QaJ QCC Qh2 QjX Qa6 Qs4 Qai Qaf Qao QJ Qb8 Qac QcJs QcJt QcJr Qaa QN Qas SiteTracker QG Qqu.
Import Q9Q.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Import QcJl QaR Qaq.
Definition packet_read_layout {F}(start c:state 64 F)msg watch(original:bool):=exists ws item kb bs pl rows n bo arr tx log builder fence first X base len,Y7 c bs tx msg fence first X/\X base len/\YB base len watch/\
w2n msg+176<=w2n base/\216<=w2n bs/\
Yba start ws/\w2n ws<=w2n base/\Yaw(Y86 base len)item/\
YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first/\
if original then exists addr,Ygz c bs addr/\Ya c(strlit "addr")addr
else Yak bs tx.
Definition Yhzx {F}(start:state 64 F)lower(s:state 64 F)ev rec msg watch:=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->forall site f args x body ls rt v z,List.In f(List.tl YgLC) ->lreach(Yi guestFn_op_sstore)h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\
(f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\
(f=strlit "set_storage" ->YhyI(set_locals ls(dec_clock x))msg watch).
Theorem Yhzy input ctxt s0 k lower(s:S)ev rec msg watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,s))) ->Yhzx start lower s ev rec msg watch ->Yhzo lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old&Current&Write).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Enter.
pose proof(Yn _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yh)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(Yc2 _ _ _ _(YP _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yh(strlit "get_storage_original")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&X&base&len&RT&Own&Cell&High&Floor&Work&Low&Sep&Cache&addr&Key&Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&X&base&len&RT&Own&Cell&High&Floor&Work&Low&Sep&Cache&Order).
destruct(Ylm input ctxt s0 k s _ _ D Site Visit)as(b&Hb&Sk).
pose proof Cache as(_&_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Bs&_) &_).
rewrite Bs in Hb;injection Hb as<-.
exact(Yhyk input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP Yh(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yi guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(YhyJ input ctxt s0 k lower _ z msg watch v D(Yn _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End QcK7.
Module QcK8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbUj QT QaJ QjX Qao QJ Qac QcJl QcK6 QcK7 QcJr QaR QN Qaq Qas SiteTracker Qae QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import list.
Import ListNotations.
Definition Yhzz {F}(c:state 64 F)msg watch:=exists bs tx fence first X base len,216<=w2n bs/\Y7 c bs tx msg fence first X/\
X base len/\w2n msg+176<=w2n base/\YB base len watch/\
forall hp ws item,YbX c hp ws item ->Yaw(Y86 base len)item.
 
Lemma Yi00 {F}(start c:state 64 F)msg original watch:Yhzu start c msg original ->Yhzz c msg watch ->packet_read_layout start c msg watch original.
Proof.
intros(ws&item&kb&bs' &pl&rows&n&bo&arr&tx' &log&builder&f&i&Work&Low&_&Cache&Read)
(bs&tx&fence&first&X&base&len&Floor&RT&Own&High&Cell&Gap).
pose proof Cache as((hp&_&_&_&_&Ready) &_&_&top&_&_&_&
(P&_&_&_&TF&FM&MF&FH&B&T&_) &_).
pose proof RT as(h&os&fs&ws0&H&A&Max&BL&_&_&_&_&Bs&Ts&Rest).
rewrite Bs in B;injection B as<-.
rewrite Ts in T;injection T as<-.
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(R:Y7 c bs tx msg f i X).
{ exists h,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,f,i,X,base,len.
assert(Lo:w2n ws<=w2n base)by lia.
exact(conj R(conj Own(conj Cell(conj High(conj Floor(conj Work(conj Lo(conj(Gap hp ws item Ready)(conj Cache Read))))))))).
Qed.
Definition Yi01 {F}(s:state 64 F)lower ev rec msg watch:=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->forall site f args x body ls rt v z,List.In f(List.tl YgLC) ->lreach(Yi guestFn_op_sstore)h site x ->YN site f args ->qbb s ev rec x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" \/f=strlit "get_storage" ->Yhzz(set_locals ls(dec_clock x))msg watch) /\
(f=strlit "set_storage" ->YhyI(set_locals ls(dec_clock x))msg watch).
Lemma Yi02 {F}(start s:state 64 F)lower ev rec msg watch:Yhzv start lower s ev rec msg ->Yi01 s lower ev rec msg watch ->Yhzx start lower s ev rec msg watch.
Proof.
intros Tables Sites h At E site f args x b ls rt v z In L Call Q En Run Time.
destruct(Tables h At E site f args x b ls rt v z In L Call Q En Run Time)as(Old&Current&_).
destruct(Sites h At E site f args x b ls rt v z In L Call Q En Run Time)as(Own&Write).
split;[|split;[|exact Write]].
- intro Is;exact(Yi00 _ _ _ _ _(Old Is)(Own(or_introl Is))).
- intro Is;exact(Yi00 _ _ _ _ _(Current Is)(Own(or_intror Is))).
Qed.
End QcK8.
Module QcK9.
Import QbTq QbTr.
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
Import list.
Import pan_commonProps.
Import Qh8 QcI QGo Qb6 QY QT Qko QLY QaJ Qaj QCC QjX QdV QQ Qab Qao QJ Qac Qb9 QcJh Qfm QcJi QcK8 QcJl QeN Qkk Qfh Qaa QN Qaq Qas SiteTracker QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Import ListNotations.
Definition Yi03 {F}(s:state 64 F) (msg:word 64) (frames:list(word 64*word 64)) :=forall ws item,YaC s ws item ->forall p r,List.In(p,r)frames ->forall base len,Yev s p base len ->forall d size,YZ item d size ->w2n msg+176<=w2n d ->YV base len d size.
Theorem Yi04 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->Yl3 bs pl rows n bo arr tx log builder msg fence first s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->Ycr s bs tx msg fence first frames ->Yi03 s msg frames ->forall p r,List.In(p,r)frames ->forall base len,Yev s p base len ->forall watch,YB base len watch ->forall h,reached YA s opcode h ->Yl h=Yl s ->forall site x args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Yhzz(set_locals ls(dec_clock x))msg watch.
Proof.
intros D start Sys(ev&rec&a&b&Fr&_&_&Stack&L)Head(X&RX&Bound)Clear
p r I base len Rel watch Cell h At E site x args ls Lex Here.
destruct(Bound p r I base len Rel)as(Own&High).
destruct(Yjv input ctxt s0 k s D Sys)as(block&kb&Low&_&BL&Key&Fit).
pose proof(proj1 L)as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Key.
change(2701131776<=w2n kb)in Low.
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Sys Head Key)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yik s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Hit.
destruct(Ylm input ctxt s0 k s q u D Sys Hit)as(bs0&Hb&Sk).
rewrite(YBN s u _(proj1 Ms)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
pose proof(YhyE h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args ls Lex Here X(Ya4 s h bs tx msg fence first E X RX))as Rc.
assert(Min:216<=w2n bs)by lia.
exists bs,tx,fence,first,X,base,len;refine(conj Min(conj Rc(conj Own(conj High(conj Cell _))))).
destruct(YhyD h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args Lex Here)as(_&Cx&_).
set(c:=set_locals ls(dec_clock x)).
pose proof(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)as Cc.
destruct(proj1 Cc)as(top&_&_&_&_&K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals c)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(Eq:q=cache).
{ refine(Ya8 c hp top q cache(conj B'(conj V'(conj Str'(YJz _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(YJz _ _ _ _ _ _ T))))_).
change(Yj c ws 32=panSem.Word(Yx q))in Sl';congruence. }
subst q;intros u m d size(-> & ->)Hit;destruct(proj2(proj2(Loc d size Hit)))as[Above|Below].
- exact(Clear ws cache(proj1 Cache)p r I base len Rel d size Hit Above).
- right;lia.
Qed.
Definition Yi05 {F}(s:state 64 F)lower ev rec msg watch:=forall h,reached YA s(Yi guestFn_op_sstore)h ->Yl h=Yl s ->forall site args x body ls rt v z,lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YhyI(set_locals ls(dec_clock x))msg watch.
Lemma Yi06 {F}(s:state 64 F)lower ev rec msg watch:
(forall h,reached YA s opcode h ->Yl h=Yl s ->forall site x args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Yhzz(set_locals ls(dec_clock x))msg watch) ->
(forall h,reached YA s opcode h ->Yl h=Yl s ->forall site args x body ls rt v z,lreach opcode h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall u ol,lreach opcode h YoR u ->Yhzz(set_locals ol(dec_clock u))msg watch) ->Yhzz(set_locals ls(dec_clock x))msg watch) ->Yi05 s lower ev rec msg watch ->Yi01 s lower ev rec msg watch.
Proof.
intros Original Current Later h At Eq site f args x body ls rt v z Which Lex Here Frame En Run Low.
destruct Which as[<-|Rest].
- split;[intro;exact(Original h At Eq site x args ls Lex Here)|intro Bad;discriminate Bad].
- destruct Rest as[<-|[<-|[]]].
+split;[|intro Bad;discriminate Bad].
intros _. apply(Current h At Eq site args x body ls rt v z Lex Here En Run Low).
intros u ol Visit;exact(Original h At Eq YoR u read_args ol Visit(conj eq_refl eq_refl)).
+split;[intros[Bad|Bad];discriminate Bad|].
intros _;exact(Later h At Eq site args x body ls rt v z Lex Here Frame En Run Low).
Qed.
End QcK9.
Module QcKA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import extra.
Import QY QpU QT QdY QU Qak QaF Qac QN Qam Qay QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yi07 {F}(s:state 64 F)child w:Ya s(strlit "child")child ->eval s(Cmp asm.Equal(Yk4 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->Yj s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(Yk4 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.Equal err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(Yme _ _ _ _(QU.Ybe s _ _(n2w 160)Kid)Read).
- injection Test as<-;discriminate B.
Qed.
Lemma Yi08 {F}(mid ep:state 64 F)child:code mid=Yh ->YF mid child ->Yj mid child 160=panSem.Word(n2w 0) ->evaluate(QdY.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid.
Proof.
intros C Active Flag Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_epilogue")=Some([],(Yi guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in*.
cbv[Yi guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydv _ _ _ _ _(fun x y v H=>Yiq p eq_refl x y _ H)Body)as(m&Choose&End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of Choose with context[eval en ?test]=>change test with(Cmp asm.NotEqual(Ya9(strlit "ev")160)(panLang.Const(n2w 0)))in Choose end.
cbn[eval]in Choose.
destruct(eval en(Ya9(strlit "ev")160))as[[[err]| | ]|]eqn:Read;try discriminate Choose.
pose proof(Yme _ _ _ _(YdC en _ child 160 Active)Read)as E.
change(Yj mid child 160=panSem.Word err)in E;rewrite Flag in E;injection E as<-.
change(evaluate(panLang.Skip,en)=(None,m))in Choose.
rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity.
Qed.
End QcKA.
Module QMv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qb3 QbiW QbiV QbiX QbQW QY QT QU QZ Qap Qbg QaF QaU QQ Qvd Qab QdB QJ QaV Qah QCY QcN Qaa QaR Qaq QmR Qae Qbo Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma Yi09 {F}(x:state 64 F)bs tx msg fence first key:YiO x bs tx msg fence first key ->exists wide,Y7 x bs tx msg fence first wide/\Yb6 20 wide key.
Proof.
intros(Al&wide&Tables&Held);exists wide;split;[exact Tables|].
destruct Tables as(hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits key 24 Held)as(_&_&Bound);pose proof(w2n_lt hp).
split;[lia|];intros a(j&J& ->);exists key,24;split;[exact Held|].
unfold Qaq.YB;rewrite(YnA key 20 j)by lia.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.div_mod(w2n key+j)8 ltac:(lia)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(lia));lia.
Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
 
Definition YYl(x:state 64 F):=exists key(wide:word 64->N->Prop),Ya x(strlit "addr")key/\
Y7 x bs tx msg fence first wide/\Yb6 20 wide key.
Definition YE6(root:prog 64):=forall x fin hp len v,reached root entry(Yi guestFn_set_code)x ->YYl x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg x/\Yax x ->reg fin/\Yax fin.
Definition Yi0A child:=exists pm key,Ya entry(strlit "child")child/\Ya entry(strlit "msg")pm/\
Yj entry pm 32=Word key/\w2n child+280<=w2n(pm+n2w 32)%w/\
YiO entry bs tx msg fence first key.
Theorem Yi0B(last:state 64 F)child r:mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->YF entry child ->YH child ->
(forall v,r=Some(panSem.Return v) ->Yi0A child) ->YE6(Yi guestFn_create_finish) ->evaluate(Yi guestFn_create_finish,entry)=(r,last) ->Yaf r ->lower<=clock last ->reg entry/\Yax entry ->reg last/\Yax last.
Proof.
intros M Owned Room Active ChildPlaced Targets Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s/\Yax s).
assert(P0:P entry)by exact Init.
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
exact(YtM s t bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm&key&Ch&Ms&Cell&Above&Held).
destruct(YgrU entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
destruct(Heap _ P0)as(hp&H&Al&Cap).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YgrW c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZr entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgrT entry c x child _ Fee Gl High)as(_&Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YYl x).
{ destruct(Yi09 entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YFN entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(YgM entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(YtM entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
apply(Move y last(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Hit)));[| | |exact Py].
+rewrite<-Back;exact(f_equal(@Yy _)Close).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbg.reached_byte_order _ _ _ _ Visit);reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg8f P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.
Lemma Yi0C {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)root p y:reached root entry p y ->YE6 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns root ->YE6 y lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p.
Proof.
intros Path All x fin hp len v Hit.
exact(All x fin hp len v(Yn _ _ _ _ _ _ Path Hit)).
Qed.
End QMv.
Module QcKB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QDb Qeq.
Import SiteTracker QDC Qd0 Qpz QY Qao QN QT QU.
Import QbR4 QAK QaF Qac QJ.
Import extra.
Import Qb6 QmR QMv QcKA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yi0D {F}(e u:state 64 F)q args rec kind child pm:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->YF e child ->Yj e rec 40=panSem.Word pm ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "create_finish")args ->kind=n2w 2/\Yj e child 160=panSem.Word(n2w 0) /\Yl u=Yl e/\
args=[Var Local(strlit "msg");Var Local(strlit "child")] /\
Ya u(strlit "msg")pm/\Ya u(strlit "child")child.
Proof.
intros Cur Tag Active Field R Here.
destruct(decide(kind=n2w 2))as[Eq|Other].
2:{ exfalso;exact(QbR4.YgAe e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;contradiction. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YF in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev3 with eval ?sn _=Some ?a=>assert(T:a=ValWord pm)by(apply(YEC sn rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Br in Rb,Pb.
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
split.
{ lazymatch type of Test2 with eval ?sn _=Some _=>refine(Yi07 sn child k _ Test2 Br2);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end. }
adv Pa Ra Here.
destruct(YfS7 _ _ _ _ Ra)as[(-> & ->)|(p&s&Step&Sub)].
- split;[reflexivity|split;[exact(eq_sym(proj2 Here))|]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- inversion Step;subst;exfalso;pose proof(YfF _ _ _ _ _ _ Sub Here)as I;vm_compute in I;exact I.
Qed.
Definition Yi0E {F}(e:state 64 F)bs tx msg fence first(child:word 64)rec:=exists kind pm,Yj e rec 16=panSem.Word kind/\Yj e rec 40=panSem.Word pm/\
(kind=n2w 2 ->Yj e child 160=panSem.Word(n2w 0) ->exists key,Yj e pm 32=panSem.Word key/\
w2n child+280<=w2n(pm+n2w 32)%w/\YiO e bs tx msg fence first key).
Theorem Yi0F {F}(e u:state 64 F)q args rec child bs tx msg fence first b ls rt:code u=Yh ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->YF e child ->Yi0E e bs tx msg fence first child rec ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "create_finish")args ->QJ.entry_call u(strlit "create_finish")args b ls rt ->let call:=set_locals ls(dec_clock u)in
YF call child/\Yi0A call bs tx msg fence first child.
Proof.
intros C Cur Active(kind&pm&Tag&Field&Held)R Here(vs&V&L&_)call.
destruct(Yi0D e u q args rec kind child pm Cur Tag Active Field R Here)as(Eq&Clean&Frame& -> &Message&Kid).
destruct(Held Eq Clean)as(key&Cell&Above&Own).
cbn[extra.OPT_MMAP eval]in V;rewrite Message,Kid in V;injection V as<-.
assert(Fn:FLOOKUP Yh(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yi guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[change(YF(Yl u)child);rewrite Frame;exact Active|].
exists pm,key;split;[reflexivity|split;[reflexivity|]].
split;[change(Yj(Yl u)pm 32=panSem.Word key);rewrite Frame;exact Cell|].
split;[exact Above|].
exact(Yqv e call bs tx msg fence first key(Ya4 e call bs tx msg fence first Frame)Own).
Qed.
End QcKB.
Module QcKC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qhe Qb6 Qqz QU6 Qdb QY QdY QhU QcZ QZ Qap QbV QaF Qac QcKA QcKB QN QmR Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition Yi0G {F}(en:state 64 F)bs tx msg fence first:=exists child rec parent,YF en child/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent/\YH child/\YH parent/\
Yi0E en bs tx msg fence first child rec.
Definition Yi0H {F}(pre:state 64 F)bs tx msg fence first:=forall child rec parent prev pm rest,YaM pre child rec((parent,prev)::rest) ->YiM pre rec parent prev(n2w 2)pm ->Yj pre child 160=panSem.Word(n2w 0) ->exists key,Yj pre pm 32=panSem.Word key/\
w2n child+280<=w2n(pm+n2w 32)%w/\YiO pre bs tx msg fence first key.
 
Lemma Yi0I {F}(start pre a ep en:state 64 F)bs tx msg fence first:code a=Yh ->Yl a=Yl pre ->YbS start pre ->Yi0H pre bs tx msg fence first ->evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->Yka a ep ->Yi0G en bs tx msg fence first.
Proof.
intros C Same Bank Held Run Test Entry Protected.
pose proof(YoD pre a en(YmE pre a Same)
(YoD a ep en Protected(YmE ep en Entry)))as Through.
destruct(YYN start pre ep en Bank Test Entry Through)as(child&rec&parent&prev&kind&pm&rest&Chain&Link&_&Fc&_&_&_&Fp&_&Act&Cur&Par&_&Kind&Message).
exists child,rec,parent;refine(conj Act(conj Cur(conj Par(conj Fc(conj Fp _))))).
exists kind,pm;refine(conj Kind(conj Message _)).
intros Eq Clean;subst kind.
assert(Zero:Yj pre child 160=panSem.Word(n2w 0)).
{ unfold Yj in Clean;rewrite(proj1 Through)in Clean;[exact Clean|].
change(w2n Yz)with scratchStart.
destruct Fc as(Low&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(A:YF a child)by(change(YF(Yl a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yj a child 160=panSem.Word(n2w 0))by(change(Yj(Yl a)child 160=panSem.Word(n2w 0));rewrite Same;exact Zero).
pose proof(eq_trans Entry(eq_trans(Yi08 a ep child C A Z Run)Same))as Frame.
destruct(Held child rec parent prev pm rest Chain Link Zero)as(key&Cell&Above&Al&Own).
exists key;split;[exact(eq_trans(f_equal(fun z:state 64 F=>Yj z pm 32)Frame)Cell)|].
split;[exact Above|exact(Yqv pre en bs tx msg fence first key(Ya4 pre en bs tx msg fence first Frame)(conj Al Own))].
Qed.
End QcKC.
Module Qkq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QkL Qhe QbbB QY Qgq Qh5 QZ FrameIterationWork Qba QbV QaF Qbx Qa1 QbO QcKC Qct Qa8 Qi1 QoS.
Import QmR.
Open Scope N_scope.
Local Opaque evaluate.
Section Targets.
Context {F:Type}(bs tx msg fence first:word 64).
Local Abbreviation S:=(state 64 F).
Definition Yi0J(s:S)p r:=Yj s r 16=panSem.Word(n2w 2) ->forall pm,Yj s r 40=panSem.Word pm ->exists key,Yj s pm 32=panSem.Word key/\
w2n(p:word 64)+280<=w2n(pm+n2w 32)%w/\Ycb s bs tx msg fence first key.
Definition Ynz(s:S):=forall ev rec tail,YaM s ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0J s p r.
Lemma Yi0K s:Ynz s ->Yi0H s bs tx msg fence first.
Proof.
intros Keys child rec parent prev pm rest Chain(_&_&Tag&Field)_.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key&Addr&Gap&Al&_&Held).
exists key;exact(conj Addr(conj Gap(conj Al Held))).
Qed.
Lemma Yi0L(s:S):Yne s ->Ynz s.
Proof.
intros(e&r&E&R&Tag)ev rec tail(A&B&Ch).
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(YlC _ e r _ Ch _(spill_root s e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as<- <-.
rewrite Tag in T;discriminate T.
Qed.
Lemma Yi0M(s:S)ev rec tail:YaM s ev rec tail ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0J s p r) ->Ynz s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma Yi0N(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yd1 s t ev rec ->YeT s t bs tx msg fence first ->forall p r,List.In(p,r)((ev,rec)::tail) ->Yi0J s p r ->Yi0J t p r.
Proof.
intros N Obs Pass p r I Old Tag pm Field.
pose proof(proj1(YpS _ _ _ _ _ N))as Links.
assert(Keep:forall i,List.In i YayD ->Yj t r i=Yj s r i)by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag,Field by(cbn;tauto).
destruct(Old Tag pm Field)as(key&Cell&Above&Held).
exists key;split;[|exact(conj Above(YR6 s t bs tx msg fence first key Pass Held))].
unfold Yj;rewrite Obs;[exact Cell|].
pose proof(YgYl _ _ _ N ev rec(or_introl eq_refl)).
assert(High:w2n ev+280<=w2n(pm+n2w 32)%w).
{ destruct I as[E|J];[now injection E as<- <-|].
pose proof(proj1(YlG _ _ _ _ _ N p r J)).
pose proof(YgYl _ _ _ N p r(or_intror J));lia. }
split;[now right|intro Eq];rewrite Eq in High.
rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yi0O(s t:S)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yd1 s t ev rec ->YeT s t bs tx msg fence first ->Ynz s ->Ynz t.
Proof.
intros C N A R Obs Pass Old.
pose proof(proj1(YpS _ _ _ _ _ N))as Links.
apply(Yi0M t ev rec tail(conj A(conj R(YpA s t ev rec _ _(proj2(proj2 C))Links Obs)))).
intros p r I;exact(Yi0N s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.
Lemma Yi0P(s t:S)child top parent prev tail root stack:YaM s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YaM t parent prev tail ->Yd1 s t parent prev ->YeT s t bs tx msg fence first ->Ynz s ->Ynz t.
Proof.
intros C N Ct Obs Pass Old;apply(Yi0M _ _ _ _ Ct).
intros p r I;exact(Yi0N s t parent prev tail root stack N Obs Pass p r I(Old child top _ C p r(or_intror I))).
Qed.
Lemma Yi0Q(s t:S)ev rec tail root stack child top:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaM t child top((ev,rec)::tail) ->Yd1 s t ev rec ->YeT s t bs tx msg fence first ->Yi0J t child top ->Ynz s ->Ynz t.
Proof.
intros C N Ct Obs Pass New Old;apply(Yi0M _ _ _ _ Ct).
intros p r[Eq|I];[injection Eq as<- <-;exact New|].
exact(Yi0N s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.
 
End Targets.
End Qkq.
Module Qiu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qba Qbx Qa1 QaK Qcg QaE QJ Qac QN Qat QiT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
 
Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:=
|Yi0R:live_history Live s(Yc0 s)
|history_next x y:live_history Live s x ->Qbx.driver_prefix s x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Live x ->(Yam Yap y=true ->Live y) ->live_history Live s y.
Theorem Yi0S {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->Live s ->Result s ->
(forall x y j,(exists pre,Qbx.driver_prefix s pre/\live_history Live s pre/\Yam Yap pre=true/\x=dec_clock pre) ->reached driver s YU x ->evaluate(YU,x)=(None,y) ->source_work YI YU x=Some j ->lower<=clock y ->Live x ->Result y/\(Yam Yap y=true ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaL YI driver s)as(k&W).
destruct(YahW s t rv k Run W)as(fin&j&Trace&End&_);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qbx.driver_prefix s u ->live_history Live s u ->reached driver s Yb7 u ->Result u ->(Yam Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBh _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R&L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yi0R Live s) (YaxJ s));[exact(Rf s(Yc0 s)eq_refl R0)|intros _;exact(Lf s(Yc0 s)eq_refl L0)].
Qed.
End Qiu.
Module Qms.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Definition YdE(Live:state 64 F->Prop) (s a:state 64 F)lower:=exists pre,Qbx.driver_prefix s pre/\Yam Yap pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\live_history Live s pre.
Definition YZ5(s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdE L s a lower ->L a ->L b).
Lemma Yi0T a out hp:mapped a ->owns packet bytes ->w2n msg+176<=w2n packet ->memaddrs out=memaddrs a ->be out=be a ->Yo a hp ->
(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->G a ->G out.
Proof.
intros Ma Owned Room Dom Byte H Keys Words(Reg&Links).
pose proof(proj1 Reg)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
+refine(YgM a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtM a out bs tx msg fence first owns hp hp(proj1 Reg)Frame Links).
Qed.
Theorem Yi0U(s t:state 64 F)rv lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->YZ5 s lower ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Init(Finish&Other)Run Time.
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y)ev rec);now rewrite E]]]]. }
apply(Yi0S L G s t rv lower Lf Gf Init(proj1 Init));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeL _ On0)as(w&_&_&Pos);lia. }
destruct(YbMV driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
- assert(Origin:YdE L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact Z]].
+intro On;destruct(YeL _ On)as(w&Guard&Pos&_).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(YeK a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi0T a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qms.
Module QcKD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QxY QkL Qbd9 QFa Q0m Qhe QbfE QB9 Qb6 Qbcq Qdb QY Qgq Qh5 QbV QaF QbO QjN QJ Qac Qkq Qa8 Qi1 QmR.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yi0V {F}(s t:state 64 F)bs tx msg fence first:Yl t=Yl s ->Ynz bs tx msg fence first s ->Ynz bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail(A&B&Ch)p r I Tag pm Field.
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(Yie t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold Yj in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key&Cell&Gap&Held).
exists key;split;[unfold Yj;now rewrite Mem|].
exact(conj Gap(Yca s t bs tx msg fence first key(Ya4 s t bs tx msg fence first Frame)Held)).
Qed.
Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Local Abbreviation Keys:=(Ynz bs tx msg fence first).
Lemma Yi0W(start s t:S)child top parent prev tail:YbS start s ->YaM s child top((parent,prev)::tail) ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yd1 s t parent prev ->YeT s t bs tx msg fence first ->Keys s ->Keys t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YlC _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
intros Act Cur Obs Pass Old.
refine(Yi0P bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest&L);injection L as<- <- <-.
exact(YpA s t parent prev _ _ More(proj1(YpS _ _ _ _ _ Sub))Obs).
Qed.
End Switch.
End QcKD.
Module QcKE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qey Qox Qdb QkD FrameIterationWork Qba QbK Qbx Qa1 QaK Qcg Qai QaE QoH Qej Qer QdF QJ Qkq Qcb QN Qn4 QG Qat.
Import Qiu.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Definition Yi0X {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->YbS start y/\Ynz bs tx msg fence first y.
Definition Yi0Y {F}(start head:state 64 F)cut bs tx msg fence first(Live I:state 64 F->Prop) :=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->YbS start x ->Ynz bs tx msg fence first x ->I x ->I y.
End QcKE.
