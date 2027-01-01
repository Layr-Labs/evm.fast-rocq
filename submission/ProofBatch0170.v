From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0041 ProofBatch0043 ProofBatch0004 ProofBatch0015 ProofBatch0001 ProofBatch0014 ProofBatch0017 ProofBatch0034 ProofBatch0042 ProofBatch0018 ProofBatch0019 ProofBatch0006 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0020 ProofBatch0011 ProofBatch0044 ProofBatch0021 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0155 ProofBatch0005 ProofBatch0156 ProofBatch0002 ProofBatch0010 ProofBatch0012 ProofBatch0009 ProofBatch0157 ProofBatch0165 ProofBatch0161 ProofBatch0008 ProofBatch0068 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0038 ProofBatch0076 ProofBatch0082 ProofBatch0084 ProofBatch0093 ProofBatch0089 ProofBatch0092 ProofBatch0036 ProofBatch0066 ProofBatch0067 ProofBatch0058 ProofBatch0054 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0123 ProofBatch0145 ProofBatch0134 ProofBatch0129 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0029 ProofBatch0077 ProofBatch0139 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0053 ProofBatch0039 ProofBatch0128 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0047 ProofBatch0087 ProofBatch0086 ProofBatch0132 ProofBatch0146 ProofBatch0061 ProofBatch0025 ProofBatch0158 ProofBatch0160 ProofBatch0144 ProofBatch0159 ProofBatch0037 ProofBatch0162 ProofBatch0164 ProofBatch0169 ProofBatch0064 ProofBatch0073 ProofBatch0163 ProofBatch0040 ProofBatch0046 ProofBatch0056 ProofBatch0097 ProofBatch0055 ProofBatch0062 ProofBatch0088 ProofBatch0079 ProofBatch0143 ProofBatch0060 ProofBatch0085 ProofBatch0096 ProofBatch0101 ProofBatch0127 ProofBatch0078 ProofBatch0102 ProofBatch0069 ProofBatch0111 ProofBatch0124 ProofBatch0109 ProofBatch0103 ProofBatch0072 ProofBatch0131 ProofBatch0114 ProofBatch0104 ProofBatch0118 ProofBatch0051 ProofBatch0028 ProofBatch0075 ProofBatch0130 ProofBatch0141 ProofBatch0070 ProofBatch0094 ProofBatch0167 ProofBatch0074 ProofBatch0137 ProofBatch0115 ProofBatch0135 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0113 ProofBatch0049 ProofBatch0117 ProofBatch0071 ProofBatch0050 ProofBatch0168 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0105 ProofBatch0112 ProofBatch0166 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations SourceAllocation Parameters BaselineCompiler SourceDeclarations MachineConfigCorrect MachineInterference SourceFacts BackendConfigFacts BaselineArtifactLayout.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation HeaderInstallation BitmapSeparation ArtifactFacts NativeEntryResources SourceMemoryInstallation.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Lia Relations ZArith Setoid.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof.
From Galette.cakeml.compiler.backend Require wordLang stackLang stack_to_lab lab_filter stack_alloc backend_common word_to_stack stack_rawcall stack_remove stack_names backend data_to_word bvl_to_bvi labLang lab_to_target word_to_word wordConvs word_depth word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof stack_to_labProof stack_rawcallProof stack_allocProof stack_namesProof lab_filterProof word_gcFunctions backendProof word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof word_depthProof.
From InitE.Compilation Require StackNames WordPipeline Stack RawCalls CompilerConfig StackAllocation StackRemoval FrontendCrep FrontendLoops FrontendWords Sections Target Complete ConcreteCertificate Frontend Maximum.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.semantics Require wordConvs wordSem stackSem stackProps labSem targetSem backendProps targetProps labProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts consts_with permute_swap.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From InitE.Target Require RegisterNameFacts Configuration ReducedTypes.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.semantics.proofs Require evaluateProps semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem.
Module QdlR.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qcz Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qcz Qds Qfo Qcg QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdlO QdlP.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdlQ QlM QnC QM3.
  Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition set_only_row:YbJ:=(strlit "htab_set",([top;top;top],YmN)).
Definition set_plan:list(mlstring*list rng):=[(strlit "get_code",[top;top]);(strlit "warm_address",[top])].
Definition set_table T X P:=fold_live lean_rate T X P 200 set_plan(set_only_row::low_high T X P).
Definition fee_or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition set_fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in(fee_or_zero(Qhf.Ybh R(strlit "get_code") [top;top]),fee_or_zero(Qhf.Ybh R(strlit "warm_address") [top]), (fee_or_zero(Qhf.Ybh(low_high T X P) (strlit "get_code") [top;top]),fee_or_zero(Qhf.Ybh(low_high T X P) (strlit "warm_address") [top])))).
Print set_fees.
Definition set_rows:list YbJ:=Eval vm_compute in[(strlit "get_code",([top;top],fst(fst set_fees)));(strlit "warm_address",([top],snd(fst set_fees)))].
Definition same_rngs(a b:list rng):bool:=Nat.eqb(List.length a) (List.length b) &&List.forallb(fun p:rng*rng=>(fst(fst p)=?fst(snd p)) &&(snd(fst p)=?snd(snd p))) (List.combine a b).
Definition row_in(R:list YbJ) (r:YbJ):bool:=List.existsb(fun a:YbJ=>Ydc(fst a) (fst r) &&(same_rngs(fst(snd a)) (fst(snd r)) &&(snd(snd a)=?snd(snd r))))R.
Lemma same_rngs_eq a b:same_rngs a b=true ->a=b.
Proof.
unfold same_rngs;intro H;apply andb_true_iff in H as[L E];apply Nat.eqb_eq in L.
revert b L E;induction a as[|[x y]a IH];intros[|[z w]b]L E;try discriminate L;[reflexivity|].
cbn[List.combine List.forallb fst snd]in E;apply andb_true_iff in E as[E1 E2];apply andb_true_iff in E1 as[E1 E3].
apply N.eqb_eq in E1,E3;subst;f_equal;apply IH;[injection L as L;exact L|exact E2].
Qed.
Lemma row_in_in R r:row_in R r=true ->List.In r R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);destruct r as[f[k n]];cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(Yc8 g f)as[->|];[|discriminate E1];apply same_rngs_eq in E2;apply N.eqb_eq in E3;subst;exact I.
Qed.
Lemma set_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=set_table T X P in List.forallb(row_in R)set_rows)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma set_row_holds:(forall u,reached root start setb u ->QTD.set_ok u) ->Ybs lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(YkbU lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma set_table_hold:(forall u,reached root start setb u ->QTD.set_ok u) ->List.Forall(Ybs lean_rate root start) (set_table T op_loops P).
Proof.
intro Ok;unfold set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(set_row_holds Ok)|exact(low_high_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) ->Q7c.YkI root start ->List.Forall(Ybs lean_rate root start)set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(row_in_in _ _(proj1(List.forallb_forall _ _)set_checked a Ia))as Ra;cbv zeta beta in Ra.
intros ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code \/body=Yh guestFn_warm_address).
{ destruct Ia as[<-|[<-|[]]];cbn[fst]in D.
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "get_code")=Some(ps0,(Yh guestFn_get_code,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);rewrite Dg in D;injection D as _<- _;now left.
- assert(Dg:exists ps0 sh0,FLOOKUP Yi(strlit "warm_address")=Some(ps0,(Yh guestFn_warm_address,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct Dg as(ps0&sh0&Dg);rewrite Dg in D;injection D as _<- _;now right. }
refine(proj1(List.Forall_forall _ _)(set_table_hold body s _ _ _(fun u Ru=>Rd body s u Eb At Ru))a Ra ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
Qed.
End QdlR.
Module QdlS.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QBL QEz QF2 QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdlO QdlP.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdlQ QM3 QlM QgD.
Import QdlR.
  Definition gao:=strlit "get_account_optional".
Definition call_names:list mlstring:=List.map strlit["get_account";"is_account_alive";"ext_code_of";"calculate_delegation_cost";"increment_nonce";"move_ether";"frame_prologue";"frame_start";"start_child";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition op_names:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_selfbalance";"op_selfdestruct"].
Definition call_plan:=Eval vm_compute in List.filter(fun a:mlstring*list rng=>List.existsb(Ydc(fst a))call_names) (List.app later_names(List.app YEG Yyi)).
Definition read_rows T X P:=fold_live lean_rate T X P 200[(strlit "htab_get",[top;top])] (low_high T X P).
Definition or_zero(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition read_fees T X P R:=(or_zero(Qhf.Ybh R(strlit "htab_get") [top;top]),or_zero(lwalk lean_rate T X P R 200[]YU8),or_zero(lwalk lean_rate T X P R 200[]YtQ),or_zero(lwalk lean_rate T X P R 200[]YeZ),or_zero(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))).
Definition fees:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in read_fees T X P(read_rows T X P)).
Definition get_fee:=Eval vm_compute in fst(fst(fst(fst fees))).
Definition zero_fee:=Eval vm_compute in snd(fst(fst(fst fees))).
Definition test_fee:=Eval vm_compute in snd(fst(fst fees)).
Definition witness_fee:=Eval vm_compute in snd(fst fees).
Definition back_fee:=Eval vm_compute in snd fees.
Lemma fees_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_rows T X P in YdF(Qhf.Ybh R(strlit "htab_get") [top;top])get_fee&&(YdF(lwalk lean_rate T X P R 200[]YU8)zero_fee&&(YdF(lwalk lean_rate T X P R 200[]YtQ)test_fee&& (YdF(lwalk lean_rate T X P R 200[]YeZ)witness_fee&&YdF(lwalk lean_rate T X P R 200[] (panLang.Return(panLang.Var panLang.Local(strlit "a"))))back_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma five a b c d e:a&&(b&&(c&&(d&&e)))=true ->a=true/\b=true/\c=true/\d=true/\e=true.
Proof. destruct a,b,c,d,e;cbn;intro H;try discriminate H;auto 6. Qed.
Definition ready_fee:N:=Eval vm_compute in Yl6 zero_fee test_fee witness_fee back_fee.
Lemma ready_fee_is:Yl6 zero_fee test_fee witness_fee back_fee=ready_fee.
Proof. vm_compute;reflexivity. Qed.
Print ready_fee.
Definition call_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],ready_fee))::read_rows T X P).
Definition set_ops:list mlstring:=List.map strlit["op_call";"op_callcode";"op_delegatecall";"op_staticcall"].
Definition set_call_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],ready_fee))::read_rows T X P)).
Definition plain_fee(R:list YbJ)f:N:=or_zero(Qhf.Ybh R f[]).
Definition call_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(Ydc f)set_ops then Q else R)f)))op_names).
Print call_rows.
Definition has_row(R:list YbJ)f n:bool:=List.existsb(fun a:YbJ=>Ydc(fst a)f&&(match fst(snd a)with[]=>true|_=>false end&&(snd(snd a)=?n)))R.
Lemma has_row_in R f n:has_row R f n=true ->List.In(f,([],n))R.
Proof.
intro H;apply List.existsb_exists in H as([g[l m]] &I&E);cbn[fst snd]in E.
apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3].
destruct(Yc8 g f)as[->|];[|discriminate E1];destruct l;[|discriminate E2];apply N.eqb_eq in E3;subst m;exact I.
Qed.
Lemma call_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=call_table T X P in let Q:=set_call_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(Ydc(fst a))set_ops then Q else R) (fst a) (snd(snd a))))call_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_rows_hold:List.Forall(Ybs lean_rate root start) (read_rows T op_loops P).
Proof. unfold read_rows;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_high_hold root start Given Pre Hot)]. Qed.
Lemma account_row:Yod root start ->Ybs lean_rate root start(gao,([top],ready_fee)).
Proof.
intros Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&K).
destruct(five _ _ _ _ _ fees_checked)as(Q1&Q2&Q3&Q4&Q5).
rewrite<-ready_fee_is.
exact(account_alive lean_rate ltac:(vm_compute;discriminate)root start bs pl rows n bo arr tx log builder msg fence first key T op_loops P(read_rows T op_loops P) (op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot)read_rows_hold zero_fee(YdT _ _ Q2)test_fee witness_fee back_fee(YdT _ _ Q3) (YdT _ _ Q4) (YdT _ _ Q5)s K At M H).
Qed.
Lemma call_table_hold:Yod root start ->List.Forall(Ybs lean_rate root start) (call_table T op_loops P).
Proof.
intro Rd;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(account_row Rd)|exact read_rows_hold].
Qed.
End Under.
End QdlS.
Module QdlT.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem Qak.
Import Qfl Qj2 Qyl QaP QbM QY.
Import Qcz QJ QY QvJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import QAt Qhf Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum QbM Qab.
Import QhT QU QIm Qsp.
Import Qcz Qds Qfo Qcg QEz QF2 Qnv Qxq QdbT QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QaS QJ QY QeQ Qao Qg2 QaP Qm0 Qag Qcz Qme Qav.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ QY Qav Qag QaS.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker Qae.
Import Basic.
Import Qak Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl QDN Qa2 QFR QGU QHQ QjS Qjq QDA Qdx Qcz Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ Qnv QhT Qsp QGP QKa QeW Qak Qff QKA QdbT.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdcA.
Import QdcB.
Import QdcA QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdbT QdlO QdlP QdlQ QM3 QlM QgD.
Import QdlR.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab QKp Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qak Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe Qan Qae QQ.
Import Parameters.
Import HostMemory.
Import Qc7 Qas QT QU QQ Qkt QJ QgY Qab Qnu QN QaT QaJ Qat QiA QlQ QpZ Qae QM3 QRV QVC QyD QnC Qhf QeC QdH Qak Qvg.
Import QcK Qav QSs Qoj QAM Qut QaD Qau Qag QlM QdlS QJe Q9R QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live.
  Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition leaf_name:=strlit "ws_account_leaf".
Definition witness_new T X P:=fold_live lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] ((leaf_name,([top],leaf_price))::read_rows T X P).
Definition slab_fee:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in or_zero(lwalk lean_rate T X P(witness_new T X P)200[]YeZ)).
Lemma slab_fee_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in YdF(lwalk lean_rate T X P(witness_new T X P)200[]YeZ)slab_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Definition start_step(l:list funname):list funname:=List.map fst(List.filter(fun it=>negb(List.forallb(fun k=>keeps_key k(fun f=>negb(in_list l f))(fst(snd(snd it))))YiO))(functions guestAst)).
Definition start_writers:list funname:=Eval vm_compute in Nat.iter 12 start_step[].
Print start_writers.
Definition past_start(f:funname):bool:=negb(in_list start_writers f).
Lemma pins_closed:List.forallb(fun k=>List.forallb(entry_ok k past_start)(functions guestAst))YiO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma keys_run {F} (p:prog 64) (x y:state 64 F)r:code x=Yi ->List.forallb(fun k=>keeps_key k past_start p)YiO=true ->evaluate(p,x)=(r,y) ->forall k,List.In k YiO ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Proof.
intros Cx Ok E k I;pose proof(proj1(List.forallb_forall _ _)Ok k I)as Kp.
exact(Yao k past_start(proj1(List.forallb_forall _ _)pins_closed k I)(p,x)Cx Kp _ _ E).
Qed.
  Definition leaf_mark(p:prog 64):bool:=Yj2 p leafb.
Definition leaf_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[leaf_name].
Definition leaf_safe f:=negb(in_list leaf_users f).
Lemma leaf_closed:forallb(YaD leaf_mark leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition ask_body:prog 64:=Yh guestFn_ws_get_account_optional.
Definition ask_rest:prog 64:=match ask_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma ask_shape:ask_body=DecCall(strlit "leaf")(Comb[One;One;One])leaf_name[Var Local(strlit "addr")]ask_rest/\ excludes_site leaf_mark leaf_safe ask_rest=true/\leaf_mark ask_body=false/\leaf_mark YeZ=false/\ excludes_site leaf_mark leaf_safe(panLang.Return(Var Local(strlit "a")))=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma leaf_root:forallb(YaD leaf_mark(in_list(YjQ leafb)))(functions guestAst)=true/\ forallb(excludes_site leaf_mark(in_list(YjQ leafb)))(YBP leafb)=true/\forallb(in_list(YjQ leafb))(ep_callees leafb)=true/\leaf_mark leafb=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma marks_keep:List.forallb(fun k=>keeps_key k past_start(mark_at "ts" 8))YiO=true/\ List.forallb(fun k=>keeps_key k past_start(Yh guestFn_record_pre_state_read))YiO=true.
Proof. split;vm_compute;reflexivity. Qed.
Section Read.
Context {F:Type}.
Local Abbreviation C:=lean_rate.
Lemma Rate:12<=C.
Proof. vm_compute;discriminate. Qed.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first key:word 64.
Local Abbreviation marks:=(@QlM.marks F bs pl rows n bo arr tx log builder msg fence first key).
Local Abbreviation get_fee:=QdUs.get_60.
Variables ws child nib:word 64.
Variable kinds:word 64 ->trie_block_kind.
Variable live:word 64 ->Prop.
Local Abbreviation slab:=(fun x:state 64 F=>slab_forest x ws bs child nib kinds live).
Variables(root:prog 64)(start:state 64 F).
Lemma get_frame_passes i sh d q b(s:state 64 F):marks i s ->reached root start(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)s ->mapped s ->has_heap s -> (forall en,marks i en ->Yj en=Yj s ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)(YA(DecCall(strlit "w")sh(strlit "htab_get")(Yoa d)q)+(get_fee+b)).
Proof.
intros K At M H Q;apply YuU;[exact M| |].
- intros body ls rt(vs&Args&L&_).
destruct(YlI4 bs pl rows n bo arr tx log builder msg fence first d s(proj1 K))as(hp&row&Ptr&Lim&Slot&Ready).
assert(G:FLOOKUP(globals s)(strlit(YTB d))=Some(ValWord(YSm bs tx d)))by(destruct(YUe bs pl rows n bo arr tx log builder msg fence first key i s K);destruct d;assumption).
pose proof(YZf s(strlit(YTB d)) (YSm bs tx d)16 _ G Slot)as Loaded.
pose proof(proj2(proj2 K))as A;unfold Yoa in Args;cbn[OPT_MMAP]in Args;rewrite Loaded in Args.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-.
set(en:=set_locals _(dec_clock s)).
assert(E:Yj en=Yj s)by reflexivity.
refine(QdUs.YP1 C en hp row _ H).
split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact Lim|]]]].
exact(Yv5 s en hp row E Ready).
- intros en Cr Me He Keep;assert(Fr:Yj en=Yj s).
2:{ refine(Q en(marks_frame bs pl rows n bo arr tx log builder msg fence first key i s en K Fr _)Fr(reached_child _ _ _ _ _ _ At Cr)Me He).
unfold Ya;rewrite Keep by discriminate;exact(proj2(proj2 K)). }
inversion Cr;subst;[reflexivity|].
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
match goal with E:evaluate(Yh guestFn_htab_get,?st)=(Some(panSem.Return ?v),?u) |-_=>exact(Ysl st u v(proj1 M)E)end.
Qed.
  Lemma region_low(x:state 64 F)a:Yak x bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n ws ->w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88) /\YD(n2w 88)(w2n bs+80-88)a.
Proof.
intros _ Low L U;split;[left;left;right;right;right;right;right;split;reflexivity|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Low;lia.
Qed.
Lemma slab_frame(x y:state 64 F):slab x ->Yj y=Yj x ->slab y.
Proof.
intros S E;refine(slab_move x y _ _ _ _ _ _ S(fun k _=>f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E)(fun a _ _=>f_equal(fun st:state 64 F=>memory st a)E)).
Qed.
Lemma kept_slab(x y:state 64 F):globals y=globals x \/(forall k,List.In k YiO ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Yak x bs pl rows n bo arr tx log builder msg fence first -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory y a=memory x a) ->slab x ->slab y.
Proof.
intros G Tb Keep Sl;pose proof Sl as(_&_&_&_&_&_&_&_&_&_&Fr&_).
refine(slab_move x y _ _ _ _ _ _ Sl _ _).
- destruct G as[G|G];[intros k _;now rewrite G|exact G].
- intros a L U;destruct(region_low x a Tb Fr L U)as(R&Cell);exact(Keep _ _ a R Cell).
Qed.
Lemma transaction_slab(x y:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->Ya x(strlit "addr")key ->evaluate(mark_at "ts" 8,x)=(None,y) ->slab x ->slab y.
Proof.
intros Tb M A E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj1 marks_keep)E))Tb _ Sl).
exact(Y51 x y bs tx msg fence first _(Build_record_table 8 20 24 32)"addr" key Tb(or_introl eq_refl)M A E).
Qed.
Lemma block_slab(x y:state 64 F)rv:Yak x bs pl rows n bo arr tx log builder msg fence first ->mapped x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return rv),y) ->slab x ->slab y.
Proof.
intros Tb M E Sl;refine(kept_slab x y(or_intror(keys_run _ x y _(proj1 M) (proj2 marks_keep)E))Tb _ Sl).
exact(YfYm x y bs tx msg fence first _ rv Tb M E).
Qed.
Local Abbreviation deep:=(fun x:state 64 F=>YaJ(w2n bs)(globals x)).
Lemma one_shot f body0(s:state 64 F)body ls rt:FLOOKUP Yi f=Some([(strlit "addr",One)],body0) ->mapped s ->Ya s(strlit "addr")key ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=fst body0/\Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof. exact(one_argument key f body0 s body ls rt). Qed.
Lemma leaf_entry(u s:state 64 F):mapped u ->Ya u(strlit "addr")key ->reached YeZ u leafb s ->Yj s=Yj u/\Ya s(strlit "addr")key.
Proof.
intros M A At;destruct ask_shape as(Sh&Ex1&N1&N2&Ex2);destruct leaf_root as(L1&L2&L3&L4).
destruct(QhE.step_call _ _ _ _ _ _ leaf_mark leafb s N2 L4 At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Cm.
pose proof(Qav.YaR _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals u)m))=Yi)Ex2 In)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot(strlit "ws_get_account_optional") (ask_body,One)u b ls rt ltac:(vm_compute;reflexivity)M A En)as(-> &Ax);cbn[fst]in In.
set(x:=set_locals ls(dec_clock u))in*.
assert(Mx:mapped x)by exact M.
rewrite Sh in In,N1.
destruct(QhE.step_call _ _ _ _ _ _ leaf_mark leafb s N1 L4 In)as[(b&l1&r1&En1&In1)|(b&l1&r1&val&m&En1&Run&_&_&In1)].
2:{ exfalso;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mx))as Cm.
pose proof(Qav.YaR _ _ leaf_closed _ _ _ s(Cm:code(set_var _ val(set_locals(locals x)m))=Yi)Ex1 In1)as X;rewrite L4 in X;discriminate X. }
destruct(one_shot leaf_name(leafb,Comb[One;One;One])x b l1 r1 ltac:(vm_compute;reflexivity)Mx Ax En1)as(-> &Ay);cbn[fst]in In1.
destruct(YmM(YjQ leafb)leafb _ leafb s L1 L2 L3(proj1 Mx:code(set_locals l1(dec_clock x))=Yi)In1 L4)as(_& ->).
split;[reflexivity|exact Ay].
Qed.
Lemma leaf_row(u:state 64 F):mapped u ->Ya u(strlit "addr")key ->slab u ->deep u ->Ybs C YeZ u(leaf_name,([top],leaf_price)).
Proof.
intros M A Sl(hp&Hp&Lo&Hi)ps body sh D s vs At Ms Hs _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi leaf_name=Some([(strlit "addr",One)],(leafb,Comb[One;One;One])))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(leaf_entry u s M A At)as(Fr&As).
refine(YoA C s leafb leaf_price ltac:(vm_compute;reflexivity)Ms Hs _).
refine(leaf_forest_work s ws bs child nib kinds live hp key Ms(slab_frame u s Sl Fr)As _ Lo Hi).
unfold Yn;rewrite(f_equal(fun st:state 64 F=>FLOOKUP(globals st)(strlit "heap_ptr"))Fr:FLOOKUP(globals s)(strlit "heap_ptr")=_);exact Hp.
Qed.
Lemma record_step(en u:state 64 F)i:marks i en ->mapped en ->slab en ->evaluate(record_call,en)=(None,u) ->slab u/\deep u/\Ya u(strlit "addr")key.
Proof.
intros(Tb&Ph&A)M Sl E.
pose proof Tb as(hp&_&_&_&H&_&Lim&B1&B2&B3&B4&B5&_).
destruct(Qjy.call_none _ _ _ _ E)as(b&ls&rt&v&z&En&Run& ->).
destruct(one_shot(strlit "record_pre_state_read") (record_body,One)en b ls rt ltac:(vm_compute;reflexivity)M A En)as(Eb&_);cbn[fst]in Eb;subst b.
split;[|split;[|exact A]].
- refine(slab_frame z(set_locals(locals en)z)_ eq_refl).
refine(block_slab(set_locals ls(dec_clock en))z v _ M Run(slab_frame en _ Sl eq_refl)).
exact(Ycu en(set_locals ls(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tb).
- refine(YGM record_call en _(w2n bs)None(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)_ E I).
exists hp;split;[exact H|lia].
Qed.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start YeZ u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->Ycl C u YeZ slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(YaW YeZ u)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate YeZ u(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM witness_rate YeZ u(Qff.Ybh hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold YeZ u more_extras G2)as Ts.
pose proof(few_paid_hold YeZ u G2 P2 H2)as Ps.
refine(walk_alive C YeZ u T X P(witness_new T X P)Ts(op_loops_hold YeZ u)Ps _ YeZ slab_fee u(YdT _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply fold_live_ok;[exact Ts|apply op_loops_hold|exact Ps|constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold YeZ u G2 P2 H2)]].
Qed.
Lemma slab_lookup i d q b(s:state 64 F):marks(Some i)s ->slab s ->reached root start(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q)))s ->mapped s ->has_heap s -> (forall en,marks(after i)en ->slab en ->reached root start q en ->mapped en ->has_heap en ->Ycl C en q b) ->Ycl C s(Seq(mark_at "ts" 8)(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d) (Seq YtQ q))) (1+(mark_fee+(YA(DecCall(strlit "w")pair_shape(strlit "htab_get")(Yoa d)panLang.Skip)+(get_fee+(1+(test_fee+b)))))).
Proof.
intros K Sl At M H Q;destruct(five _ _ _ _ _ fees_checked)as(_&_&Q3&_&_).
apply YiA;[exact(YlI7 C Rate bs pl rows n bo arr tx log builder msg fence first key _ s K M H)|].
intros u E Hu;pose proof(YlI6 C Rate bs pl rows n bo arr tx log builder msg fence first key i s u K M E)as Ku;pose proof(YI _ _ _ _ E M)as Mu.
pose proof(transaction_slab s u(proj1 K)M(proj2(proj2 K))E Sl)as Su.
refine(get_frame_passes(after i)pair_shape d(Seq YtQ q)_ u Ku(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Mu Hu _).
intros en Ke Fr Ae Me He;apply YiA.
{ exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ en(YdT _ _ Q3) (reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros v Ev Hv;destruct read_shapes as(_&_&_&_&e&r&Sh);rewrite Sh in Ev;pose proof(skip_none e r en v Ev)as ->.
rewrite<-Sh in Ev;exact(Q en Ke(slab_frame u en Su Fr) (reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ Ev))Me He).
Qed.
Lemma pre_state_slab(s:state 64 F):marks(Some false)s ->slab s ->reached root start(Yh guestFn_get_pre_state_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_pre_state_account_optional)(pre_fee zero_fee test_fee slab_fee).
Proof.
destruct read_shapes as(<- &_&Rg&_);intros K Sl At M H;unfold pre_program,pre_fee in*;rewrite Rg in*.
refine(slab_lookup false false(Seq record_call YeZ)_ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&Q2&_&_&_);apply YiA.
{ exact(YlI8 C Rate root start bs pl rows n bo arr tx log builder msg fence first key T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_(YdT _ _ Q2)None en Ke(reached_child _ _ _ _ _ _ Ae(seq_left_run _ _ _))Me He). }
intros u E Hu;destruct(record_step en u None Ke Me Se E)as(Su&Du&Au).
exact(witness_alive u(reached_child _ _ _ _ _ _ Ae(seq_right_run _ _ _ _ E))(YI _ _ _ _ E Me)Hu Su Du Au).
Qed.
Theorem account_slab(s:state 64 F):marks(Some true)s ->slab s ->reached root start(Yh guestFn_get_account_optional)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_get_account_optional)(Yl6 zero_fee test_fee slab_fee back_fee).
Proof.
destruct read_shapes as(_& <- &_&Rg&_);intros K Sl At M H;unfold YlIB,Yl6 in*;rewrite Rg in*.
refine(slab_lookup true true YlIA _ s K Sl At M H _).
intros en Ke Se Ae Me He;destruct(five _ _ _ _ _ fees_checked)as(_&_&_&_&Q5);apply YuU;[exact Me| |].
- intros body ls rt Enter.
destruct(one_shot(strlit "get_pre_state_account_optional") (Yh guestFn_get_pre_state_account_optional,One)en body ls rt ltac:(vm_compute;reflexivity)Me(proj2(proj2 Ke))Enter)as(Eb&A).
pose proof(reached_child _ _ _ _ _ _ Ae(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;cbn[fst]in Eb;subst body.
exact(pre_state_slab _(marks_frame bs pl rows n bo arr tx log builder msg fence first key(Some false)en(set_locals ls(dec_clock en))Ke eq_refl A) (slab_frame en _ Se eq_refl)Rb Me He).
- intros z Cr Mz Hz _;exact(walk_alive C root start T X P R(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (read_rows_hold root start Given Pre Hot)_ _ z(YdT _ _ Q5) (reached_child _ _ _ _ _ _ Ae Cr)Mz Hz).
Qed.
End Read.
  Definition slab_read {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live,marks bs pl rows n bo arr tx log builder msg fence first key(Some true)e/\slab_forest e ws bs child nib kinds live.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
Definition slab_reads {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_read e.
Lemma slab_reads_ready {F} root(s:state 64 F):slab_reads root s ->Yod root s.
Proof. intros R e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&ws&c&nib&ki&li&K&_);exact(ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ b(ex_intro _ msg(ex_intro _ fe(ex_intro _ fi(ex_intro _ key K))))))))))))). Qed.
Definition slab_account_fee:N:=Eval vm_compute in Yl6 zero_fee test_fee slab_fee back_fee.
Lemma slab_account_fee_is:Yl6 zero_fee test_fee slab_fee back_fee=slab_account_fee.
Proof. vm_compute;reflexivity. Qed.
Print slab_fee. Print ready_fee. Print slab_account_fee.
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) ->slab_reads root start ->Ybs lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&ws&child&nib&kinds&live&K&Sl).
rewrite<-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End QdlT.
Module QdlU.
Import byte.
Import Qll QDe QpG QpI Qdx Qav QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qan Qap QmG QJ Qab QN QG Qad QFj QH8 QcK Qxd Qaq QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QuF QJC QJu Qf1 QAM Qav QlM Q76 Qoj QhE Qsz QgD.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import Ast.
Import Qbe QT Qap QN Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qad Qm0 Qcz Qav.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker Qad.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qaq Qdx Qcz Qcg.
Import QGP QeW QKA QdbT.
Import Qdc2 QKB Qt1 QlU Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QlU QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QdcB.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdbT QM3 QlM QgD.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj QlU QcB Qc1 Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe Qan QcB.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QM3 QVC QnC Qhf QeC Qad QdH.
Import QcK Qav Qoj QAM QlM Qut QdlT QJe Qhe.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition slab_seen {F}(e:state 64 F):Prop:=exists bs ws child nib kinds live,FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\slab_forest e ws bs child nib kinds live.
Definition sees_slab {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_seen e.
Theorem both_reads {F} root(s:state 64 F):Yod root s ->sees_slab root s ->slab_reads root s.
Proof.
intros R Sl e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&K).
destruct(Sl e At)as(bs' &ws&c&nib&ki&li&G&Fo).
destruct(YUe bs pl rows n bo arr tx log b msg fe fi key(Some true)e K)as(G0&_);rewrite G0 in G;injection G as<-.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi,key,ws,c,nib,ki,li;exact(conj K Fo).
Qed.
Lemma seen_move {F}(x y:state 64 F)bs ws child nib kinds live:FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) ->slab_forest x ws bs child nib kinds live -> (forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->slab_seen y.
Proof.
intros G Fo K Me;exists bs,ws,child,nib,kinds,live;split;[rewrite K by(left;reflexivity);exact G|].
exact(slab_move x y ws bs child nib kinds live Fo(fun k I=>K k(or_intror I))Me).
Qed.
Lemma seen_frame {F}(x y:state 64 F):slab_seen x ->Yj y=Yj x ->slab_seen y.
Proof.
intros(bs&ws&c&nib&ki&li&G&Fo)E;refine(seen_move x y bs ws c nib ki li G Fo _ _).
- intros k _;exact(f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E).
- intros a _ _;exact(f_equal(fun st:state 64 F=>memory st a)E).
Qed.
  Theorem placed_slab {F}(e:state 64 F)ws bs nib:Ycm e ws bs ->FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals e)YaF=Some(ValWord nib) ->Yb5 e YcZ YcY YG ->w2n YG<=w2n ws ->w2n nib+64<=w2n ws ->w2n bs<=w2n Yy ->slab_seen e.
Proof.
intros(lo&hi&_&tab&bound&kinds&live&child&_&_&_&Ch&Top& (Blocks&Graph&_) &Sep&Lc&_)G W N0 K Fr Nw Lim.
exists bs,ws,child,nib,kinds,live;split;[exact G|].
refine(conj W(conj N0(conj K(conj Ch(conj Graph(conj Lc(conj _(conj(proj2 Blocks)(conj _(conj Lim(conj Fr Nw))))))))))).
- intros x Lx;pose proof(proj1 Blocks x Lx)as B;pose proof(Sep x Lx)as Sx;split;[|lia].
destruct Sx as[Sx|Sx];[|exact Sx].
exfalso;assert(0<Yc6(kinds x))by(destruct(kinds x);vm_compute;reflexivity);lia.
- lia.
Qed.
Lemma seen_enter {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->slab_seen s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\slab_seen(set_locals ls(dec_clock s)).
Proof.
intros C D R(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
exact(seen_frame s _ R eq_refl).
Qed.
Lemma head_seen {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->slab_seen z ->sees_slab body0 z) ->slab_seen e ->sees_slab(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(seen_enter e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaR _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem optional_slab {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab optional e.
Proof.
intros C R u At;rewrite(proj2(YmM(YjQ optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem get_account_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem alive_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>get_account_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem cost_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(head_seen _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Local Abbreviation named:=Qf1.named.
Theorem seen_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x))) ->sees_slab root s.
Proof.
intros C O All e At.
destruct(Yh9 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
End QdlU.
Module QdlV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ QbD Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QjV.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR Qbd Qa6 Qlh QaW QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG.
Import QkF Qat Qux QiM QtY QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR Qbd Qa6 Qlh QaW QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QkF Qat Qux QiM QtI Qcu Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QVo QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlU QdlT QJe Qag Qd3 Qhe Qju QbR QO1 Qcs5.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
  Lemma dispatch_pins:List.forallb(fun k=>keeps_key k past_start Yz)YiO=true/\List.forallb(fun k=>keeps_key k past_start Yev)YiO=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma bs_pin:List.forallb(entry_ok(strlit "bs")past_start)(functions guestAst)=true/\keeps_key(strlit "bs")past_start Yz=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma dispatch_keys {F}(s u:state 64 F)p:code s=Yi ->reached Yz s p u ->forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k.
Proof.
intros C At k[<-|I].
- exact(proj2(Yaf(strlit "bs")past_start(proj1 bs_pin)_ _ _ _ C(proj2 bs_pin)At)).
- exact(proj2(Yaf k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)(proj1 dispatch_pins)k I)At)).
Qed.
Lemma dispatch_ws {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws).
Proof. intros((hp&_&_&_&_&W) &_);exact(proj1 W). Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem dispatch_slab input ctxt s0 k(s:S)ws bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Ya1 start ws ->Ycm s ws bs ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->slab_seen s.
Proof.
intros D start Site Bs Lim(Fr&_&_&nib&Nb&Nw)Place Ws.
pose proof(Y22 input ctxt s0 k s _ s D Site(reached_root _ _))as No.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
assert(Keys:forall k,List.In k YiO ->FLOOKUP(globals s)k=FLOOKUP(globals st)k).
{ intros key I;exact(proj2(Yaf key past_start(proj1(List.forallb_forall _ _)pins_closed key I)_ _ _ _(YN _ _(proj1 M)_ _ Visit) (proj1(List.forallb_forall _ _)(proj2 dispatch_pins)key I)From)). }
refine(placed_slab s ws bs nib Place Bs Ws(eq_trans No Nb)_ Fr Nw Lim).
pose proof(YjHW start st M Base Visit)as(Ka&Kb&Kr).
split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem slab_self_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s YEP h ->Yj h=Yj s ->sees_slab YEP h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YF s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfh bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(seen_lexical[strlit "get_account"]YEP h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlIj in L.
assert(Pick:exists mid,evaluate(YrS,h)=(None,mid) /\lreach YlIi mid c y).
{ destruct(Y8P _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]]; [contradiction Here|exfalso;exact(Yfj _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(Yfy _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)]; [|exfalso;exact(Yfj _ _ _ _ _ _ Tail Here N2)].
assert(args=[YF3])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YI _ _ _ _ Fee Mh)as Mm.
assert(b=Yh guestFn_get_account)as ->by(rewrite(Qca.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(Y62 h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Y0p s h en ev(YNf s h ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YF en ev).
{ change(YF mid ev);unfold YF.
rewrite(Yao _ _(proj1 active_writer_table)(YrS,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
pose proof(dispatch_slab input ctxt s0 k s ws bs D Site Bs ltac:(lia)Work Place(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref))as Seen.
destruct Seen as(b2&w2&ch&nb&ki&li&Gb&Fo).
refine(get_account_seen en(proj1(YI _ _ _ _ Fee Mh))_).
refine(seen_move s en b2 w2 ch nb ki li Gb Fo(dispatch_keys s en _(proj1(path_mapped _ _ _ _ M Site)) (Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))Here En))_).
intros a L1 U1;apply Words;left.
pose proof Fo as(_&_&_&_&_&_&_&_&_&Li&_).
change(w2n Yy)with scratchStart in Li;lia.
Qed.
End Heads.
Definition opcode_slab(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->sees_slab(bodyof f)h).
Theorem slab_selfbalance_covered:opcode_slab(strlit "op_selfbalance")71.
Proof.
unfold opcode_slab,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=YEP)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(slab_self_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End QdlV.
Module QdlW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qak Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx QBV Qfp QtB Qfx.
Import Qhl QaT Q0Q QR6 QwK QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QWb QSf Qa7 Qah QYI Qll QZX QZP QIF Qb1 Qap QbR Q0B Q0A Qak QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QaF Qft QbD QaE Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QN QG Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKv QKi QuM.
Import QrM QSr QAO QKE QyF QcA.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QuM QD9 QDQ Qbk Qft Qpf QFd QyE QEI Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QuF Qkm.
Import QAM QxZ QRW QlM Quo Qav QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv QdlU QdlV QdlT QJe QrM QcA QLQ QAO.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition site_mark(f:mlstring)(p:prog 64):bool:=YjC[f]p||match p with Seq(If _(DecCall _ _ g _ _)_)_=>bool_decide(g=f)|_=>false end.
Local Abbreviation body_of:=(fun op=>Yh(Yax op)).
  Definition cut_head(f:mlstring)(q:prog 64):bool:=match q with|DecCall _ _ g _ q'=>bool_decide(g=f)&&excludes_site(YjC[f])(fun _=>true)q' |Seq(If _(DecCall _ _ g _ q')r)q''=>bool_decide(g=f)&&(excludes_site(YjC[f])(fun _=>true)q'&&(excludes_site(YjC[f])(fun _=>true)r&&excludes_site(YjC[f])(fun _=>true)q'')) |_=>false end.
Definition cut_good op f:bool:=match first_mark_before_call(site_mark f)f(body_of op)with|Some q=>cut_head f q&&Yjk Yns(effect_function YgSN 5)(before_mark(site_mark f)(YeM op)) |None=>excludes_site(YjC[f])(fun _=>true)(body_of op)end.
Lemma cuts_good:forallb(fun op=>forallb(cut_good op)YMD)[241;242]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cuts_same:forall op,op=241 \/op=242 ->forall f,List.In f YMD ->first_mark_before_call(site_mark f)f(body_of op)<>None ->before_mark(site_mark f)(body_of op)=before_mark(site_mark f)(YeM op).
Proof. intros op Op f I N;destruct Op as[->| ->];destruct I as[<-|[<-|[<-|[<-|[]]]]];first[vm_compute;reflexivity|exfalso;apply N;vm_compute;reflexivity]. Qed.
Lemma no_site f(p:prog 64) (s:S)c x args:excludes_site(YjC[f])(fun _=>true)p=true ->lreach p s c x ->YJ c f args ->False.
Proof.
intros E L Here;pose proof(YUb(YjC[f]) (YjC[f])_(YUc(YjC[f]) (YjC[f])_ _ _ _ E L))as No.
rewrite(YrK[f]_ _ _ Here ltac:(cbn;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity))in No;discriminate No.
Qed.
Lemma head_state f q(m:S)c x args:cut_head f q=true ->lreach q m c x ->YJ c f args ->x=m.
Proof.
intros H L Here;destruct q;cbn[cut_head]in H;try discriminate H.
- destruct q1;try discriminate H;destruct q1_1;try discriminate H.
apply andb_true_iff in H as[_ H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3].
destruct(Y8P _ _ _ _ _ L)as[->|[In|(v&_&In)]];[contradiction Here| |exfalso;exact(no_site _ _ _ _ _ _ H3 In Here)].
destruct(YEw _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[|exfalso;exact(no_site _ _ _ _ _ _ H2 In' Here)].
destruct(Yfy _ _ _ _ _ _ _ _ In')as[(_&E)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];[exact E|exfalso;exact(no_site _ _ _ _ _ _ H1 Tail Here)].
- apply andb_true_iff in H as[_ H].
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(_&E)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];[exact E|exfalso;exact(no_site _ _ _ _ _ _ H Tail Here)].
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
Theorem small_layout {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c x f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(body_of op)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->YzJ s tx ->List.In f YMD ->lreach(body_of op)h c x ->YJ c f args ->Layout x.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder Lay Links W1 W2 Targ Lk If L Here.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
assert(Good:cut_good op f=true).
{ pose proof(proj1(forallb_forall _ _)cuts_good op ltac:(destruct Op as[->| ->];cbn;auto))as Q;exact(proj1(forallb_forall _ _)Q f If). }
unfold cut_good in Good.
destruct(first_mark_before_call(site_mark f)f(body_of op))as[q|]eqn:Fm;[|exfalso;exact(no_site _ _ _ _ _ _ Good L Here)].
apply andb_true_iff in Good as[Hd Check].
destruct(YsW(site_mark f)f _ q h x c args Fm L Here)as(mid&Path&Rest).
pose proof(head_state f q mid c x args Hd Rest Here)as ->.
destruct(YfS _ _ _ _ _ Path)as(pre&Run&Data).
pose proof(cuts_same op Op f If(fun Z=>eq_ind(Some q)(fun o=>match o with Some _=>True|None=>False end)I None(eq_trans(eq_sym Fm)Z)))as Same;cbv beta in Same;rewrite Same in Run.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(YlQm cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X op _ pre None Op Check(ex_intro _ _ eq_refl)Mh Fr Gap(YeG s h ev rec MG Ex)Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr(YZA s h tx Lk MG(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Run Logic.I)as(_&Q&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B&_).
pose proof(Y8 _ _ _ _ L)as Rc.
refine(YtI cacheTag pre mid bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd(eq_sym Data))(conj _(conj _ _))).
- rewrite D0;exact(YbH _ _ _ _ Rc).
- rewrite B;exact(reached_byte_order _ _ _ _ Rc).
- intros;now rewrite(f_equal fst(eq_sym Data):memory mid=memory pre).
Qed.
  Theorem pinned_slab input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(_&item2&ad2&inner2& (Place2&Pref2) &_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Lemma small_body f(x:S)args b ls rt:mapped x ->List.In f YMD ->slab_seen x ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x)).
Proof.
intros M I Sl En;pose proof(seen_frame x(set_locals ls(dec_clock x))Sl eq_refl)as Se.
pose proof En as(vs&_&Look&_).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(get_account_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(alive_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(code_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(cost_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
Qed.
End TrackCache.
End QdlW.
Module QdlX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qtt Qab Qagp QT QDz QU QbMv Q6h QaE QaM QQ Qba Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qc5 Qaz Qbz Qak QblN QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Import Qab QPD QcVb QVM QJE QcP.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ QWt QblO QDl QEU Qas QT QDz QU Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B QG2 QHj QdF QcK QSs QD3 Qf1 QFj QAL Q06 QEp QhE QFk Q6t Q2T QbMz QbK Qav QlM.
Import Base Classical.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG QcP Qno Qdl QbZ Qap Qbu Qll QrK QrJ QrB QrO QvC.
Import QfL Qc5 QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qdm QJ Qaj QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2 Qaz.
Import QpX QcJ QfI Qn8 Qad Qah QgZ Qbp Qac QT QaE Qq6 QhO.
Import Qad Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 Qae Qan QfY Qa2 QoP QmB Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK Qls QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qdm Qaf QY Qng Qak.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qu0.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc QcP.
Import Qdl QbZ Qas Qco FrameIterationWork Qah QQ Qbu Qai QJ Qab Qvk QfI QN QG.
Import QkF Qat Qux QtI Qc5 QyF QAO QxZ Qav QlM QgD Quo QEm.
Import byte.
Import QDe QpI Qdx QzM QGJ QDl Qba QdF QEp Qbz QlS QAL QFk Qwz Qby QGK QHP QDs Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj Qtt QmG QJC QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qll QrK QrJ QrB QrO QvC QfL Qc5 Qq1 QoF QqG Qoz Qaj QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qad Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Qfp Ql5 Qae Qan QfY Qa2 QoP QmB Qbp QaP Qjv QbR QgZ QT Qil QiK Qls QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qdm Qaf QY Qng Qak.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK.
Import Qu0 IRBackCapBuilderShift.
Import Qf1 QhE Qvc QcP Qdl QbZ Qas.
Import Qco FrameIterationWork Qah QQ Qbu Qai.
Import QJ Qab Qvk QfI QN QG QkF Qat Qux QtI Qkm.
Import QAM QxZ QlM QgD Qsz Quo Qut Qav.
Import Parameters SourceSemantics.
Import Qan Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QY QN QG Qad Qdl QWL Qf8 Qut Qsz.
Import SiteTracker.
Import QdlT QJe Qhe QbR Qcs5 QgD QdlU QVT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qtt QQ Qac Qab Qaj Qaf QJ QN Qc5 Qae Qby Qak Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagp QT QDz QU QbMv Q6h QaE QaM QQ Qba Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qc5 Qaz Qbz Qak QblN QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Import Qab QPD QcVb QVM QJE QcP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ QWt QblO QDl QEU Qas QT QDz QU Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B QG2 QHj QdF QcK QSs QD3 Qf1 QFj QAL Q06 QEp QhE QFk Q6t Q2T QbMz QbK Qav QlM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition all_reads {F} (Seen:state 64 F->Prop)root(s:state 64 F):Prop:=forall e,reached root s optional e ->Seen e.
Definition placed_at {F} ws bs(e:state 64 F):Prop:=Ycm e ws bs/\FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n Yy.
Definition read_mark(p:prog 64):bool:=Yj2 p optional.
Theorem all_through {F} (Seen:state 64 F->Prop)names allow root(s:state 64 F):forallb(YqG names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->all_reads Seen b(set_locals ls(dec_clock x))) ->all_reads Seen root s.
Proof.
intros Closed Ok C All e At.
destruct(YmO names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YJ p getting args ->YcR move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->YQc site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(YdbM en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0156.QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0156.QAL.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0156.QAL.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0156.QAL.move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_reads_placed input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya1 start ws ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->all_reads(placed_at ws bs)move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycb en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->YQc site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(YUY x y bs tx(f_equal fst Same)Domain Byte))].
apply(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yrx x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(Y1A x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfv z bs key \/Yfp z tx 8 20 key/\Yfp z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yet z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QWt.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygo z bs tx key Ix Look).
- right;exact(Y2g z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(Yej en x z bs tx eq_refl Snap) (YVO input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(Y8H input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiV5 input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(Ycv bs key \/YgS u bs tx msg fence first key)).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Ynu tx key \/YgS u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgyI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiV4 bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(YfuA en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(((_&Place&Pref) &_) &Tables&_).
assert(Fe:Yj e=Yj caller)by(subst e;reflexivity).
destruct(YoN caller e ws item kb bs pl rows n bo arr tx log builder msg fence first Fe(conj Place Pref))as(Pe& (Q&_)).
split;[exact Pe|].
destruct Q as(q&_&_&_&_&W);split;[exact(proj1 W)|].
destruct Tables as((hp&_&_&_&_&_&Lm&A1&A2&A3&A4&A5&Bs&_) &_).
split;[|lia].
exact(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>FLOOKUP(globals st)(strlit "bs"))Fe)Bs).
Qed.
End Move.
End QdlX.
Module QdlY.
Import lemmas.
Import asm.
Import HostMemory.
Import Qdl Qll QDe.
Import SiteTracker Qab QpG QpI Qdx Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ QzM QGJ QbZ QDl QfK QeA Qas QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QQ QbF Qba Qac Qai Qbr Qdf QdI QyB Qaf Qsi QJ QbR QEp QY QN Qau Qc5 QG Qaz Qbz QkF QiM Qat Qra QlS QiX QGm Qoj QFj Qf1 QAL QFk QhE QJu Qav QlM QgD Q76 QdlU QdlX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qav.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(YqG[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qav.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}{Seen:state 64 F->Prop}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiP en msg ->all_reads Seen prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(all_through Seen[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Y6f en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YcU cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya1 start ws ->Step en ->late_run lower prologue en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/YgS en bs tx anchor fence first sender) -> (Ycv bs recipient \/YgS en bs tx anchor fence first recipient) ->all_reads(placed_at ws bs)prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(all_through(placed_at ws block) [strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YN _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,Ycv block key \/YgS en block tx anchor fence first key ->Ycv block key \/YgS m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YmF en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:YcU cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YtI cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YpC j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(transfer_reads_placed input ctxt s0 k ws item inner m lower buf address(YpT tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End QdlY.
Module QdlZ.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QpI Qdx Qav QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QU QHw QC1 QHr QJj Qaa Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN Qc5 QG Qae Qbb Qoj QD3 QFj QJd QH8 Qag Qca QcK Qxd QbZ QCp Qaf Qhw QzN Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi Qar QiX QbF.
Import QuF QJC QJu Qf1 QhE QAM Qav QlM QgD Q76 Qsz QdlU QdlX QdlY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaD read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}{Seen:state 64 F->Prop}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->all_reads Seen b(set_locals ls(dec_clock x))) ->all_reads Seen root s.
Proof.
intros C O All e At.
destruct(Yh9 read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready {Seen:S->Prop}(entry:S):code entry=Yi -> (forall p,reached YfO entry prologue p ->Yj p=Yj entry ->all_reads Seen prologue p) ->all_reads Seen YfO entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]YfO entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qca.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready {Seen:S->Prop}(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached YeQ z prologue p ->open_facts z p m child ->all_reads Seen prologue p) ->all_reads Seen YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]YeQ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Y8 _ _ _ _ L)as Rx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YfO)by(rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yj p=Yj x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yj p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yl;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready {Seen:S->Prop}(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiP z m ->all_reads Seen YeQ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(Yg07 p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yl in*;rewrite Upper;[exact Flag|rewrite Yq by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeQ z ->late_run lower YeQ z ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yl z m 16=panSem.Word sender ->Yl z m 32=panSem.Word recipient ->Ycp bs tx msg fence first z sender ->Ycp bs tx msg fence first z recipient ->all_reads(placed_at ws bs)YeQ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbH _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycb z p bs tx msg fence first).
{ exact(Yfr z op p _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:YcU cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YGn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yq by lia;lia. }
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YBn _ _ _ _ _ _ _(YgB z p _ _ _ _ _ sender Pass Sender)) (YBn _ _ _ _ _ _ _(YgB z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End QdlZ.
Module Qdla.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx Qd0 QJ Qaf Qaq Qbo Qaj QN SiteTracker Qf0 QaV.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG Qaf QJ Qaq QY Qbf QN QT QaU Qbo QaV QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QbZ QdM Qmj Qap QbJ QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb Qgv.
Import QuQ QrQ.
Import QfL Qc5 QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU Qan QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 Qae Qan QfY Qa2 QoP QmB Qbp QaP Qjv QbR Qbd Qa6 QaW QgZ.
Import QT Qag Qca Qcu Qil QiK Qls QnN QmD Qn2 QaV QbF QaH Qac QmV QjF Qna Qaf QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG.
Import QkF Qat Qux QiM QaU QtI Qb2 Qc5 QyF QAO QxZ QPL QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QeA QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qey Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qbf QbYy QMm QEF QbcH QL7 QbYx Qfp Qbo QiD Qba.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb Qaz.
Import Qag QoQ QWb QSf Qa7 QfZ Qah QYI Qll QZX QZP QIF Qap Qaf QbR Q0B Q0A QkF QZO QO0 QbYw Q0V QbZ Qas Qb2 QT QdM Qan QaF Qcf QbJ QbD QaE QaV Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG Qae Qad QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD QYH QXF QSU Qdl QlS QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QFg QE4 Qh0 QDe QAC QCS QpI Qdx Qbo Qbf QBo QzM QGJ QfK QvZ Qcd Qba Qdf QdF Qsi QEp Qau Qbz QlS QAL QFk Qwz Qby QGk QGK QGl QHP QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QeA QHw QC1 QHr QJj QmG Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qcf QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qmj Qqv Qll QrK QrJ QrB QrO QvC Qgv QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Ql5 Qae QfY Qa2 QoP QmB Qbp QaP Qjv Qbd Qa6 QaW QgZ QT Qca Qil QiK Qls QnN QmD Qn2 QaV QaH QmV QjF Qna Qaf Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc QbZ Qas.
Import QdM FrameIterationWork QbJ QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn Qey QkF Qat Qux QiM QaU QtI Qcu Qkm QuX.
Import QAM QxZ QRW QlM QgD Quo QMw Qan QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qau QG Qad Qzp QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qag Qhe QbR Qcs5 QcD QEm Qdgv QdlU QdlV QdlT QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import QMm Qra Q18 Qcf QcWC QyE Qsv Qae Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QeA QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V QaV Qfp Qbo Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qan Qmj Qa3 Qap QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ QY Qgv Qi4 QT QaJ QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn Qey QN QG.
Import Qaf Qaq Qy3 QcOa Qzi Q0f Qaz SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 Qbf QtI QyF QLQ QAO QlM QgD Q76 Qsz Quo QKE QEm QdlW QdlX QdlU.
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
Import QBo QiD QzM Qzv QFg QE4 Qdl QbZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qsi QJ QbR Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz Qbz.
Import QCp Qab QAC QpG Qqv QCS QaU QpI Qdx QaV Qbo QdF Qaq Qbf QbF Qf1 QAL QgD.
Import SourceSemantics.
Import extra.
Import QFk QhE QpG.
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
Import QiD QcD QzM Qdl QI8 Qas Qb2 QdM Qmj QaF QbJ QbD Qgv Qpf Qac Qai QJ QbR QcVU QcVW Qll QcVd QDe Qey QN Qau Qc5 Qat QG Qae.
Import Qab QpG QCS QaU QpI Qdx QaV Qaq QbF SiteTracker QY QQ Qaf Qaw Qah QU QT QaE.
Import Qbf QAC QMm QbVI Qcu Qap Qcf Qbo Qzp Qbu QdF Qaj QcK Qqv Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qad QbZ Qzv Qsz QgD QKE QMw QdcJ QdcK QbYq Qca.
Import extra.
Import QdcL QdcJ QdlU QdlV QdlX QVT.
Local Opaque evaluate Yi guestAst.
  Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->P call ->P t.
Lemma lexical_done p s o t:Yfm phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ms.
refine(YEx p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaP _ _ _ _(Y8 _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yqu _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yqu _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia) (Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Y8 _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
  Theorem lexical_walk q u:Yfm phrase callee root=true ->P en ->lreach root en q u ->cut<=clock u -> (Yfm phrase callee q=true/\P u) \/exists a v,phrase a=true/\reached a v q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Step];intro Cut;[left;auto|].
pose proof(child_clock _ _ _ _(Ys6 _ _ _ _ Step))as Le.
destruct(IH ltac:(lia))as[(Ok&Ps)|(a&v&Hit&In)].
2:{ right;exists a,v;split;[exact Hit|exact(reached_child _ _ _ _ _ _ In(Ys6 _ _ _ _ Step))]. }
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ms;pose proof At as Lex.
destruct(phrase p)eqn:Hit.
{ right;exists p,s;split;[exact Hit|exact(reached_child _ _ _ _ _ _(reached_root _ _)(Ys6 _ _ _ _ Step))]. }
left.
pose proof Step as Step0;destruct Step;cbn[Yfm]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[Yfm];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(Ybz _ _ _ _ f args _ _ _(Y8 _ _ _ _ At)(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YI _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem placed_dispatch input ctxt s0 k(s u:S)p ws bs item kb pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm u ws bs ->slab_seen u.
Proof.
intros D start Site At Work Ts(Place&Pref)Place2.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof Ts as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem move_entry_placed input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya1 start ws ->YpC log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->all_reads(placed_at ws bs)move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_reads_placed input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YBn _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem destruct_move_placed input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya1 boot ws ->YpC log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->all_reads(placed_at ws bs)body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(move_entry_placed input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
Theorem destruct_slab_any input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yj h=Yj s ->sees_slab opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(YkiX input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YpC log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaK _ _ _ Nest))).
set(Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YDS HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@YTY HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YI8 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaX o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgQI h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,Yzv f=true ->lreach opcode h q u ->YJ q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold Yzv in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(YU0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YSx x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgQJ f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(QdlZ.ready_lexical YlJa opcode h(proj1 Mh)YlJb _).
intros f c x args b1 ls rt Nf Ac0 Here En.
pose proof(Y8 _ _ _ _ Ac0)as Ac.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(path_mapped _ _ _ _ Mh Ac)as Mx.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 Eq B)as Bh.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
unfold named,YlJa in Nf;cbn[existsb]in Nf;rewrite !orb_true_iff,!bool_decide_spec in Nf.
assert(Px:Step x).
{ destruct(lexical_walk opcode h Step lower YI8 Yzv Mh Same Atom Calls c x destruct_checked Ph Ac0 Lx)as[(_&Px)|(a&v&Leaf&In)];[exact Px|].
rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here). }
pose proof(fun p u At=>placed_dispatch input ctxt s0 k s u p ws bs item kb pl rows n bo arr tx log builder msg fence first D Site At Work Tables(proj2 Seed))as Seen.
assert(Sx:slab_seen x)by exact(Seen c x(reached_trans _ _ _ _ _ _ Hit Ac)(proj1(proj2 Px))).
pose proof(seen_frame x(set_locals ls(dec_clock x))Sx eq_refl)as Se.
destruct Nf as[->|[->|[->|Nf]]];[| | |discriminate Nf].
- intros t0 Rt.
refine(Seen _ t0(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _ Inside Rt))_).
exact(proj1((destruct_move_placed input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq Ac0 Here Px En(late_reached _ _ _ _ _ Late Inside))t0 Rt)).
- rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);exact(alive_seen(set_locals ls(dec_clock x)) (proj1 Mx)Se).
- rewrite(Qca.entry_body x _ _ _ _ _(proj1 Mx)En);exact(get_account_seen(set_locals ls(dec_clock x)) (proj1 Mx)Se).
Qed.
End Qdla.
Module Qdlb.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap Qac QiD QiZ Qar Qbj Qab.
Import extra.
Import Qfa Qak QbIM Qbo Qgu Qfx QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIM Qas QT QU Qap QQ Qhl Qbu Qab Qbj QN Qat QaT QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QYN QbIM Qs6 Qas Qgu QU Qee QbD Qbo QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar QVT QbWT QbWU.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QYN Qas QT QU Qap QbD QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU Qak QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIX QbTO Qas QT QU Qi9 Qee QbD QQ Qbu Qac Qai QJ Qab Qaj Qbj QY QN QG QdU Qak Qar QVT QbWT QbWU QbWj.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj Qbj QaT Q0Q QR6 QEF Qra QSr QL7 Qbo Qsv Qa7 QkF QiM Qat QHf QT QU QbD Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qar Qas QWb Qi9 Qap QQ Qaq QJ QyE QoQ QN QG Qak QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QbD QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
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
Import Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QbD QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlU QdlT QJe Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qbo Qfx QiD.
Import Qhl Qbj QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import Qi9 QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP QIF Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QT QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Quo QMw Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdlU QdlV QdlT QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qfx Qgu Qaq Qac Qfa Qbo.
Import RunInvCont Qi9.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qak Qaj QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qbo Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT Qbo QcK Qak.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qbo Qfx QiD.
Import Qhl Qbj QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import Qi9 QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP QIF Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QT QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Quo QMw Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdlU QdlV QdlT QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Q0m QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qbo Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qa3 Qap Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qaq Qy3 QcOa Qzi Q0f SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QtI QyF QLQ QAO QlM Q76 Qsz Quo QKE QEm QdlW QdlU.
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
Import QiD Qzv QE4 Qdl Qas QT QU QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qbo Qaq QbF QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import QiD Qdl Qas QbD Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qaq QbF SiteTracker QY QQ QU QT.
Import Qap Qbo Qbu Qaj QcK Qqv QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qzv Qsz QKE QMw QdcJ QdcK.
Import extra.
Import QdcL QdcJ QdlU QdlV QVT.
Import QbIR QbWU QbWT QKE QSk QdlV QdlW QFr Qdla.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Lemma dec_run {F} key sh f es q(s:state 64 F)b ls rt val z r t:QJ.entry_call s f es b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh ->shape_of val=rt ->evaluate(q,set_var key val(set_locals(locals s)z))=(r,t) ->exists t',evaluate(DecCall key sh f es q,s)=(r,t') /\Yj t'=Yj t.
Proof.
intros(vs&A&L&Ck)R Sh Rt Q.
rewrite evaluate_eqn;cbn[evaluate_body].
rewrite A,L.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,R.
rewrite(bool_decide_eq_true_2 _ Sh),(bool_decide_eq_true_2 _ Rt);cbn[andb].
rewrite Q;eexists;split;reflexivity.
Qed.
Lemma stop_run {F}(s:state 64 F):exists t,evaluate(stop,s)=(Some(panSem.Return(ValWord(n2w 0))),t) /\Yj t=Yj s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval].
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma var_run {F}(s:state 64 F)key val:FLOOKUP(locals s)key=Some val ->shape_of val=One ->exists t,evaluate(panLang.Return(panLang.Var Local key),s)=(Some(panSem.Return val),t) /\Yj t=Yj s.
Proof.
intros L O;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite L,O.
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma one_word(v:v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. destruct v as[[w]| |];cbn;intro E;[now exists w|discriminate E|discriminate E]. Qed.
Lemma bind_inv {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\shape_of val=rt/\ lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption|symmetry;eassumption]|split;[first[eassumption|reflexivity|symmetry;eassumption]|split;eassumption]]]].
Qed.
Section Walk.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Definition fine(s:S):Prop:=(exists a b,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s) /\ YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\Yad s ev.
Lemma fine_frame(s t:S):Yj t=Yj s ->fine s ->fine t.
Proof.
intros E((a&b&B) &C&Bf);split;[exists a,b;exact(Ygj h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E B)|].
split;[exact(YoN s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)|exact(Yem s t ev(f_equal(@Yx _)E)Bf)].
Qed.
Lemma fine_phrase stmt(s t:S)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->fine s ->fine t.
Proof.
intros Ck M E Lf((a&b&B) &C&Bf).
pose proof B as(N&_&LF&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
split;[exists a,b;exact(YOx h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r Ck M B E Lf)|].
split;[exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first stmt s t ev rec fuel r Ck M Fr(proj1 LF)E Lf C)|].
exact(proj2(Ytd stmt s t ev rec fuel r Ck M Fr(conj(proj1 LF)Bf)E Lf)).
Qed.
Context(body:prog 64)(Mh:mapped h).
Lemma lexical_mapped p(s:S):lreach body h p s ->mapped s.
Proof. intro L;exact(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L)). Qed.
Lemma walk_bind key sh f es q(s:S)c y g args:lreach body h(DecCall key sh f es q)s ->fine s ->lreach(DecCall key sh f es q)s c y ->YJ c g args ->Yeo(effect_function YcN 3)(DecCall key sh f es stop)=true ->bool_decide(g=f)=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in shape_of val=sh/\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ck Ne.
destruct(bind_inv body h key sh f es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta;split;[exact Sh|split;[|split;[exact L2|exact At2]]].
set(u:=set_var key val(set_locals(locals s)z))in*.
destruct(stop_run u)as(t1&R1&F1).
destruct(dec_run key sh f es stop s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
refine(fine_frame t u(eq_sym(eq_trans F2 F1))(fine_phrase _ s t 3 _ Ck(lexical_mapped _ _ L)R Logic.I Fi)).
Qed.
Lemma walk_mask key es q(s:S)c y g args:lreach body h(DecCall key One(strlit "to_address_masked")es q)s ->fine s ->lreach(DecCall key One(strlit "to_address_masked")es q)s c y ->YJ c g args ->bool_decide(g=strlit "to_address_masked")=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in fine u/\Ya u key(ev+n2w 240)%w/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ne.
destruct(bind_inv body h key One _ es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta.
set(u:=set_var key val(set_locals(locals s)z))in*.
assert(Lu:FLOOKUP(locals u)key=Some val)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key))as[_|Bad];[reflexivity|contradiction]).
pose proof(lexical_mapped _ _ L)as Ms.
destruct(var_run u key val Lu Sh)as(t1&R1&F1).
destruct(dec_run key One _ es _ s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
destruct Fi as((a&bb&B) &C&Bf).
destruct(YgL4 ws item kb bs pl rows n bo arr tx log builder msg fence first _ s s t h root stack ev rec tail l a bb key One es _ _ C Ms(reached_root _ s)B R Logic.I)as(v&last&_&_&Bv&Cv&_&Bfv&Av&_&Rv&Fv).
destruct(var_run v key(ValWord(ev+n2w 240)%w)Av eq_refl)as(t2&R2&F3).
rewrite R2 in Rv;injection Rv as Ev<-.
split;[|split;[unfold Ya;rewrite Lu;f_equal;exact(eq_sym Ev)|split;[exact L2|exact At2]]].
refine(fine_frame v u _ _);[exact(eq_trans(eq_sym(eq_trans F2 F1))(eq_trans Fv F3))|].
split;[exists a,bb;exact Bv|split;[exact Cv|exact(Bfv Bf)]].
Qed.
Lemma walk_phrase p q(s:S)c y g args:Yeo(effect_function YcN 3)p=true ->hasc g p=false ->lreach body h(Seq p q)s ->fine s ->lreach(Seq p q)s c y ->YJ c g args ->exists u,evaluate(p,s)=(None,u) /\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros Ck No L Fi At Here.
destruct(tseq body h p q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- exists u;split;[exact R|split;[exact(fine_phrase p s u 3 None Ck(lexical_mapped _ _ L)R Logic.I Fi)|split;[exact L2|exact At2]]].
Qed.
Lemma walk_warm ck w start lower q(s:S)c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->hasc g(Yyb ck)=false ->lreach body h(Seq(Yyb ck)q)s ->fine s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck w ->lreach(Seq(Yyb ck)q)s c y ->YJ c g args ->exists u,fine u/\YZ u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros M0 Bs U P Root Late No L Fi Ad Cw At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Site:reached body h(Yyb ck)s)by(eapply reached_child;[exact(Y8 _ _ _ _ L)|apply seq_left_run]).
pose proof(YIX start s lower ck M0 Bs U P(reached_trans _ _ _ _ _ _ Root Site)(Late _ _ Site))as Ar.
destruct Fi as((a&b&B) &C&Bf).
destruct(YK0 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck Ar Ms B Ad Cw R)as(Loc&Ar2&_&Keep&aa&ak&B2).
exists u;split;[split;[exists aa,ak;exact B2|split;[|exact(Keep Bf)]]|split;[exact Ar2|split;[exact Loc|split;[exact L2|exact At2]]]].
exact(YgL7 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck ws item kb Ms B C Ad Cw R).
Qed.
Lemma walk_extend start q(s:S)c y g args:panSem.code start=Yi ->reached QG.entry_call start body h ->hasc g YwY=false ->lreach body h(Seq YwY q)s ->fine s ->YZ s ->lreach(Seq YwY q)s c y ->YJ c g args ->exists u,fine u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros Cs Root No L((a&b&B) &C&Bf)Ar At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&E&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Hit:reached QG.entry_call start YwY s).
{ refine(reached_trans _ _ _ _ _ _ Root _);eapply reached_child;[exact(Y8 _ _ _ _ L)|apply seq_left_run]. }
destruct(Ydh s u None _ _ E)as(p&ls0&rt0&rv&z&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn0 L0)as ->.
pose proof(YgLR start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv ws item kb Cs Hit Ms B Bf Ar Ent Eval C)as Cz.
destruct(Y1m start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv Cs Hit Ms B Bf Ar Ent Eval)as(Bz&Bfz&_).
exists u;split;[|split;[exact Names|split;[exact L2|exact At2]]].
refine(fine_frame z u Frame _);split;[exists a,b;exact Bz|exact(conj Cz Bfz)].
Qed.
End Walk.
End Qdlb.
Module Qdlc.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap Qac QiD QiZ Qar Qbj Qab.
Import extra.
Import Qfa Qak QbIM Qbo Qgu Qfx QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIM Qas QT QU Qap QQ Qhl Qbu Qab Qbj QN Qat QaT QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QYN QbIM Qs6 Qas Qgu QU Qee QbD Qbo QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar QVT QbWT QbWU.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QYN Qas QT QU Qap QbD QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU Qak QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIX QbTO Qas QT QU Qi9 Qee QbD QQ Qbu Qac Qai QJ Qab Qaj Qbj QY QN QG QdU Qak Qar QVT QbWT QbWU QbWj.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj Qbj QaT Q0Q QR6 QEF Qra QSr QL7 Qbo Qsv Qa7 QkF QiM Qat QHf QT QU QbD Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qar Qas QWb Qi9 Qap QQ Qaq QJ QyE QoQ QN QG Qak QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QbD QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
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
Import Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork QbD QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qbo Qfx QiD.
Import Qhl Qbj QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import Qi9 QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP QIF Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QT QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Quo QMw Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qfx Qgu Qaq Qac Qfa Qbo.
Import RunInvCont Qi9.
Import SiteEm QiZ PlacedSites Qmp HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qak Qaj QvR QkO QpM Qa7 Qe0 QsI Qky QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qbo Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT Qbo QcK Qak.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO QvC Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qbo Qfx QiD.
Import Qhl Qbj QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import Qi9 QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP QIF Qap Q0B Q0A Qak QkF QZO QO0 QbYw Q0V Qas QT QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx Qbo QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj Qbj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QvC QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ QT Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qak Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI Qkm.
Import QAM QxZ QRW QlM Quo QMw Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Q0m QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qbo Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qa3 Qap Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qaq Qy3 QcOa Qzi Q0f SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QtI QyF QLQ QAO QlM Q76 Qsz Quo QKE QEm QdlJ QdlH.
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
Import QiD Qzv QE4 Qdl Qas QT QU QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qbo Qaq QbF QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import QiD Qdl Qas QbD Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qaq QbF SiteTracker QY QQ QU QT.
Import Qap Qbo Qbu Qaj QcK Qqv QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qzv Qsz QKE QMw QdcJ QdcK.
Import extra.
Import QdcL QdcJ QdlH QdlI QVT.
Import QbIR QbWU QbWT QKE QSk QdlI QdlJ QFr QdlN.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Lemma dec_run {F} key sh f es q(s:state 64 F)b ls rt val z r t:QJ.entry_call s f es b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh ->shape_of val=rt ->evaluate(q,set_var key val(set_locals(locals s)z))=(r,t) ->exists t',evaluate(DecCall key sh f es q,s)=(r,t') /\Yj t'=Yj t.
Proof.
intros(vs&A&L&Ck)R Sh Rt Q.
rewrite evaluate_eqn;cbn[evaluate_body].
rewrite A,L.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,R.
rewrite(bool_decide_eq_true_2 _ Sh),(bool_decide_eq_true_2 _ Rt);cbn[andb].
rewrite Q;eexists;split;reflexivity.
Qed.
Lemma stop_run {F}(s:state 64 F):exists t,evaluate(stop,s)=(Some(panSem.Return(ValWord(n2w 0))),t) /\Yj t=Yj s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval].
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma var_run {F}(s:state 64 F)key val:FLOOKUP(locals s)key=Some val ->shape_of val=One ->exists t,evaluate(panLang.Return(panLang.Var Local key),s)=(Some(panSem.Return val),t) /\Yj t=Yj s.
Proof.
intros L O;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite L,O.
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma one_word(v:v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. destruct v as[[w]| |];cbn;intro E;[now exists w|discriminate E|discriminate E]. Qed.
Lemma bind_inv {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\shape_of val=rt/\ lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption|symmetry;eassumption]|split;[first[eassumption|reflexivity|symmetry;eassumption]|split;eassumption]]]].
Qed.
Section Walk.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Definition fine(s:S):Prop:=(exists a b,Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s) /\ YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\Yad s ev.
Lemma fine_frame(s t:S):Yj t=Yj s ->fine s ->fine t.
Proof.
intros E((a&b&B) &C&Bf);split;[exists a,b;exact(Ygj h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E B)|].
split;[exact(YoN s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)|exact(Yem s t ev(f_equal(@Yx _)E)Bf)].
Qed.
Lemma fine_phrase stmt(s t:S)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->fine s ->fine t.
Proof.
intros Ck M E Lf((a&b&B) &C&Bf).
pose proof B as(N&_&LF&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
split;[exists a,b;exact(YOx h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r Ck M B E Lf)|].
split;[exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first stmt s t ev rec fuel r Ck M Fr(proj1 LF)E Lf C)|].
exact(proj2(Ytd stmt s t ev rec fuel r Ck M Fr(conj(proj1 LF)Bf)E Lf)).
Qed.
Context(body:prog 64)(Mh:mapped h).
Lemma lexical_mapped p(s:S):lreach body h p s ->mapped s.
Proof. intro L;exact(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L)). Qed.
Lemma walk_bind key sh f es q(s:S)c y g args:lreach body h(DecCall key sh f es q)s ->fine s ->lreach(DecCall key sh f es q)s c y ->YJ c g args ->Yeo(effect_function YcN 3)(DecCall key sh f es stop)=true ->bool_decide(g=f)=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in shape_of val=sh/\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ck Ne.
destruct(bind_inv body h key sh f es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta;split;[exact Sh|split;[|split;[exact L2|exact At2]]].
set(u:=set_var key val(set_locals(locals s)z))in*.
destruct(stop_run u)as(t1&R1&F1).
destruct(dec_run key sh f es stop s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
refine(fine_frame t u(eq_sym(eq_trans F2 F1))(fine_phrase _ s t 3 _ Ck(lexical_mapped _ _ L)R Logic.I Fi)).
Qed.
Lemma walk_mask key es q(s:S)c y g args:lreach body h(DecCall key One(strlit "to_address_masked")es q)s ->fine s ->lreach(DecCall key One(strlit "to_address_masked")es q)s c y ->YJ c g args ->bool_decide(g=strlit "to_address_masked")=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in fine u/\Ya u key(ev+n2w 240)%w/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ne.
destruct(bind_inv body h key One _ es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta.
set(u:=set_var key val(set_locals(locals s)z))in*.
assert(Lu:FLOOKUP(locals u)key=Some val)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key))as[_|Bad];[reflexivity|contradiction]).
pose proof(lexical_mapped _ _ L)as Ms.
destruct(var_run u key val Lu Sh)as(t1&R1&F1).
destruct(dec_run key One _ es _ s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
destruct Fi as((a&bb&B) &C&Bf).
destruct(YgL4 ws item kb bs pl rows n bo arr tx log builder msg fence first _ s s t h root stack ev rec tail l a bb key One es _ _ C Ms(reached_root _ s)B R Logic.I)as(v&last&_&_&Bv&Cv&_&Bfv&Av&_&Rv&Fv).
destruct(var_run v key(ValWord(ev+n2w 240)%w)Av eq_refl)as(t2&R2&F3).
rewrite R2 in Rv;injection Rv as Ev<-.
split;[|split;[unfold Ya;rewrite Lu;f_equal;exact(eq_sym Ev)|split;[exact L2|exact At2]]].
refine(fine_frame v u _ _);[exact(eq_trans(eq_sym(eq_trans F2 F1))(eq_trans Fv F3))|].
split;[exists a,bb;exact Bv|split;[exact Cv|exact(Bfv Bf)]].
Qed.
Lemma walk_phrase p q(s:S)c y g args:Yeo(effect_function YcN 3)p=true ->hasc g p=false ->lreach body h(Seq p q)s ->fine s ->lreach(Seq p q)s c y ->YJ c g args ->exists u,evaluate(p,s)=(None,u) /\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros Ck No L Fi At Here.
destruct(tseq body h p q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- exists u;split;[exact R|split;[exact(fine_phrase p s u 3 None Ck(lexical_mapped _ _ L)R Logic.I Fi)|split;[exact L2|exact At2]]].
Qed.
Lemma walk_warm ck w start lower q(s:S)c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->hasc g(Yyb ck)=false ->lreach body h(Seq(Yyb ck)q)s ->fine s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck w ->lreach(Seq(Yyb ck)q)s c y ->YJ c g args ->exists u,fine u/\YZ u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros M0 Bs U P Root Late No L Fi Ad Cw At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Site:reached body h(Yyb ck)s)by(eapply reached_child;[exact(Y8 _ _ _ _ L)|apply seq_left_run]).
pose proof(YIX start s lower ck M0 Bs U P(reached_trans _ _ _ _ _ _ Root Site)(Late _ _ Site))as Ar.
destruct Fi as((a&b&B) &C&Bf).
destruct(YK0 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck Ar Ms B Ad Cw R)as(Loc&Ar2&_&Keep&aa&ak&B2).
exists u;split;[split;[exists aa,ak;exact B2|split;[|exact(Keep Bf)]]|split;[exact Ar2|split;[exact Loc|split;[exact L2|exact At2]]]].
exact(YgL7 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck ws item kb Ms B C Ad Cw R).
Qed.
Lemma walk_extend start q(s:S)c y g args:panSem.code start=Yi ->reached QG.entry_call start body h ->hasc g YwY=false ->lreach body h(Seq YwY q)s ->fine s ->YZ s ->lreach(Seq YwY q)s c y ->YJ c g args ->exists u,fine u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros Cs Root No L((a&b&B) &C&Bf)Ar At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&E&L2&At2)]].
- contradiction Here.
- exfalso;exact(Yfj _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Hit:reached QG.entry_call start YwY s).
{ refine(reached_trans _ _ _ _ _ _ Root _);eapply reached_child;[exact(Y8 _ _ _ _ L)|apply seq_left_run]. }
destruct(Ydh s u None _ _ E)as(p&ls0&rt0&rv&z&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn0 L0)as ->.
pose proof(YgLR start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv ws item kb Cs Hit Ms B Bf Ar Ent Eval C)as Cz.
destruct(Y1m start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv Cs Hit Ms B Bf Ar Ent Eval)as(Bz&Bfz&_).
exists u;split;[|split;[exact Names|split;[exact L2|exact At2]]].
refine(fine_frame z u Frame _);split;[exists a,b;exact Bz|exact(conj Cz Bfz)].
Qed.
End Walk.
End Qdlc.
Module Qdld.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap QdE Qah Qac QaG QiD QiZ Qav Qab.
Import extra.
Import Qfa QbIM Qc0 Qgu Qfx Qaw QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbIM Qas QT QU Qaa Qap QQ Qhl Qbu Qab QN Qat QaT Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo QbIM Qas Qgu QU Qaw Qee Qc0 Qah QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj QY QN QG QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD Qas QT QU Qaa Qap QaG QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo QbTO Qas QT QU Qee Qaa Qah QQ Qbu Qac Qai QJ Qab Qaj QY QN QG QdU Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QU QdM QaF QbJ Qah Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Qsz Quo Qut Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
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
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Qsz Quo Qut Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qaa Qfx Qgu Qaq Qac Qfa QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3 Qc0 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QgD Qut QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn.
Import Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM QgD Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qut Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno QhH Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ Qk4 QY Qi4 QT QuQ QrQ QfL.
Import QdE Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU.
Import Qaq Qy3 QcOa Qzi Q0f SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QtI QyF QLQ QAO Qav QlM QgD Q76 Qsz Quo QKE QEm QdlJ QdlK QdlH.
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
Import QiD Qzv QE4 Qdl Qas QT QU Qaw QaF Qah QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL QgD.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import QiD Qdl Qas QdM QaF QbJ Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ Qaw Qah QU QT.
Import Qap Qbu Qaj QcK Qqv Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qaa Qad Qzv Qsz QgD Qut QKE QMw QdcJ QdcK Qca.
Import extra.
Import QdcL QdcJ QdlH QdlI QdlK QVT.
Import QKE QSk QdlI QdlJ QdlN QiD QV9 Qdlc.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma other_key {F}(s z:state 64 F)key val k w:key<>k ->Ya s k w ->Ya(set_var key val(set_locals(locals s)z))k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne E)|exact H]. Qed.
Local Abbreviation read_names:=[strlit "get_account";strlit "ext_code_of"].
Definition account_code(chg:prog 64)k sh f T:prog 64:=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall k sh f[panLang.Var Local(strlit "addr")]T))))).
Definition tail_ok(p:prog 64):bool:=forallb(fun g=>negb(hasc g p))read_names.
Definition reader_code(b:prog 64):Prop:= (exists chg k sh f T,b=account_code chg k sh f T/\Yeo(effect_function YcN 3)chg=true/\keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true/\ tail_ok chg=true/\tail_ok T=true) \/b=copy_prefix Ytf.
Lemma tail_free p g:tail_ok p=true ->List.In g read_names ->hasc g p=false.
Proof. intros T I;pose proof(proj1(List.forallb_forall _ _)T g I)as H;cbv beta in H;now apply Bool.negb_true_iff in H. Qed.
Section Reach.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Local Abbreviation good:=(fine h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb).
Theorem reader_site body start lower c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->reader_code body ->good h ->lreach body h c y ->YJ c g args ->List.In g read_names ->good y/\Ya y(strlit "addr")(ev+n2w 240)%w/\args=[panLang.Var Local(strlit "addr")].
Proof.
intros M0 Bs U P Root Late Code Fi At Here I.
pose proof(path_mapped _ _ _ _ M0 Root)as Mh.
assert(Df:forall f,forallb(fun g=>negb(bool_decide(g=f)))read_names=true ->bool_decide(g=f)=false).
{ intros f F;pose proof(proj1(List.forallb_forall _ _)F g I)as H;cbv beta in H;now apply Bool.negb_true_iff in H. }
Local Ltac other Df:=apply Df;vm_compute;reflexivity.
Local Ltac local_step H:=unfold Ya in*;cbn[set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;revert Bad;vm_compute;discriminate|exact H].
destruct Code as[(chg&k&sh&f&T& -> &Cc&Ka&Kc&Nc&Nt)| ->].
- pose proof(lr0(account_code chg k sh f T)h)as L0.
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ h c y g args L0 Fi At Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v1&z1&_&F1&L1&A1).
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y g args L1 F1 A1 Here ltac:(other Df))as(v2&z2&F2&W2&L2&A2).
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L2 F2 A2 Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v3&z3&Sh3&F3&L3&A3).
destruct(one_word v3 Sh3)as(w& ->).
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
assert(W3:Ya u3(strlit "addr")(ev+n2w 240)%w)by(unfold u3;local_step W2).
assert(C3:Ya u3(strlit "c")w)by(unfold u3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]).
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh chg _ u3 c y g args Cc(tail_free chg g Nc I)L3 F3 A3 Here)as(u4&E&F4&L4&A4).
assert(W4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact W3).
assert(C4:Ya u4(strlit "c")w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
assert(Nw:hasc g(Yyb(strlit "c"))=false)by(apply tail_free;[vm_compute;reflexivity|exact I]).
destruct(walk_warm h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh(strlit "c")w start lower _ u4 c y g args M0 Bs U P Root Late Nw L4 F4 W4 C4 A4 Here)as(u5&F5&_&Loc&L5&A5).
destruct(bind_inv _ h _ _ _ _ _ _ _ _ L5 A5)as[(-> & ->)|(bb&lsb&rtb&valb&zb&_&_&_&_&_&A6)]; [|exfalso;exact(Yfj _ _ _ _ _ _ A6 Here(tail_free T g Nt I))].
split;[exact F5|split;[unfold Ya in*;rewrite Loc;exact W4|destruct Here as[_ E2];first[exact E2|exact(eq_sym E2)]]].
- pose proof(lr0(copy_prefix Ytf)h)as L0.
Local Ltac bind Df L F A Here L' F' A' v Sh:=let z:=fresh "z" in lazymatch type of F with fine ?h ?root ?stack ?ev ?rec ?tail ?l ?bs ?pl ?rows ?n ?bo ?arr ?tx ?log ?builder ?msg ?fence ?first ?ws ?item ?kb _=>lazymatch type of A with lreach _ _ ?c ?y=>lazymatch goal with Mh:mapped h|-_=>lazymatch type of Here with YJ _ ?g ?args=>destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L F A Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v&z&Sh&F' &L' &A')end end end end.
bind Df L0 Fi At Here L1 F1 A1 v1 Sh1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y g args L1 F1 A1 Here ltac:(other Df))as(v2&z2&F2&W2&L2&A2).
bind Df L2 F2 A2 Here L3 F3 A3 v3 Sh3.
bind Df L3 F3 A3 Here L4 F4 A4 v4 Sh4.
bind Df L4 F4 A4 Here L5 F5 A5 v5 Sh5.
bind Df L5 F5 A5 Here L6 F6 A6 v6 Sh6.
bind Df L6 F6 A6 Here L7 F7 A7 v7 Sh7.
bind Df L7 F7 A7 Here L8 F8 A8 v8 Sh8.
bind Df L8 F8 A8 Here L9 F9 A9 v9 Sh9.
bind Df L9 F9 A9 Here La Fa Aa va Sha.
destruct(one_word v9 Sh9)as(w& ->).
lazymatch type of La with lreach _ _ _ ?u=>set(ua:=u)in*end.
assert(Wa:Ya ua(strlit "addr")(ev+n2w 240)%w).
{ unfold ua;repeat(apply other_key;[vm_compute;discriminate|]);exact W2. }
assert(Ca:Ya ua(strlit "acc")w).
{ unfold ua,Ya;cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;revert Bad;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]. }
assert(Ck:Yeo(effect_function YcN 3)Ye7=true/\keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
destruct Ck as(Cc&Ka&Kc).
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh Ye7 _ ua c y g args Cc(tail_free Ye7 g ltac:(vm_compute;reflexivity)I)La Fa Aa Here)as(u4&E&G4&M4&B4).
assert(W4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,ua)Ka None u4 E(or_introl eq_refl));exact Wa).
assert(C4:Ya u4(strlit "acc")w)by(unfold Ya in*;rewrite(YeO _(Ye7,ua)Kc None u4 E(or_introl eq_refl));exact Ca).
assert(Nw:hasc g(Yyb(strlit "acc"))=false)by(apply tail_free;[vm_compute;reflexivity|exact I]).
destruct(walk_warm h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh(strlit "acc")w start lower _ u4 c y g args M0 Bs U P Root Late Nw M4 G4 W4 C4 B4 Here)as(u5&G5&Ar5&Loc5&M5&B5).
destruct(walk_extend h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh start _ u5 c y g args(proj1 M0)Root(tail_free YwY g ltac:(vm_compute;reflexivity)I)M5 G5 Ar5 B5 Here)as(u6&G6&Loc6&M6&B6).
destruct(bind_inv _ h _ _ _ _ _ _ _ _ M6 B6)as[(-> & ->)|(bb&lsb&rtb&valb&zb&_&_&_&_&_&B7)]; [|exfalso;exact(Yfj _ _ _ _ _ _ B7 Here(tail_free YAi g ltac:(vm_compute;reflexivity)I))].
split;[exact G6|split;[unfold Ya in*;rewrite Loc6,Loc5;exact W4|destruct Here as[_ E2];first[exact E2|exact(eq_sym E2)]]].
Qed.
End Reach.
Section Heads.
Theorem reader_round body input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reader_code body ->excludes_site read_mark(fun f=>named read_names f||read_safe f)body=true ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s body h ->Yj h=Yj s ->Yod body h/\sees_slab body h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Code Ok Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yj h=Yj x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YjR h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Ygw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Ykf x h Eh Core0))as Handles.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(YgQ x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(YoN s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yem x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(All:forall f c y args b ls rt,named read_names f=true ->lreach body h c y ->YJ c f args ->QJ.entry_call y f args b ls rt ->Yod b(set_locals ls(dec_clock y)) /\sees_slab b(set_locals ls(dec_clock y))).
{ intros f c y args b ls rt N L Here En.
assert(I:List.In f read_names).
{ unfold named in N;apply List.existsb_exists in N as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g;exact Ig. }
destruct(reader_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body start lower c y f args M(Yaa _ _ _ D)U Prior Rh(fun p u At=>Late p u(reached_trans _ _ _ _ _ _ Rh At))Code Fi L Here I)as(Fy&Ay& ->).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
set(en:=set_locals ls(dec_clock y)).
assert(Fe:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb en)by exact(fine_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y en eq_refl Fy).
destruct Fe as((a&bb& (_&_& (_&RM&_) & ((_&_&Idx) &_))) & (PlaceE&_) &_).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof En as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Ay;rewrite Ay in Av;injection Av as<-.
assert(Bod:(b=Yh guestFn_get_account \/b=Yh guestFn_ext_code_of) /\Ya en(strlit "addr")(ev+n2w 240)%w).
{ rewrite(proj1 My)in Look;unfold lookup_code in Look.
assert(F1:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
destruct I as[<-|[<-|[]]];[rewrite F1 in Look|rewrite F2 in Look];(destruct(andb _ _)in Look;[|discriminate Look]);injection Look as<- <- _;(split;[auto|unfold Ya,en;cbn[set_locals locals];reflexivity]). }
destruct Bod as(Bod&Arg).
pose proof(YlIQ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM Idx(or_introl(or_intror Range))Arg)as Rd.
pose proof(placed_dispatch input ctxt s0 k s en b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))Here En)Work Runtime(conj Place Pref)PlaceE)as Se.
pose proof(proj1 My:code en=Yi)as Ce.
destruct Bod as[->| ->].
- split;[exact(YlIM en Ce Rd)|exact(get_account_seen en Ce Se)].
- split;[exact(code_ready en Ce Rd)|exact(QdlH.code_seen en Ce Se)]. }
split;[refine(Qsz.ready_lexical read_names body h(proj1 Mh)Ok _)|refine(seen_lexical read_names body h(proj1 Mh)Ok _)];intros f c y args b ls rt N L Here En;[exact(proj1(All f c y args b ls rt N L Here En))|exact(proj2(All f c y args b ls rt N L Here En))].
Qed.
End Heads.
Definition reader_codes:list(funname*N):=[(strlit "op_balance",49);(strlit "op_extcodesize",59);(strlit "op_extcodehash",63);(strlit "op_extcodecopy",60)].
Lemma reader_shapes c:List.In c reader_codes ->reader_code(bodyof(fst c)) /\excludes_site read_mark(fun f=>named read_names f||read_safe f)(bodyof(fst c))=true.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];(split;[|vm_compute;reflexivity]);cbn[fst].
- assert(B:bodyof(strlit "op_balance")=Yh guestFn_op_balance)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),YBD;split;[exact op_balance_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodesize")=Yh guestFn_op_extcodesize)by(vm_compute;reflexivity);rewrite B.
left;exists YAy,(strlit "code"),(Comb[One;One]),(strlit "ext_code_of"),size_tail;split;[exact op_extcodesize_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodehash")=Yh guestFn_op_extcodehash)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),hash_tail;split;[exact op_extcodehash_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodecopy")=Yh guestFn_op_extcodecopy)by(vm_compute;reflexivity);rewrite B.
right;exact Yffq.
Qed.
Theorem readers_covered c:List.In c reader_codes ->YlIU(fst c)(snd c) /\opcode_slab(fst c)(snd c).
Proof.
intro I;destruct(reader_shapes c I)as(Code&Ok).
assert(Both:covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->Yod(bodyof(fst c))h/\sees_slab(bodyof(fst c))h)).
{ unfold opcode_place;refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(reader_round _ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Code Ok Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia. }
split;refine(Ya8 _ _ _ Both);intros input ctxt s0 r H E head x s h Pl;[exact(proj1(H E head x s h Pl))|exact(proj2(H E head x s h Pl))].
Qed.
End Qdld.
Module Qdle.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 QdM Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL Qc5 QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qft Qb2 Qg7 QbQ Qc5 QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qnc Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Qlk Q0m Quw QkC QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ QhE QbQ QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QrH QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb Qaz.
Import QoQ QWb QSf Qa7 QfZ QaG Qah QYI Qll QZX Qnu QZP QIF Qb1 Qap QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qft QbD QaE Qpf Qql QQ QbF Qbu Qac QUq Qai QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QgD QYH QXF QSU Qdl QlS QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QbQ QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QfZ QD9 QDQ QkC Qbk Qft Qpf QFd QrH QyE QEI Qnc Qlk Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qil QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import QdM FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QuF Qkm QuX.
Import QAM QxZ QRW QlM QgD Quo Qav QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Qad Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QuF QtI QyF QLQ QAO Qav QlM QgD Q76 Qsz Quo QKE QEm QdlJ QdlK QdlH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:YfQ).
Theorem placed_seen input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->placed_at ws bs u ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(Place2&_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem paid_slab {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybn g) ->sees_slab(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlIS f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Yh9 read_mark(in_list YlIS)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ pose proof(small_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c caller f args D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena Lay Links W1 W2 Targ Lk Small L Here)as Lc.
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))as Rc.
exact(small_body f caller args b ls rt(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))Small(pinned_slab cacheTag input ctxt s0 k s caller _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Rc Work Seed Lc)Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(placed_seen input ctxt s0 k s t _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site(reached_trans _ _ _ _ _ _ Hit To)Work Seed _).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdle.
Module Qdlf.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC Qlk Qkm QjJ Quk QB7 QzN QIw Qq8 QAM.
Import Quk QB7 QzN QIw Qq8 QAM QS4 QxZ QlM Q76 Qsz Quo QdlH QdlK QdlL QdlM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Lemma read_start_one {Seen:S->Prop}(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->all_reads Seen YeQ(YhZ e)) ->all_reads Seen child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->all_reads Seen YeQ z) ->all_reads Seen Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->all_reads Seen Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Qdlf.
Module Qdlg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QN QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm QdlH QdlI Qdle.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem slab_paid_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->sees_slab(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_slab(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(Qdlf.generic_paid_ready(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma slab_paid_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_slab f k.
Proof.
intros Op B;unfold opcode_slab,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(slab_paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem slab_call_covered:opcode_slab(strlit "op_call")241.
Proof. apply(slab_paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem slab_callcode_covered:opcode_slab(strlit "op_callcode")242.
Proof. apply(slab_paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End Qdlg.
Module Qdlh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG QcP Qno Qdl QbZ Qb1 Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QaJ QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QZ QT Qil Qaa QiK QnN QmD Qn2 QaV QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc QcP.
Import Qdl QbZ Qas Qco QaF FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qb2 Qg7 QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx QBV Qfp Qbo QtB Qfx.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QCm QWb QSf Qco Qa7 QcP QfZ QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Qsl QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V QWM Qlu QbZ Qas Qb2 QZ QT QaF Qaa Qcf QzY QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QrM QSr QAO QKE QyF Qli QcA.
Import byte.
Import QE4 QDe QpI Qdx Qbo QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM Qbl Qcf QgI Qra QfZ QD9 QDQ Qbk Qpf QFd QyE QEI Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QZ QT Qil Qaa QiK QnN QmD Qn2 QaV QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc QcP QbZ Qas.
Import Qco FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QjM Qkm QuX.
Import QAM QxZ QRW QlM Quo QlI QAu QMw Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv QdlI QdlG QJe QrM QcA QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QCm QbYy QEF QbcH QL7 QbYx QBV QZ QT Qco Qaa Qap Qcf Qbl QbD Qfp Qbo QtB Qql QQ QjM Qfx Qac Qaq QJ Qaj QN Qar.
Import Parameters.
Import SourceSemantics.
Import extra.
Import SourceSemantics Parameters.
Import alignment.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import QL7.
Import Qra Q18 Qbk QcWC Qsv Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf QBV Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF Q8V Qfp Qbo Q91 QcRM QcW2 Q1j QcW5 Q4P QpG Qno Qa3 Qbp QaP QaH Qqv QrK QrJ QrB QrO QhK QgQ Qi4.
Import QuQ QrQ QfL.
Import Qv9 Qvc.
Import FrameIterationWork QhV Qvk Qru QfI Qpn QdU.
Import Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QCm QWb QSf Qco Qa7 QcP QfZ QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Qsl QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V QWM Qlu QbZ Qas Qb2 QZ QT QaF Qaa Qcf QzY QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QrM QSr QAO QKE QyF Qli QcA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QT Qqq Qli Q0n QIF Qb1 QaF Qap Qcf QzY QaV Qpf Qql Qsl QQ QbF QjM Qai Qaq QJ Qab Qaj QcRs QcRt QlI QY QaJ QN QG QAu QIk Qg7 Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdR QbdT QbZ QSf Qas QbSV Qb2 QZ QT Qqq QcM8 Q0n QIF Qb1 QaF Qaa Qap Qcf QzY QbD QaE QcMS QaV Qpf QKi Qql QQ QbF QjM Qbu QbSU Qac Qai Qaq QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QlI QY QaJ QN QG QCO QAu QIk Qg7 Qar QkF QiM Qat.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Qra QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qoa QCm QEF QL7 QZ QT Qb1 QaF Qaa Qap Qcf QbD QaE QaV Qfp Qbo Qql QQ QjM Qbu Qac Qai Qaq QJ Qab Qaj QlZ QcVx Qfb Qsv QlI QN QG QdU Qkh Qar Qa7 QkF QiM Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QzY QQ Qaq QJ QN QbdT Qac QY QjM Qab Qaj QcLW Qqq QCO QbdS Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi Qaa QcLZ QAu QlI QbSV QzY Qli QcLa Qql QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Qsl Q0B Q0A QZO.
Import QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qco Qhl Qaj QaT Q0Q QR6 QEF Qra Qoa QCm QL7 Qb1 Qcf Qbo Qsv Qa7 QkF QiM Qat QHf QbZ Qb2 QT QaF QbD Qpf Qql QbF Qbu Qac Qai QbR Qab QlZ Q09 Qfb QY QaJ Qaz Qg7 Qar Qas QcP Qlu QWb QZ Qaa Qap QaE QaV QQ Qaq QJ QoQ QN QG QC0 QQ0 Q1i QTK QPE Q1o Q1n Q1m QyF.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Q0n QcMS QlI QAu QjM QKE QcRu QX7 QXf QyE QMw QdMw QdNM QWM QSr Qli QdlJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma early_record_writer_cut {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(Ydu(Yh f0))e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi7C a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(YkkT input ctxt s0 k lower a u e x0 ev rec YgI _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YiLk _ e x0 ev rec site args M Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor&Order&Ix&Handles).
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(Ykl3 input ctxt s0 k lower a u e x0 ev rec YgI _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi79 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
  Lemma quiet_writer {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Ygd op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder RM Lay Links W1 W2 site f args Name Here x p ls rt rv z At Ix Enter Eval Good.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Ygd op=f0)by reflexivity.
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YC4 s u h x z YgI _ site _ args p ls rt rv lower Hit Body Low At Here Enter Eval)as(Lz&Reach).
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiVp cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Ty:f=strlit "warm_address" \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")).
{ destruct(classic(f=strlit "warm_address"))as[->|Nw];[now left|right;exact(YJb f Name Ne Nw)]. }
destruct Ty as[->|Ty].
- destruct(YiVs s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiVn cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydz Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(early_record_writer_cut input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(YiVv cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydu(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
  Theorem quiet_cut_layout(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)op stmt pre r:let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Yjk Yns(effect_function YsO 5)stmt=true ->(exists mark,stmt=before_mark mark(Ydu(Yh(Ygd op)))) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh(Ygd op)))site f args) ->evaluate(stmt,h)=(r,pre) ->YaX r ->Layout pre.
Proof.
intros Layout Check Cut M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Layout x/\Yp3 h x ev).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) (L&High);split.
- exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L).
- intros q B;exact(eq_trans(Above q B)(High q B)). }
refine((fun Inv=>proj1(proj2(proj1(proj1 Inv)))) (YgYN h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre stmt YsO(fun _=>false)Yns r Check _ M _ _ _ Run Flow)).
- intros f B;now left.
- intros site f args[Name|Bad]Here x p ls rt rv z Visit0 Q Enter Body Good;[|discriminate Bad].
destruct Cut as(mark& ->).
destruct(Yg4 mark _ _ _ _ _ _ _ _(reached_root(Ydu(Yh(Ygd op)))h)Visit0 Here)as(site0&Visit&Here0).
exact(proj1(Wr site0 f args Name Here0 x p ls rt rv z Visit Q Enter Body Good)).
- intros q Sp No;rewrite Sp in No;discriminate No.
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[exact Seed|intros q B;reflexivity].
Qed.
Definition light_good op f:bool:=match first_mark_before_call(site_mark f)f(Yh(Ygd op))with|Some q=>cut_head f q&&Yjk Yns(effect_function YsO 5)(before_mark(site_mark f)(Ydu(Yh(Ygd op)))) |None=>false end.
Lemma lights_good:forallb(fun op=>forallb(light_good op)YFb)[244;250]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma lights_same:forall op,op=244 \/op=250 ->forall f,List.In f YFb ->before_mark(site_mark f)(Yh(Ygd op))=before_mark(site_mark f)(Ydu(Yh(Ygd op))).
Proof. intros op Op f I;destruct Op as[->| ->];destruct I as[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Theorem light_layout {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c x f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Ygd op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->List.In f YFb ->lreach(Yh(Ygd op))h c x ->YJ c f args ->Layout x.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder RM Lay Links W1 W2 If L Here.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Good:light_good op f=true).
{ pose proof(proj1(forallb_forall _ _)lights_good op ltac:(destruct Op as[->| ->];cbn;auto))as Q;exact(proj1(forallb_forall _ _)Q f If). }
unfold light_good in Good.
destruct(first_mark_before_call(site_mark f)f(Yh(Ygd op)))as[q|]eqn:Fm;[|discriminate Good].
apply andb_true_iff in Good as[Hd Check].
destruct(YsW(site_mark f)f _ q h x c args Fm L Here)as(mid&Path&Rest).
pose proof(head_state f q mid c x args Hd Rest Here)as ->.
destruct(YfS _ _ _ _ _ Path)as(pre&Run&Data).
rewrite(lights_same op Op f If)in Run.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
pose proof(quiet_writer input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2)as Wr.
pose proof(quiet_cut_layout h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X op _ pre None Check(ex_intro _ _ eq_refl)Mh Fr Gap(YeG s h ev rec MG Ex)Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr Run Logic.I)as Q.
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B&_).
pose proof(Y8 _ _ _ _ L)as Rc.
refine(YtI cacheTag pre mid bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd(eq_sym Data))(conj _(conj _ _))).
- rewrite D0;exact(YbH _ _ _ _ Rc).
- rewrite B;exact(reached_byte_order _ _ _ _ Rc).
- intros;now rewrite(f_equal fst(eq_sym Data):memory mid=memory pre).
Qed.
End TrackCache.
End Qdlh.
Module Qdli.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkc Qb1 Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu QMw QCC.
Import Parameters SourceSemantics.
Import Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qkc QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qag Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Qlk Q0m QEt Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx Qkc.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 Qqi QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf Qec QX7 QlZ Q09 Qfb.
Import Qag QoQ QWb QSf Qco Qa7 QfZ QaG Qah QYI Qll QZX QZP QIF Qb1 Qap Q0B Q0A QkF QZO QO0 QbYw Q0V QbZ Qas QT QdM QaF QbJ Qft QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbP QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 QbZ Qas.
Import QdM Qco FrameIterationWork QbJ QbD Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn Qtw QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qkc QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qag Qd3 Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkc Qb1 Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu QMw QCC QQv QKE QdlH QdlI QdlJ Qdlh.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Theorem slab_light_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=244 \/op=250) ->reached Yz s(Yh(Ygd op))h ->Yj h=Yj s ->forall f c y args b ls rt,List.In f YFb ->lreach(Yh(Ygd op))h c y ->YJ c f args ->QJ.entry_call y f args b ls rt ->sees_slab b(set_locals ls(dec_clock y)).
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late Op Hit Eq f c y args bb ls rt In L Here En.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
set(cacheTag:=(item,(0,address)):YfQ).
set(Xs:=YnF s((ev,rec)::tail)).
assert(Seed:YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb Xs).
{ split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows. }
pose proof(light_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb Xs c y f args D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Seed Buf Arena Runtime Layout Wl W1 W2 In L Here)as Ly.
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))as Ry.
refine(small_body f y args bb ls rt(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Ry))_(pinned_slab cacheTag input ctxt s0 k s y _ bs pl rows n bo arr tx log buf msg fence first ws kb Xs D Site Ry Work Seed Ly)En).
destruct In as[<-|[<-|[]]];cbn;auto.
Qed.
Theorem slab_quiet_round b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s ->sees_slab(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(QdlM.ready_lexical(strlit "generic_call"::YFb)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yh(Ygd(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(slab_light_round(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlId b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(Qdlf.generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma slab_quiet_covered b f k:bodyof f=quiet_body b ->opcode_slab f k.
Proof.
intros B;unfold opcode_slab,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(slab_quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem slab_delegatecall_covered:opcode_slab(strlit "op_delegatecall")244.
Proof. apply(slab_quiet_covered true);vm_compute;reflexivity. Qed.
Theorem slab_staticcall_covered:opcode_slab(strlit "op_staticcall")250.
Proof. apply(slab_quiet_covered false);vm_compute;reflexivity. Qed.
End Qdli.
Module Qdlj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qp2 Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK Qm4 Qgv QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qp2 Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qm4 Qgv QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl QbZ Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qai QJ Qaj QQz QN QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qd3 Qcs5 QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qp2 Qdl QbZ Qas QhH QdM Qmj QaF Qa3 Qap QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qhb QhV Qai QoY QJ Qab Qaj Qd3 Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QfI QfJ Qfb QaR QN QG QkK Qm4 Qgv Qi4 QjV QT QaJ QuQ QrQ Qcp QfL Qec Qc5 QdE QhE QkQ Qv9.
Open Scope N_scope.
Import Qca QtY QdcL QCC Qu0 QuX QuO.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Import QdlH QdlI QdlN.
Theorem slab_destruct_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yj h=Yj s ->sees_slab opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yta x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:Yu7 s).
{ exact(YEJ x s Begin Order). }
assert(Fields:Yt9 s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi27 s ev rec tail l Os Ca X)))))). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(destruct_slab_any input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
Import Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Open Scope N_scope.
Import Qca QCC.
Local Opaque evaluate Yi guestAst evaluate_decls.
Theorem slab_selfdestruct_covered:opcode_slab(strlit "op_selfdestruct")255.
Proof.
unfold opcode_slab,opcode_place.
assert(B:bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(slab_destruct_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
End Qdlj.
Module Qdlk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qcl Qcn QgJ Qnn Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QkF Qat QtY QtI QyF QAO QxZ QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import Qnn Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qkm QtY.
Import QAM QxZ QlM Qsz Quo.
Import Parameters SourceSemantics.
Import Qap Qfp QbF QJ QN QG Qdl Qsz.
Import SiteTracker.
Import QdlH QdlG QJe.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QAM Qsz QXN QdlH QdlI Qdlg Qdli Qdlj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Lemma call_slab:List.Forall(fun c=>opcode_slab(fst c)(snd c))YFw.
Proof. repeat constructor;[exact slab_call_covered|exact slab_callcode_covered|exact slab_delegatecall_covered|exact slab_staticcall_covered|exact slab_selfbalance_covered|exact slab_selfdestruct_covered]. Qed.
Theorem rounds_slab_seen:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->sees_slab(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->sees_slab(bodyof(fst c))h)_ call_slab)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Theorem rounds_slab:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->slab_reads(bodyof(fst c))z).
Proof.
refine(Ya8 _ _ _(Yab _ _ YlJi rounds_slab_seen)).
intros input ctxt s0 k(A&B)E h At c I z Rz;exact(both_reads _ z(A E h At c I z Rz)(B E h At c I z Rz)).
Qed.
End Qdlk.
Module Qdll.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qcl Qcn QgJ Qnn Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QkF Qat QtY QtI QyF QAO QxZ Qav QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import Qnn Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qkm QtY.
Import QAM QxZ QlM Qsz Quo Qav.
Import Parameters SourceSemantics.
Import Qap Qfp QbF QJ QN QG Qdl Qsz.
Import SiteTracker.
Import QdlH QdlG QJe.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz QdlH QdlI QXN Qdld.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Definition read_family:=Eval vm_compute in List.map(fun c:funname*N=>(fst c,YjQ(bodyof(fst c))))reader_codes.
Example read_checks:List.forallb(fun c=>let f:=fst c in round_check f(snd c) &&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(pick read_family f)))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(pick read_family f)))(YBP(bodyof f)) &&forallb(in_list(pick read_family f))(ep_callees(bodyof f)) &&YlQ f(bodyof f))reader_codes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reader_slab:List.Forall(fun c=>covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->slab_reads(bodyof(fst c))h))reader_codes.
Proof.
apply List.Forall_forall;intros c I;destruct(readers_covered c I)as(A&B).
refine(Ya8 _ _ _(Yab _ _ A B)).
intros input ctxt s0 r(X&Y)E head x s h Pl;exact(both_reads _ h(X E head x s h Pl)(Y E head x s h Pl)).
Qed.
Theorem rounds_read:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c reader_codes ->forall z,reached YR h(bodyof(fst c))z ->slab_reads(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->slab_reads(bodyof(fst c))h)_ reader_slab)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)read_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qdll.
Module Qdlm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Qav Qap QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qad Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi Qaa QcLZ QbSV QcLa QaF Qb2 QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Qav Q0n QcMS QKE.
Open Scope N_scope.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Import QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qad Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 QmW Qkh QaF QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY QdU Qng Qaw Qah Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn Qah QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QCC QQv QSk.
Open Scope N_scope.
Import QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN QTD.
Open Scope N_scope.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap QdE Qah Qac QaG QiD QiZ Qav Qab.
Import extra.
Import Qfa Qgu Qfx Qaw QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QT QU Qaa Qap QQ Qhl Qbu Qab QN Qat QaT Q3n Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Qas Qgu QU Qaw Qee Qah QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj QY QN QG QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD Qas QT QU Qaa Qap QaG QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo Qas QT QU Qee Qaa Qah QQ Qbu Qac Qai QJ Qab Qaj QY QN QG QdU Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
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
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import QCk Qhl QaT Q0Q QR6 QwK QHf QU QQX QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qaa Qfx Qgu Qaq Qac Qfa QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import QCk Qhl QaT Q0Q QR6 QwK QHf QU QQX QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno QhH Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ Qk4 QY Qi4 QT QaJ QuQ QrQ QfL.
Import QdE Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import Qaq Qy3 QcOa Qzi Q0f Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QuF QtI QyF QLQ QAO Qav QlM Q76 Qsz Quo QKE QEm QdlJ QdlH.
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
Import QiD Qzv QE4 Qdl Qas QT QU Qaw QaF Qah QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import QiD Qdl Qas Qb2 QdM QaF QbJ Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ Qaw Qah QU QT.
Import Qap Qbu Qaj QcK Qqv Qoj Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qaa Qad Qzv Qsz QKE QMw QdcJ QdcK Qca.
Import extra.
Import QdcL QdcJ QdlH QdlI QVT.
Import QKE QSk QdlI QdlJ QFr QdlN QiD QV9 Qdlc.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QCC QdcO QdcN QTD Qdld Qdll Q7c Qu0 Quv QtY Qf1 Qoj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation wacb:=(Yh guestFn_warm_after_charge).
Local Abbreviation wac:=(strlit "warm_after_charge").
Local Abbreviation read_names:=[strlit "get_account";strlit "ext_code_of"].
Lemma entry_tables {F}(y:state 64 F)ls bs pl rows n bo arr tx log builder msg fence first:Yak y bs pl rows n bo arr tx log builder msg fence first ->Yak(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YxO y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl). Qed.
  Lemma warm_link_sets {F}(e u:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:mapped e ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ybi e ev msg ->Yak e bs pl rows n bo arr tx log builder msg fence first ->reached warmb e setb u ->set_ok u.
Proof.
intros M Ex Links Rm At.
destruct(YlJp warmb e u(proj1 M)(proj2 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
cbn[Yh guestFn_warm_address body]in L.
destruct(FirstDirectRows.YeWE _ e x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&Ea).
rewrite<-Ea in En.
exact(YlJl e 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first M Rm Ex Links(or_introl eq_refl)En).
Qed.
Lemma charge_warms {F}(e x:state 64 F)c args:lreach wacb e c x ->YJ c(strlit "warm_address")args ->x=e.
Proof.
intros L Here;cbn[Yh guestFn_warm_after_charge body]in L.
destruct(tseq _ e _ _ e c x(lr0 _ _)L)as[(-> & ->)|[In|(u&_&_&At)]].
- contradiction Here.
- destruct(tif _ e _ _ _ e c x(lr0 _ _)In)as[(-> & ->)|(w&_&_&At)];[contradiction Here|].
destruct(negb _);[exact(proj2(QCJ.call_leaf _ _ _ _ _ At))|exfalso;exact(Yfj _ _ _ _ _ _ At Here eq_refl)].
- exfalso;exact(Yfj _ _ _ _ _ _ At Here eq_refl).
Qed.
Example charge_scope:excludes_site warm_mark(fun f=>YlJw f||warm_safe f)wacb=true.
Proof. vm_compute;reflexivity. Qed.
Theorem charged_warm_sets {F}(e v u:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:mapped e ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ybi e ev msg ->Yak e bs pl rows n bo arr tx log builder msg fence first ->reached wacb e warmb v ->reached warmb v setb u ->set_ok u.
Proof.
intros M Ex Links Rm At Su.
destruct(Yh9 warm_mark YlJw warm_safe warm_closed_all wacb e _ v(proj1 M)charge_scope At(proj1 warm_self))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(charge_warms e x c args L Here)as ->.
pose proof(Qca.entry_body e _ _ _ _ _(proj1 M:code e=Yi)En)as Eb;change(bodyof(strlit "warm_address"))with warmb in Eb;subst b.
assert(v=set_locals ls(dec_clock e))as ->by exact(Yor warmb _ v(proj2 warm_self)(proj1 warm_self)(proj1 M:code(set_locals ls(dec_clock e))=Yi)In).
exact(warm_link_sets(set_locals ls(dec_clock e))u ev bs pl rows n bo arr tx log builder msg fence first M Ex Links(entry_tables e ls _ _ _ _ _ _ _ _ _ _ _ _ Rm)Su).
Qed.
  Definition warm_code(b:prog 64):Prop:= (exists chg k sh f T,b=account_code chg k sh f T/\Yeo(effect_function YcN 3)chg=true/\hasc wac chg=false/\ hasc wac(panLang.DecCall k sh f[panLang.Var Local(strlit "addr")]T)=false) \/b=copy_prefix Ytf.
Section Reach.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Local Abbreviation good:=(fine h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb).
Theorem warm_site body c y args:mapped h ->warm_code body ->good h ->lreach body h c y ->YJ c wac args ->good y.
Proof.
intros Mh Code Fi At Here.
Local Ltac away:=vm_compute;reflexivity.
Local Ltac step L F A Here L' F' A':=let z:=fresh "z" in let v:=fresh "v" in let Sh:=fresh "Sh" in lazymatch type of F with fine ?h ?root ?stack ?ev ?rec ?tail ?l ?bs ?pl ?rows ?n ?bo ?arr ?tx ?log ?builder ?msg ?fence ?first ?ws ?item ?kb _=>lazymatch type of A with lreach _ _ ?c ?y=>lazymatch goal with Mh:mapped h|-_=>lazymatch type of Here with YJ _ ?g ?args=>destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L F A Here ltac:(away)ltac:(away))as(v&z&Sh&F' &L' &A')end end end end.
destruct Code as[(chg&k&sh&f&T& -> &Cc&Nc&Nt)| ->].
- pose proof(lr0(account_code chg k sh f T)h)as L0.
step L0 Fi At Here L1 F1 A1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y wac args L1 F1 A1 Here ltac:(away))as(v2&z2&F2&_&L2&A2).
step L2 F2 A2 Here L3 F3 A3.
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh chg _ u3 c y wac args Cc Nc L3 F3 A3 Here)as(u4&E&F4&L4&A4).
destruct(tseq _ h _ _ u4 c y L4 A4)as[(-> & ->)|[In|(u&_&_&A5)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ A5 Here Nt)].
destruct(QCJ.call_leaf _ _ _ _ _ In)as(_& ->);exact F4.
- pose proof(lr0(copy_prefix Ytf)h)as L0.
step L0 Fi At Here L1 F1 A1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y wac args L1 F1 A1 Here ltac:(away))as(v2&z2&F2&_&L2&A2).
step L2 F2 A2 Here L3 F3 A3.
step L3 F3 A3 Here L4 F4 A4.
step L4 F4 A4 Here L5 F5 A5.
step L5 F5 A5 Here L6 F6 A6.
step L6 F6 A6 Here L7 F7 A7.
step L7 F7 A7 Here L8 F8 A8.
step L8 F8 A8 Here L9 F9 A9.
step L9 F9 A9 Here La Fa Aa.
lazymatch type of La with lreach _ _ _ ?u=>set(ua:=u)in*end.
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh Ye7 _ ua c y wac args ltac:(away)ltac:(away)La Fa Aa Here)as(u4&E&G4&M4&B4).
destruct(tseq _ h _ _ u4 c y M4 B4)as[(-> & ->)|[In|(u&_&_&Az)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ Az Here ltac:(away))].
destruct(QCJ.call_leaf _ _ _ _ _ In)as(_& ->);exact G4.
Qed.
End Reach.
  Definition charge_only(f:funname):bool:=bool_decide(f=wac).
Definition ext_only(f:funname):bool:=bool_decide(f=strlit "ext_code_of").
Definition sets_scope(p:prog 64):bool:=excludes_site warm_mark(fun f=>charge_only f||warm_safe f)p&&excludes_site get_mark(fun f=>ext_only f||YBL f)p.
Theorem reader_sets body input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reader_code body ->warm_code body ->sets_scope body=true ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s body h ->Yj h=Yj s ->YkI body h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Code Warm Ok Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yj h=Yj x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YjR h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Ygw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Ykf x h Eh Core0))as Handles.
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime(Ykf x s Begin Core0)))as(Floor&KeyOrder&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(YgQ x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(YoN s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yem x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
apply andb_true_iff in Ok as(OkW&OkG).
intros d v u[->| ->]Rd Ru.
- destruct(Yh9 get_mark ext_only YBL get_closed body h _ v(proj1 Mh)OkG Rd get_self)as(f&c&y&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
destruct(reader_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body start lower c y(strlit "ext_code_of")args M(Yaa _ _ _ D)U Prior Rh(fun p w At=>Late p w(reached_trans _ _ _ _ _ _ Rh At))Code Fi L Here ltac:(cbn;auto))as(Fy&Ay& ->).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
set(en:=set_locals ls(dec_clock y))in*.
assert(Fe:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb en)by exact(fine_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y en eq_refl Fy).
destruct Fe as((a&bb& (_&_&_& (Idx&_))) &_).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Qca.entry_body y _ _ _ _ _(proj1 My:code y=Yi)En)as Eb;change(bodyof(strlit "ext_code_of"))with extb in Eb;subst b.
assert(Arg:Ya en(strlit "addr")(ev+n2w 240)%w).
{ pose proof En as(vs&Av&Look&_);cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Ay;rewrite Ay in Av;injection Av as<-.
rewrite(proj1 My)in Look;unfold lookup_code in Look.
assert(F2:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite F2 in Look;(destruct(andb _ _)in Look;[|discriminate Look]);injection Look as<- _;unfold Ya,en;cbn[set_locals locals];reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ Rh(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En))as Ab.
refine(YlJs input ctxt s0 k en v u lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Ab U Prior _ In _ Ru).
+exists(ev+n2w 240)%w;exact(conj Floor(conj KeyOrder(conj Idx(conj Arg(or_introl Range))))).
+exact(Late _ _(reached_trans _ _ _ _ _ _ Ab In)).
- destruct(Yh9 warm_mark charge_only warm_safe warm_closed_all body h _ v(proj1 Mh)OkW Rd(proj1 warm_self))as(f&c&y&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(warm_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body c y args Mh Warm Fi L Here)as Fy.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
pose proof(Qca.entry_body y _ _ _ _ _(proj1 My:code y=Yi)En)as Eb;change(bodyof wac)with wacb in Eb;subst b.
destruct Fy as((a&bb& (_&_& (St&RM&_&Child) &_)) &_).
exact(charged_warm_sets(set_locals ls(dec_clock y))v u ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first My(proj1 St)Child(entry_tables y ls _ _ _ _ _ _ _ _ _ _ _ _ RM)In Ru).
Qed.
Lemma warm_shapes c:List.In c reader_codes ->warm_code(bodyof(fst c)) /\sets_scope(bodyof(fst c))=true.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];(split;[|vm_compute;reflexivity]);cbn[fst].
- assert(B:bodyof(strlit "op_balance")=Yh guestFn_op_balance)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),YBD;split;[exact op_balance_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodesize")=Yh guestFn_op_extcodesize)by(vm_compute;reflexivity);rewrite B.
left;exists YAy,(strlit "code"),(Comb[One;One]),(strlit "ext_code_of"),size_tail;split;[exact op_extcodesize_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodehash")=Yh guestFn_op_extcodehash)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),hash_tail;split;[exact op_extcodehash_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodecopy")=Yh guestFn_op_extcodecopy)by(vm_compute;reflexivity);rewrite B.
right;exact Yffq.
Qed.
Lemma reader_sets_covered:List.Forall(fun c=>YlK3(fst c)(snd c))reader_codes.
Proof.
apply List.Forall_forall;intros c I;destruct(reader_shapes c I)as(Code&_);destruct(warm_shapes c I)as(Warm&Ok).
unfold YlK3,opcode_place;refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(reader_sets _ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Code Warm Ok Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia.
Qed.
  Theorem rounds_read_sets:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c reader_codes ->forall z,reached YR h(bodyof(fst c))z ->YkI(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->YkI(bodyof(fst c))h)_ reader_sets_covered)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)read_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold Qf1.named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qdlm.
Module Qdln.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdkK QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdkK.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdkX.
Import QdkY.
Import QdkX QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdkK Qdkd Qdke QdlD QM3 QlM Qca.
Import QdlE.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM QdlF QJe.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdkK QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdkK.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdkX.
Import QdkY.
Import QdkX QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdkK Qdkd Qdke QdlD QM3 QlM Qca.
Import QdlE QdlF QdlG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition slab_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],slab_account_fee))::read_rows T X P).
Definition slab_set_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition slab_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(Ydc f)set_ops then Q else R)f)))op_names).
Print slab_rows.
Lemma slab_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(Ydc(fst a))set_ops then Q else R) (fst a) (snd(snd a))))slab_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM witness_rate root start(Qff.Ybh hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma slab_table_hold:slab_reads root start ->List.Forall(Ybs lean_rate root start) (slab_table T op_loops P).
Proof.
intro Rd;unfold slab_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
Lemma slab_set_table_hold:slab_reads root start ->Q7c.YkI root start ->List.Forall(Ybs lean_rate root start) (slab_set_table T op_loops P).
Proof.
intros Rd St;unfold slab_set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem slab_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) -> (forall f,List.In f op_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) -> (forall f,List.In f set_ops ->forall z,reached root start(bodyof f)z ->Q7c.YkI(bodyof f)z) ->List.Forall(Ybs lean_rate root start)slab_rows.
Proof.
intros Given Pre Hot Rd St;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)slab_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(Yc8 f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(YaW body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate body s(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM witness_rate body s(Qff.Ybh hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
destruct(List.existsb(Ydc f)set_ops)eqn:K.
- assert(Ss:Q7c.YkI body s).
{ apply List.existsb_exists in K as(g&Ik&Ek);destruct(Yc8 f g)as[<-|];[|discriminate Ek].
rewrite Eb in At|- *;exact(St f Ik s At). }
exact(proj1(List.Forall_forall _ _)(slab_set_table_hold body s G2 P2 H2 Rs Ss)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- exact(proj1(List.Forall_forall _ _)(slab_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
End Qdln.
Module Qdlo.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdkK QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdkK.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdkX.
Import QdkY.
Import QdkX QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdkK Qdkd Qdke QdlD QM3 QlM.
Import QdlE.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QU QQ QJ Qab Qnu QN QaT QaJ Qat QiA QlQ QZ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QaD Qau QlM QdlF QJe.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdkK QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdkK.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ QdkX.
Import QdkY.
Import QdkX QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdkK Qdkd Qdke QdlD QM3 QlM.
Import QdlE QdlF QdlG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdln Qdld QiA QlQ QyD QJ QeC Qfo.
Import QaJ QaD Qhl QTD QnC.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition part_walk p:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in lwalk lean_rate T X P(set_only_row::low_high T X P)200[]p.
Definition eq_walk:option N:=option_map fst(op_rows more_extras(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Print part_fees.
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YA getc+(eq_fee+((1+(if1_fee+ (YA(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUs.get_60+ (1+(if2_fee+(1+((YA block_get+(QdUs.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbJ:=(strlit "get_code",([top;top],code_fee)).
Print code_fee.
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yak e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.YgW s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(QgJ.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QC5.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->Ycl lean_rate(set_locals ls(dec_clock u))b QdUs.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.YgW u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,Qb3.Yai;right;split;reflexivity).
assert(In0:YD fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qaz5.YeVW en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUs.YP1 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Theorem code_row_alive {F}(root:prog 64)(start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM witness_rate root start(Qff.Ybh hot_layers) -> (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybs lean_rate root start code_row.
Proof.
intros Given Pre Hot Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start more_extras Given)as Ts.
assert(Rs:List.Forall(Ybs lean_rate root start)(set_only_row::low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)))by(constructor;[exact(set_row_holds root start Sets)|exact(low_high_hold root start Given Pre Hot)]).
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->Ycl lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(few_paid_hold root start Given Pre Hot)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YiT _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-Ycl _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Ydc _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(Yzn lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows more_extras(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows more_extras(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YEH root start(op_rows more_extras)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YiA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YuU;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YiA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YiA.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YiA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
End Qdlo.
Module Qdlp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QzY QQ QJ QN.
Open Scope N_scope.
Import ListNotations.
Import QbdT QY QjM Qab QcLW Qqq QCO QbG1 QbdS QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QAu QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QcM9 QbSU QbST ReachKey Q1c.
Import QuM Qft QcMT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QzY QQ QJ QN.
Open Scope N_scope.
Import ListNotations.
Import QbdT QY QjM Qab QcLW Qqq QCO QbG1 QbdS QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi QcLZ QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QcM9 QbSU QbST ReachKey Q1c.
Import Q0n QcMU QAu.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Import QdUr QiA Qcg QY.
  Definition YlUf(k:mlstring):bool:=bool_decide(k=strlit "to") ||bool_decide(k=strlit "code_address0").
Definition hcall(q:panLang.prog 64):bool:=match q with|panLang.DecCall _ _ f[panLang.Var Local k]_=>bool_decide(f=strlit "is_warm_address") &&YlUf k|_=>false end.
Definition YlUg:=Eval vm_compute in grow_bad hcall[]20.
Definition hcx f:=negb(Ydz YlUg f).
Example hcall_closed:forallb(YaD hcall hcx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example early_test_only op:(op=244 \/op=250) ->donly hcall hcx 7(Ydu(Yh(Ygd op)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example early_test_check op:(op=244 \/op=250) ->rrk_check hcall hcx(wlf op)Yi5m(YhS op)(Yo5 op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example paid_test_only op:(op=241 \/op=242) ->donly hcall hcx 8(YeM op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example paid_test_check op:(op=241 \/op=242) ->rrk_check hcall hcx(Yfa6 op)Yi5m(YhS op)(YNS op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;reflexivity. Qed.
Theorem YlUh(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->forall site x ls,reached(Ydu(Yh f0))e site x ->hcall site=true ->P(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x ls At Here.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgAP hcall hcx(YhS op)hcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(early_test_only op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Here)as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5p op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz hcall hcx hcall_closed(early_test_check op Op)site x Rs Here)as(Px&Kx).
exact(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px).
Qed.
Theorem YlUi(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YsM(YeM op)e P ->forall site x ls,reached(YeM op)e site x ->hcall site=true ->P(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x ls At Here.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgS9 op Op)as(Cut&Only&Scan&_).
destruct(YgAP hcall hcx(YhS op)hcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut(paid_test_only op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Here)as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YsM(YNS op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi7O op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi7Q op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz hcall hcx hcall_closed(paid_test_check op Op)site x Rs Here)as(Px&Kx).
exact(Ype x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px).
Qed.
End Qdlp.
Module Qdlq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QzY QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW Qqq QCO QbdS Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY QKi QcLZ QAu QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Q0B Q0A QZO QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QaF Qft Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qg7 Qar Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import Qav Q0n QcMS QlI QAu QKE.
Open Scope N_scope.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Q0B Q0A QZO Qav QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QaF Qft Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qg7 Qar Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QaF FrameIterationWork QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar QkF Qat Qux QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Import QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qar QmW Qkh QaF QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY Qng Qb1 Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QCC QQv QSk.
Open Scope N_scope.
Import QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN.
Open Scope N_scope.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap Qac QiZ Qav Qar Qqq Qab.
Import extra.
Import QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT Qap QQ Qhl Qbu Qab QN Qat QaT QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYN Qas Qee QQ QbF Qbu Qac Qai QJ Qab Qaj QY QN QG Qar QVT QbWT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYN Qas QT Qap QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT Qee QQ Qbu Qac Qai QJ Qab Qaj QY QN QG Qar QVT QbWT QbWj.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Q0B Q0A QZO Qav QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QaF Qft Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qg7 Qar Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QaF FrameIterationWork QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar QkF Qat Qux QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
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
Import Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QaF FrameIterationWork QQ Qbu QhV Qai.
Import QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar QkF Qat Qux QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Import Parameters SourceSemantics.
Import Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QdlH QdlG QJe Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QaF QzY Qft Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import FrameIterationWork Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn Qar QkF Qat Qux QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu Qav QMw Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qaq Qac QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qar SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QzE QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 Qap Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE Qf1 QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import QkF Qat Qux QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QaF QzY Qft Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import FrameIterationWork Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn Qar QkF Qat Qux QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu Qav QMw Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qcs5 QEm Qdgv QdlH QdlI QdlG QJe QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qft QcWC QyE Qsv Q0m QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QaF FrameIterationWork QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG Qar.
Import Qaq Qy3 QcOa Qzi Q0f Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QuF QtI QyF QLQ QAO Qav QlM Q76 Qsz Quo QKE QEm QdlJ QdlH.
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
Import Qzv QE4 Qdl Qas QT QaF QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import Qdl Qas Qb2 QaF Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ QT.
Import Qap Qbu Qaj QcK Qqv Qoj Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qzv Qsz QKE QMw QdcJ QdcK Qca.
Import extra.
Import QdcL QdcJ QdlH QdlI QVT.
Import QbWT QKE QSk QdlI QdlJ QdlN Qdlb.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QCC QdcN Qdld Q7c Qu0 Quv QtY Qf1 Qoj.
Open Scope N_scope.
Open Scope hol_string_scope.
Import Qdlm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
Import Qdlp.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YlUj {F}(e:state 64 F):Prop:=exists ev rec root bs pl rows n bo arr tx log builder msg fence first,Ygs e ev rec root bs pl rows n bo arr tx log builder msg fence first.
Definition YlUk {F} root(s:state 64 F):Prop:=forall c y ls,hcall c=true ->lreach root s c y ->YlUj(set_locals ls(dec_clock y)).
Example test_targets: (exists t,prefix_target YgI[](Yh(Ygd 244))=Some t/\excludes_site hcall(fun _=>true)t=true) /\ (exists t,prefix_target YgI[](Yh(Ygd 250))=Some t/\excludes_site hcall(fun _=>true)t=true) /\ (exists t,prefix_target Yb8[](Yh(Yax 241))=Some t/\excludes_site hcall(fun _=>true)t=true) /\ (exists t,prefix_target Yb8[](Yh(Yax 242))=Some t/\excludes_site hcall(fun _=>true)t=true).
Proof. repeat split;eexists;(split;[vm_compute;reflexivity|vm_compute;reflexivity]). Qed.
Lemma YlUl mark(root target:prog 64)(h:S):prefix_target mark[]root=Some target ->excludes_site hcall(fun _=>true)target=true -> (forall c x ls,reached(before_mark mark root)h c x ->hcall c=true ->YlUj(set_locals ls(dec_clock x))) ->YlUk root h.
Proof.
intros T X All c x ls Mk L.
assert(Here:exists f args,YJ c f args)by(destruct c;try discriminate Mk;do 2 eexists;split;reflexivity).
destruct Here as(f&args&Here).
destruct(YlIP _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&A3)|(v&Lv)].
- refine(All c' x ls A1 _).
destruct A3 as[->|(k&sh&q& -> & ->)];exact Mk.
- exfalso;pose proof(YUb hcall hcall _(YUc hcall hcall _ _ _ _ X Lv))as No;rewrite Mk in No;discriminate No.
Qed.
Theorem YlUm {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Ygd op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YlUk(Yh(Ygd op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Ygd op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct test_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target YgI[](Yh(Ygd op))=Some t/\excludes_site hcall(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(YlUl YgI _ t h T X _).
intros c x ls At Here;exists ev,rec,ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
exact(YlUh s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 Cbk c x ls At Here).
Qed.
Theorem YlUn {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YlUk(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Yax op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(Ykkp input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct test_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target Yb8[](Yh(Yax op))=Some t/\excludes_site hcall(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(YlUl Yb8 _ t h T X _).
intros c x ls At Here;exists ev,rec,ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first.
exact(YlUi s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk c x ls At Here).
Qed.
Definition YlUo(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->YlUk(bodyof f)h).
Lemma YlUp op f k:(op=244 \/op=250) ->bodyof f=Yh(Ygd op) ->YlUo f k.
Proof.
intros Op B;unfold YlUo,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlK0 input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(YlUm input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Lemma YlUq op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->YlUo f k.
Proof.
intros Op B;unfold YlUo,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlK0 input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(YlUn input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Lemma YlUr:List.Forall(fun c=>YlUo(fst c)(snd c))YMA.
Proof.
repeat constructor;cbn[fst snd].
- apply(YlUq 241);[now left|vm_compute;reflexivity].
- apply(YlUq 242);[now right|vm_compute;reflexivity].
- apply(YlUp 244);[now left|vm_compute;reflexivity].
- apply(YlUp 250);[now right|vm_compute;reflexivity].
Qed.
Theorem YlUs:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YMA ->forall z,reached YR h(bodyof(fst c))z ->YlUk(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->YlUk(bodyof(fst c))h)_ YlUr)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)(YlK6 _ I))as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qdlq.
Module Qdlr.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import Qds Qfo Qcg QF2 Qcl Qcn.
Import QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 Qdx Qcg.
Import QGP QeW QKA.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qcl Qcn Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QyD QlQ QXN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
  Import QdU8 QdU9 QdUA.
Import IRBackCapBuilderShift.
Import QdUB.
Import string.
Import mlstring.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition ds_row:Qhf.YbJ:=(strlit "destroy_storage",([(0,18446744073709551615)],QdTw.quick_fee)).
Lemma ds_row_alive C root(start:state 64 HostMemory):12<=C ->QdU1.cheap_destroys root start ->QlQ.Ybs C root start ds_row.
Proof.
intros Rate Ch ps body sh D s vs At M H _ _ _;cbn[fst snd ds_row]in*.
assert(Ds:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",panLang.One)],(QRM.YEn,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
intros r t k E Nt W A;exact(proj2(Ch s At)r t k E Nt W H A C Rate).
Qed.
Theorem destroy_in_rounds C:12<=C ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(QlQ.Ybs C YR s)[ds_row]).
Proof.
intro Rate;apply(QXN.YTs 3).
refine(Ya8 _ _ _ rounds_quick).
intros input ctxt s0 k Ch Late s t At _;constructor;[|constructor].
exact(ds_row_alive C YR s Rate(Ch Late s At)).
Qed.
End Qdlr.
Module Qdls.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QQ QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QN QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp QdOt QdOu QJ Qao Qay Qcz Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qao QQ Qcz Qcg QAf QdW1.
Import QdkF QiA Qhf QeC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition ask_fee:N:=Eval vm_compute in opt_fee+100.
Section Get.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Lemma YlUt s z v:mapped s ->has_heap s ->evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z) ->room z+56<=room s.
Proof.
intros M H E.
assert(Shape:exists x a1 q,Yh guestFn_acct_empty=DecCall x One(strlit "acct_new")a1 q/\floor_ok q=true)by(eexists _,_,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(k0&a1&q&Shape&Fq);rewrite Shape in E.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_).
pose proof(body_is s _ _ body ls rt(Yh guestFn_acct_new)M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Shape2:exists x2 q2,Yh guestFn_acct_new=DecCall x2 One(strlit "alloc") [panLang.Const(n2w 56)]q2/\floor_ok q2=true)by(eexists _,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape2 as(k2&q2&Shape2&Fq2);pose proof B as B0;rewrite Shape2 in B.
destruct(bind_inv _ _ _ _ _ _ _ _ B Logic.I)as(b2&l2&r2&w2&x2&y2&En2&B2&Q2&T2&_).
destruct(alloc_arg _ b2 l2 r2 Me En2)as(-> &Arg).
assert(M2:mapped(set_locals l2(dec_clock(set_locals ls(dec_clock s)))))by exact M.
destruct(alloc_room _ _ _ M2 H Arg B2)as(Up&Hx2);change(room(set_locals l2(dec_clock(set_locals ls(dec_clock s)))))with(room s)in Up.
pose proof(YI _ _ _ _ B2 M2)as Mx2.
pose proof(proj1(YdS q2(set_var k2 w2(set_locals(locals(set_locals ls(dec_clock s)))x2))y2 _ Fq2 Mx2 Hx2 Q2 eq_refl))as Down.
change(room(set_var k2 w2(set_locals(locals(set_locals ls(dec_clock s)))x2)))with(room x2)in Down.
pose proof(YdS(Yh guestFn_acct_new)_ x _ ltac:(vm_compute;reflexivity)Me H B0 eq_refl)as(_&Hx).
pose proof(YI _ _ _ _ B0 Me)as Mx.
pose proof(proj1(YdS q(set_var k0 w(set_locals(locals s)x))y _ Fq Mx Hx R eq_refl))as Down2.
change(room(set_var k0 w(set_locals(locals s)x)))with(room x)in Down2.
rewrite(YWm y z T);rewrite(YWm y2 x T2)in Down2;lia.
Qed.
Definition YlUu:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_empty") [].
Definition YlUv:prog 64:=If(Cmp asm.Equal(Var Local(strlit "a")) (panLang.Const(n2w 1)))YlUu panLang.Skip.
Definition YlUw:prog 64:=Seq YlUv(panLang.Return(Var Local(strlit "a"))).
Lemma YlUx s v:FLOOKUP(locals s)(strlit "a")=Some(ValWord v) ->eval s(Cmp asm.Equal(Var Local(strlit "a")) (panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(v=n2w 1)then n2w 1 else n2w 0)).
Proof. intro L;cbn[eval];rewrite L;reflexivity. Qed.
Lemma YlUy s:(forall v,FLOOKUP(locals s)(strlit "a")<>Some(ValWord v)) ->fst(evaluate(YlUv,s))=Some panSem.Error.
Proof.
intro N;rewrite evaluate_eqn;cbn[evaluate_body YlUv eval].
destruct(FLOOKUP(locals s)(strlit "a"))as[[[v]| |]|]eqn:L;try reflexivity;contradiction(N v eq_refl).
Qed.
Lemma YlUz s v:FLOOKUP(locals s)(strlit "a")=Some(ValWord v) ->v<>n2w 1 ->evaluate(YlUv,s)=(None,s) /\QbT.Ybq s YlUv 20.
Proof.
intros L N;pose proof(YlUx s v L)as G;destruct(bool_decide(v=n2w 1))eqn:Z in G;[apply bool_decide_spec in Z;contradiction|].
split.
- unfold YlUv;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;unfold ValWord;cbn beta iota.
rewrite(proj2(bool_decide_spec(n2w 0=(n2w 0:word 64)))eq_refl);cbn[negb];rewrite evaluate_eqn;reflexivity.
- intros r t k E Nt W;unfold YlUv in W;rewrite YaO in W;cbn[work_layer]in W;rewrite G in W;unfold ValWord in W;cbn beta iota in W.
rewrite(proj2(bool_decide_spec(n2w 0=(n2w 0:word 64)))eq_refl)in W;cbn[negb]in W.
rewrite ?YaO in W;cbn in W;injection W as<-;vm_compute;discriminate.
Qed.
Lemma YlV0 s u:mapped s ->has_heap s ->FLOOKUP(locals s)(strlit "a")=Some(ValWord(n2w 1)) ->evaluate(YlUv,s)=(None,u) ->room u+56<=room s.
Proof.
intros M H L E;pose proof(YlUx s _ L)as G;rewrite(proj2(bool_decide_spec(n2w 1=(n2w 1:word 64)))eq_refl)in G.
unfold YlUv in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;unfold ValWord in E;cbn beta iota in E.
assert(Z:bool_decide(n2w 1=(n2w 0:word 64))=false)by(vm_compute;reflexivity);rewrite Z in E;cbn[negb]in E.
destruct(Yl7t _ _ _ _ _ E)as(b&l&rt&v&z&En&B&T).
pose proof(body_is s _ _ b l rt(Yh guestFn_acct_empty)M En ltac:(vm_compute;reflexivity))as ->.
pose proof(YlUt(set_locals l(dec_clock s))z v M H B)as X;change(room(set_locals l(dec_clock s)))with(room s)in X.
rewrite(YWm z u T);exact X.
Qed.
  Theorem get_split s z v k:mapped s ->has_heap s ->evaluate(YRE,s)=(Some(panSem.Return v),z) ->source_work YA YRE s=Some k ->k<=ask_fee \/room z+56<=room s.
Proof.
intros M H E W.
assert(Shape:exists a1,YRE=DecCall(strlit "a")One(strlit "get_account_optional")a1 YlUw/\ (forall q,YA(DecCall(strlit "a")One(strlit "get_account_optional")a1 q:prog 64)<=20))by(eexists;split;[vm_compute;reflexivity|intro q;vm_compute;discriminate]).
destruct Shape as(a1&Shape&Sa);rewrite Shape in E,W.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&R&T&_&Work).
destruct(Work k W)as(j&h&J&Hw& ->).
pose proof(body_is s _ _ body ls rt YlUL M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YdS YlUL _ x _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R1&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mx.
pose proof(opt_split _ Me H w x j B J)as Sp;change(room(set_locals ls(dec_clock s)))with(room s)in Sp.
set(en:=set_var(strlit "a")w(set_locals(locals s)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R1,Sp.
assert(La:FLOOKUP(locals en)(strlit "a")=Some w)by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
assert(Down:room y<=room en)by exact(proj1(YdS YlUw en y _ ltac:(vm_compute;reflexivity)Mx Hx R eq_refl)).
rewrite(YWm y z T).
destruct w as[[w]|f|n f];try(exfalso;unfold YlUw in R;destruct(Yl7u _ _ _ _ _ R)as[(u&E1&_)|(E1&_)];(refine((fun G:fst(evaluate(YlUv,en))=Some panSem.Error=>_)(YlUy en _));[rewrite E1 in G;discriminate G|intros v0 Bad;rewrite La in Bad;discriminate Bad])).
destruct(classical_dec(w=n2w 1))as[->|N].
- right;unfold YlUw in R;destruct(Yl7u _ _ _ _ _ R)as[(u&E1&E2)|(E1&Ne)].
+pose proof(YlV0 en u Mx Hx La E1)as X;pose proof(YI _ _ _ _ E1 Mx)as Mu.
destruct(YdS YlUv en u _ ltac:(vm_compute;reflexivity)Mx Hx E1 eq_refl)as(_&Hu).
pose proof(proj1(YdS(panLang.Return(Var Local(strlit "a")))u y _ ltac:(vm_compute;reflexivity)Mu Hu E2 eq_refl));lia.
+exfalso;unfold YlUv in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;rewrite(YlUx en _ La),(proj2(bool_decide_spec(n2w 1=(n2w 1:word 64)))eq_refl)in E1;unfold ValWord in E1;cbn beta iota in E1.
assert(Z:bool_decide(n2w 1=(n2w 0:word 64))=false)by(vm_compute;reflexivity);rewrite Z in E1;cbn[negb]in E1.
unfold YlUu in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
repeat match type of E1 with context[match ?b with _=>_ end]=>destruct b end;discriminate E1.
- destruct(YlUz en w La N)as(Eg&Wg).
destruct Sp as[Sp|[Sp|Sp]];[left|right;lia|exfalso;injection Sp as ->;exact(N eq_refl)].
assert(Exact:QbT.Ybq en YlUw 41).
{ refine(Qn0.Yr1 en YlUv _ 20 20 Wg _);intros u _ r0 t0 k0 _ _ H0.
rewrite YaO in H0;cbn[work_layer]in H0;injection H0 as<-;vm_compute;discriminate. }
pose proof(Exact _ _ _ R ltac:(discriminate)Hw)as X;pose proof(Sa YlUw);unfold ask_fee;unfold opt_fee in Sp;lia.
Qed.
End Get.
End Qdls.
Module Qdlt.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import Qsj QlT Qyj QFF QSB QvG.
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
Import QN QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QN QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J QdOt QdOu QJ Qay Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qcg QAf QdW1.
Import QdkF QiA Qhf QlQ QeC.
Import Qdls.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition top_word:rng:=(0,18446744073709551615).
Definition set_row:mlstring*N:=(strlit "htab_set",QdVR.YJ9).
Definition erase_given:=[set_row].
Definition erase_table:=QdcA.op_rows erase_given.
Definition erase_loops:=QdcA.op_loops.
Definition erase_rows:=Eval vm_compute in YfW 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdlr.ds_row].
Print erase_rows.
Definition YlV1:prog 64:=match Yl7w with Seq a _=>a|_=>panLang.Skip end.
Definition Y29:prog 64:=match Yl7w with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition walk_fee p:N:=match awalk 12 erase_table erase_loops[]erase_rows 200[]p with Some n=>n|None=>0 end.
Definition call_fee:N:=Eval vm_compute in walk_fee YlV1.
Definition rest_fee:N:=Eval vm_compute in walk_fee Y29.
Print call_fee.
Print rest_fee.
Definition miss_rows:=(strlit "decode_account_from_leaf",QdhW.leaf_cost)::(strlit "htab_set",QdVR.YJ9)::Qdke.decoder_rows.
Definition miss_fee:N:=Eval vm_compute in match Qdkm.wd_cost miss_rows YRE with Some n=>n|None=>0 end.
Print miss_fee.
Definition YlV2:N:=Eval vm_compute in call_fee+ask_fee+rest_fee+1000.
Definition YlV3:N:=Eval vm_compute in call_fee+miss_fee+rest_fee+1000.
Print YlV2.
Print YlV3.
Lemma call_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]YlV1=Some call_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Y29=Some rest_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_checked:YfW 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdlr.ds_row]=erase_rows.
Proof. vm_compute;reflexivity. Qed.
Lemma miss_checked:Qdkm.wd_cost miss_rows YRE=Some miss_fee.
Proof. vm_compute;reflexivity. Qed.
End Qdlt.
Module Qdlu.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QQ QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QN QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp QdOt QdOu QJ Qao Qay Qcz Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qao QQ Qcz Qcg QAf QdW1.
Import QdkF QiA Qhf QlQ QeC Qjq.
Import Qdls Qdlt QjS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation Erase:=Yl7w.
Section Swept.
Context(s:state 64 HostMemory.HostMemory).
Hypothesis M:mapped s.
Hypothesis H:has_heap s.
Hypothesis Quick:QdU1.cheap_destroys Erase s.
Lemma given_rows:List.Forall(YaW Erase s)erase_given.
Proof.
constructor;[|constructor].
refine(YdK Erase s "htab_set" _ _ _(Ydr _ _ _ _(QdVR.YWs _)));vm_compute;reflexivity.
Qed.
Lemma rows_alive:List.Forall(Ybs 12 Erase s)erase_rows.
Proof.
rewrite<-rows_checked;apply YG9;[exact(QdcA.op_rows_hold Erase s erase_given given_rows)|exact(QdcA.op_loops_hold Erase s)|constructor|].
constructor;[|constructor];exact(Qdlr.ds_row_alive 12 Erase s ltac:(discriminate)Quick).
Qed.
Lemma walked p n(u:state 64 HostMemory.HostMemory):awalk 12 erase_table erase_loops[]erase_rows 200[]p=Some n ->reached Erase s p u ->mapped u ->has_heap u ->Ycl 12 u p n.
Proof.
intros Q R Mu Hu.
exact(YkZe 12 erase_table erase_loops[]erase_rows Erase s(QdcA.op_rows_hold Erase s erase_given given_rows) (QdcA.op_loops_hold Erase s) (List.Forall_nil _)rows_alive 200 p[]n u Q R Mu Hu(knows_none _ u)).
Qed.
Lemma miss_reached:YbZ Erase s YRE miss_fee.
Proof.
refine(Qdkm.wd_cost_sound Erase s miss_rows YRE miss_fee _ miss_checked).
constructor;[|constructor;[|apply Qdke.decoder_given]].
- refine(YdK Erase s "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(@QdhW.account_price _)));vm_compute;reflexivity.
- refine(YdK Erase s "htab_set" _ _ _(Ydr _ _ _ _(QdVR.YWs _)));vm_compute;reflexivity.
Qed.
End Swept.
Lemma YlV4 {F} (en y:state 64 F)v:mapped en ->has_heap en ->evaluate(Y29,en)=(Some(panSem.Return v),y) ->room y+56<=room en.
Proof.
intros Mx Hx Q.
assert(Shape:exists a3 q,Y29=Seq(panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")a3)q/\floor_ok q=true)by(eexists _,_;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(a3&q&Shape&F2);rewrite Shape in Q.
destruct(Yl7u _ _ _ _ _ Q)as[(c&C1&C2)|(C1&_)].
2:{ exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with context[match ?b with _=>_ end]=>destruct b end;discriminate C1. }
destruct(Yl7t _ _ _ _ _ C1)as(cb&cl&cr&cv&cz&Cn&Cb&Ct).
pose proof(body_is en _ _ cb cl cr Yl7x Mx Cn ltac:(vm_compute;reflexivity))as ->.
pose proof(Yl7y(set_locals cl(dec_clock en))cz cv Mx Hx Cb)as Take;change(room(set_locals cl(dec_clock en)))with(room en)in Take.
pose proof(YI _ _ _ _ C1 Mx)as Mc.
pose proof(YdS Yl7x _ cz _ ltac:(vm_compute;reflexivity) (Mx:mapped(set_locals cl(dec_clock en)))Hx Cb eq_refl)as(_&Hz).
pose proof(Yl7v cz c Ct Hz)as Hc.
destruct(YdS q c y _ F2 Mc Hc C2 eq_refl)as(R3&_).
rewrite(YWm cz c Ct)in R3;lia.
Qed.
Lemma seq_split {F} a b(s t:state 64 F)r k:evaluate(Seq a b,s)=(r,t) ->source_work YA(Seq a b)s=Some k -> (exists u j1 j2,evaluate(a,s)=(None,u) /\source_work YA a s=Some j1/\evaluate(b,u)=(r,t) /\source_work YA b u=Some j2/\k=1+(j1+j2)) \/(evaluate(a,s)=(r,t) /\r<>None).
Proof.
intros E W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[o|]u]eqn:E1;rewrite<-?YaO in W.
- right;injection E as<- <-;split;[reflexivity|discriminate].
- left;destruct(Yaz YA a s)as[j1 J1];rewrite J1 in W.
destruct(Yaz YA b u)as[j2 J2];rewrite J2 in W.
exists u,j1,j2;split;[reflexivity|split;[exact J1|split;[exact E|split;[exact J2|injection W as<-;reflexivity]]]].
Qed.
Definition spare:N:=10^12.
Theorem erase_paid(s z:state 64 HostMemory.HostMemory)v k:mapped s ->has_heap s ->QdU1.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YA Erase s=Some k ->k+spare+3000000000000*room z<=3000000000000*room s.
Proof.
intros M H Quick E W.
assert(Shape:exists a2,Erase=Seq YlV1(DecCall(strlit "a")One(strlit "get_account")a2 Y29) /\ (forall q,YA(DecCall(strlit "a")One(strlit "get_account")a2 q:prog 64)<=20) /\(exists a1,YlV1=panLang.Call(Some(None,None)) (strlit "destroy_storage")a1))by(eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|eexists;vm_compute;reflexivity]]).
destruct Shape as(a2&Shape&Sa& (a1&Call1)).
pose proof(reached_root Erase s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
set(tail:=DecCall _ _ _ a2 Y29)in*.
destruct(seq_split _ _ _ _ _ _ E W)as[(u&j1&j2&E1&J1&E2&J2& ->)|(E1&_)].
2:{ exfalso;rewrite Call1 in E1;destruct(Yl7s _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
clear E W;rename E2 into E.
pose proof(walked s Quick YlV1 call_fee s call_checked(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ s))M H _ _ _ E1 ltac:(discriminate)J1 eq_refl)as(P1&Hu).
pose proof(YI _ _ _ _ E1 M)as Mu.
assert(Rt:reached Erase s tail u)by exact(reached_child _ _ _ _ _ _ Root(seq_right_run _ _ s u E1)).
unfold tail in E,J2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work j2 J2)as(jg&jr&Jg&Jr& ->).
pose proof(body_is u _ _ body ls rt YRE Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
assert(Rg:reached Erase s YRE(set_locals ls(dec_clock u)))by exact(reached_child _ _ _ _ _ _ Rt(bound_run _ _ _ _ _ u _ ls rt En)).
pose proof(miss_reached s _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(get_split _ x w jg Me Hu B Jg)as Sp;change(room(set_locals ls(dec_clock u)))with(room u)in Sp.
destruct(YdS YRE _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(walked s Quick Y29 rest_fee en rest_checked(reached_child _ _ _ _ _ _ Rt Step)Mx Hx _ _ _ Q ltac:(discriminate)Jr eq_refl)as(P2&_).
pose proof(YlV4 en y v Mx Hx Q)as Take.
pose proof(YdS YlV1 s u _ ltac:(vm_compute;reflexivity)M H E1 eq_refl)as(R1&_).
pose proof(Sa Y29)as Sb.
rewrite(YWm y z T).
assert(A1:call_fee+ask_fee+rest_fee+30+spare+12*56<=3000000000000*56)by(vm_compute;discriminate).
assert(A2:call_fee+miss_fee+rest_fee+30+spare+12*112<=3000000000000*112)by(vm_compute;discriminate).
unfold tail in*;clear -P1 P2 Miss Sp Take R1 R2 Sb A1 A2.
set(st:=YA _)in*;clearbody st.
destruct Sp as[Sp|Sp];lia.
Qed.
End Qdlu.
Module Qdlv.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import Qsj QlT Qyj QFF QSB QvG.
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
Import QN QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QN QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J QdOt QdOu QJ Qay Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qcg QAf QdW1.
Import QdkF QiA Qhf QlQ QeC.
Import Qdls Qdlt Qkw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition erase_given:=[set_row].
Definition erase_table:=known(Qdkm.wd_map erase_given)sharp_rows.
Definition erase_loops:=QdcA.op_loops.
Definition erase_rows:=Eval vm_compute in YfW 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdlr.ds_row].
Print erase_rows.
Definition walk_fee p:N:=match awalk 12 erase_table erase_loops[]erase_rows 200[]p with Some n=>n|None=>0 end.
Definition call_fee:N:=Eval vm_compute in walk_fee Qdlt.YlV1.
Definition rest_fee:N:=Eval vm_compute in walk_fee Qdlt.Y29.
Print call_fee.
Print rest_fee.
Definition miss_rows:=(strlit "record_pre_state_read",record_fee)::(strlit "decode_account_from_leaf",Qdhi.leaf_cost)::set_row::Qdke.decoder_rows.
Definition miss_fee:N:=Eval vm_compute in match Qdkm.wd_cost miss_rows YRE with Some n=>n|None=>0 end.
Print miss_fee.
Lemma call_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Qdlt.YlV1=Some call_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_checked:awalk 12 erase_table erase_loops[]erase_rows 200[]Qdlt.Y29=Some rest_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_checked:YfW 12 erase_table erase_loops[]200[(strlit "destroy_account",[top_word]);(strlit "modify_state_commit",[top_word;top_word])] [Qdlr.ds_row]=erase_rows.
Proof. vm_compute;reflexivity. Qed.
Lemma miss_checked:Qdkm.wd_cost miss_rows YRE=Some miss_fee.
Proof. vm_compute;reflexivity. Qed.
Definition spare:N:=10^12.
Definition least_rate:N:=1500000000000.
Lemma YlV5:call_fee+ask_fee+rest_fee+30+spare+12*56<=least_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma YlV6:call_fee+miss_fee+rest_fee+30+spare+12*112<=least_rate*112.
Proof. vm_compute;discriminate. Qed.
End Qdlv.
Module Qdlw.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QQ QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QN QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp QdOt QdOu QJ Qao Qay Qcz Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qbn Qao QQ Qcz Qcg QAf QdW1.
Import QdkF QiA Qhf QlQ QeC Qjq.
Import Qdls Qdlt Qdlu Qkw QmX Qfo.
Import Qdlv QjS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation Erase:=Yl7w.
Lemma YlV7 {F}:@Yb1 F YA(Yh guestFn_record_pre_state_read)record_fee.
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(ps,(Yh guestFn_record_pre_state_read,sh)))by(eexists _,_;vm_compute;reflexivity).
destruct D as(ps&sh&D);refine(YlUJ F _ _ _ _ _ D _);vm_compute;reflexivity.
Qed.
Section Swept.
Context(s:state 64 HostMemory.HostMemory).
Hypothesis M:mapped s.
Hypothesis H:has_heap s.
Hypothesis Quick:QdU1.cheap_destroys Erase s.
Lemma given_rows:List.Forall(YaW Erase s)erase_given.
Proof.
constructor;[|constructor].
refine(YdK Erase s "htab_set" _ _ _(Ydr _ _ _ _(QdVR.YWs _)));vm_compute;reflexivity.
Qed.
Lemma YlV8:forall f args out,erase_table f args=Some out ->YtU Erase s f args out.
Proof. exact(YkUg Erase s YoX(Qdkm.wd_map erase_given)sharp_rows YHQ(Qdkm.wd_env_ok Erase s erase_given given_rows) (YSl _)). Qed.
Lemma rows_alive:List.Forall(Ybs 12 Erase s)erase_rows.
Proof.
rewrite<-rows_checked;apply YG9;[exact YlV8|exact(QdcA.op_loops_hold Erase s)|constructor|].
constructor;[|constructor];exact(Qdlr.ds_row_alive 12 Erase s ltac:(discriminate)Quick).
Qed.
Lemma walked p n(u:state 64 HostMemory.HostMemory):awalk 12 erase_table erase_loops[]erase_rows 200[]p=Some n ->reached Erase s p u ->mapped u ->has_heap u ->Ycl 12 u p n.
Proof.
intros Q R Mu Hu.
exact(YkZe 12 erase_table erase_loops[]erase_rows Erase s YlV8(QdcA.op_loops_hold Erase s) (List.Forall_nil _)rows_alive 200 p[]n u Q R Mu Hu(knows_none _ u)).
Qed.
Lemma miss_reached:YbZ Erase s YRE miss_fee.
Proof.
refine(Qdkm.wd_cost_sound Erase s miss_rows YRE miss_fee _ miss_checked).
constructor;[|constructor;[|constructor;[|apply Qdke.decoder_given]]].
- refine(YdK Erase s "record_pre_state_read" _ _ _(Ydr _ _ _ _ YlV7));vm_compute;reflexivity.
- refine(YdK Erase s "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(@Qdhi.account_price _)));vm_compute;reflexivity.
- refine(YdK Erase s "htab_set" _ _ _(Ydr _ _ _ _(QdVR.YWs _)));vm_compute;reflexivity.
Qed.
End Swept.
Theorem erase_least(s z:state 64 HostMemory.HostMemory)v k:mapped s ->has_heap s ->QdU1.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YA Erase s=Some k ->k+spare+least_rate*room z<=least_rate*room s/\room z<=room s.
Proof.
intros M H Quick E W.
assert(Shape:exists a2,Erase=Seq YlV1(DecCall(strlit "a")One(strlit "get_account")a2 Y29) /\ (forall q,YA(DecCall(strlit "a")One(strlit "get_account")a2 q:prog 64)<=20) /\(exists a1,YlV1=panLang.Call(Some(None,None)) (strlit "destroy_storage")a1))by(eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|eexists;vm_compute;reflexivity]]).
destruct Shape as(a2&Shape&Sa& (a1&Call1)).
pose proof(reached_root Erase s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
set(tail:=DecCall _ _ _ a2 Y29)in*.
destruct(seq_split _ _ _ _ _ _ E W)as[(u&j1&j2&E1&J1&E2&J2& ->)|(E1&_)].
2:{ exfalso;rewrite Call1 in E1;destruct(Yl7s _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
clear E W;rename E2 into E.
pose proof(walked s Quick YlV1 call_fee s call_checked(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ s))M H _ _ _ E1 ltac:(discriminate)J1 eq_refl)as(P1&Hu).
pose proof(YI _ _ _ _ E1 M)as Mu.
assert(Rt:reached Erase s tail u)by exact(reached_child _ _ _ _ _ _ Root(seq_right_run _ _ s u E1)).
unfold tail in E,J2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work j2 J2)as(jg&jr&Jg&Jr& ->).
pose proof(body_is u _ _ body ls rt YRE Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
assert(Rg:reached Erase s YRE(set_locals ls(dec_clock u)))by exact(reached_child _ _ _ _ _ _ Rt(bound_run _ _ _ _ _ u _ ls rt En)).
pose proof(miss_reached s _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(get_split _ x w jg Me Hu B Jg)as Sp;change(room(set_locals ls(dec_clock u)))with(room u)in Sp.
destruct(YdS YRE _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(walked s Quick Y29 rest_fee en rest_checked(reached_child _ _ _ _ _ _ Rt Step)Mx Hx _ _ _ Q ltac:(discriminate)Jr eq_refl)as(P2&_).
pose proof(YlV4 en y v Mx Hx Q)as Take.
pose proof(YdS YlV1 s u _ ltac:(vm_compute;reflexivity)M H E1 eq_refl)as(R1&_).
pose proof(Sa Y29)as Sb.
rewrite(YWm y z T).
pose proof YlV5 as A1;pose proof YlV6 as A2.
unfold tail in*;clear -P1 P2 Miss Sp Take R1 R2 Sb A1 A2.
set(st:=YA _)in*;clearbody st.
unfold least_rate in*;destruct Sp as[Sp|Sp];split;lia.
Qed.
Theorem erase_paid C(s z:state 64 HostMemory.HostMemory)v k:least_rate<=C ->mapped s ->has_heap s ->QdU1.cheap_destroys Erase s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YA Erase s=Some k ->k+spare+C*room z<=C*room s.
Proof. intros Le M H Quick E W;destruct(erase_least s z v k M H Quick E W)as(X&Y);clear -Le X Y;nia. Qed.
End Qdlw.
Module Qdlx.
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
Import QN QT Qbe Qf0 QaQ QJ Qef Qab QaM.
Import words alignment.
Import Qat Qa9.
Import QaQ ProtectedGlobal.
Import Qbn Qao Qay QT QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import alignment.
Import QJ QN QT Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qao Qay QbM QaQ Qas Qt5.
Import SiteTracker Qann.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qbn Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas Qat Qby QN QT QJ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QaX.
Import QNI Qb1F QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qao Qby QiB QcYc QcYd QT QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import Qbn.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qap QN Qao Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 Q8e QRk Q3y QbRq QfY Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN Qgk QaH QJ Qa3 Qao Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA Qbn QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qao Qay QaX QT Qqb QaMp QAJ QCJ Qcs QzL QbLt QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab QfW Qfp Ql5 QfY Qa2 Qbp Qao Qay QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QmN QS7.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qoz QgQ Qay Qbu Qa2 Qao QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG.
Import QcII Qh5.
Import Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QYB QYO QdO Qab QaQ QT QJ QN QED Qat QiN Qas QaT Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QaH.
Import QSB QbY QXq QPz QcqK Qsj.
Import QQb QcqP QJ QN QT QbY Qh5.
Import QcqI QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF.
Import Qc3c QQb.
Import Qa9.
Import QcK QaQ QED Qdc Qlc QdO Qqh QJ Qab QN QT QaT Qat QdE8 Qr5 QcqK QPz QcqJ QcJ QdEE QdDt QdDu.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker QXq.
Import Qyj Qsj QdDo QaM QdE7 QdEC QdEG QdEe QdF0 QdFw.
Import Qat.
Import QaP QeQ QT QN Qbn Qds Qfl Qao Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw.
Import SiteTracker QdDo.
Import QcJg QcJq QdIf QdKM QrN QdKQ QdKS QT QN.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QAf Qay QbM QaP Qao.
Import Qbn IRPreSettled.
Import Qm0 QaT.
Import Q0l Qa9 Qat Qcg Q83 QdVU QdVa.
Import extra.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qbn Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qbn Qao Qay QT.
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
Import Qao Qay Qbn FrameIterationWork QJ QbM.
Import QaM Qds QeC Qv8 Qhc Qfo QmY Q7h Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QdjJ QeC Qfo Q7h.
Import QeN.
Import IRPreSettled Q83.
Import QdVb QdkD QaT Qat.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation YfO:=(Yh guestFn_idx_start_account).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition least_rate:N:=1600000000000.
Definition YlV9:state2:=((((fst accounted|+ (strlit "decode_account_from_leaf",Qdhi.leaf_cost)) |+ (strlit "ws_account_leaf",QdYY.leaf_steps)) |+ (strlit "record_pre_state_read",QdkF.record_fee)) |+ (strlit "htab_set",QdVR.YJ9),snd accounted).
Lemma YlVA:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "decode_account_from_leaf"))=Some Qdhi.leaf_body.
Proof. vm_compute;reflexivity. Qed.
Lemma YlVB:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "record_pre_state_read"))=Some(Yh guestFn_record_pre_state_read).
Proof. vm_compute;reflexivity. Qed.
Lemma YlVC:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set).
Proof. vm_compute;reflexivity. Qed.
Local Opaque accounted Qdhi.leaf_cost QdYY.leaf_steps Qdhi.leaf_body QdkF.record_fee QdVR.YJ9.
Lemma YlVD {F}(a:state2)f1 f2 f3 f4 p1 p2 p3 p4 n1 n2 n3 n4:good F a ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f1)=Some p1 ->@Yb1 F YA p1 n1 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f2)=Some p2 ->@Yb1 F YA p2 n2 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f3)=Some p3 ->@Yb1 F YA p3 n3 ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f4)=Some p4 ->@Yb1 F YA p4 n4 ->good F((((fst a|+ (f1,n1)) |+ (f2,n2)) |+ (f3,n3)) |+ (f4,n4),snd a).
Proof.
intros(Env&All)D1 B1 D2 B2 D3 B3 D4 B4.
exact(conj(YlTx _ _ _ _(YlTx _ _ _ _(YlTx _ _ _ _(YlTx _ _ _ _ Env D1 B1)D2 B2)D3 B3)D4 B4)All).
Qed.
Lemma YlVE F:good F YlV9.
Proof.
exact(YlVD accounted(strlit "decode_account_from_leaf")(strlit "ws_account_leaf")(strlit "record_pre_state_read")(strlit "htab_set")Qdhi.leaf_body(Yh guestFn_ws_account_leaf)(Yh guestFn_record_pre_state_read)(Yh guestFn_htab_set)Qdhi.leaf_cost QdYY.leaf_steps QdkF.record_fee QdVR.YJ9(accounted_good F)YlVA(@Qdhi.account_price F)YlTw(QdYY.YRQ F)YlVB(@Qdlw.YlV7 F)YlVC(QdVR.YWs F)).
Qed.
Definition YlVF:state2:=List.fold_left(Ykg1 trial_text)YlU0 YlV9.
Lemma YlVG F:good F YlVF.
Proof. unfold YlVF;apply(Ykg3 F _(trial_text_ok F)),YlVE. Qed.
Definition lean_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YHv trial_text YlVF 60 p[])else None.
Definition start_quote:=Eval vm_compute in lean_quote YfO.
Definition YlVH:N:=Eval vm_compute in match start_quote with Some n=>n|None=>0 end.
Print YlVH.
Lemma YlVI:lean_quote YfO=Some YlVH.
Proof. vm_compute;reflexivity. Qed.
Lemma YlVJ:YlVH<=least_rate*80.
Proof. vm_compute;discriminate. Qed.
Local Opaque YlVF.
Lemma YlVK {F} root(start:state 64 F)p n:lean_quote p=Some n ->Ybt 0 root start p n.
Proof.
unfold lean_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YHv _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yri _ _ _ _ _ Fl),Ydr;intros s r t k M E Nt W;destruct(YlVG F)as(Nm&All).
exact(proj1(cost_sound(known(fst YlVF)(snd YlVF))_ 60 p s[]o(known_ok F(fst YlVF)(snd YlVF)Nm All)(Ykg0 F trial_text 60(fst YlVF)(snd YlVF)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
End Qdlx.
Module Qdly.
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
Import QN QT QU Qbe Qf0 QaQ QQ QJ Q3o Qev Qef Qab Qau QaM.
Import words alignment.
Import Qat Qau Qa9 Qag.
Import Q3o QaQ ProtectedGlobal.
Import QQ Qay QT QU QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7 Qa2w.
Import alignment.
Import QG Qag QQ QJ QN QT QU Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 Qau QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qau Qat Qby QN QT QJ Qag QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI QYN Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj Qev QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import Qet.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT QU Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7 Qvr.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Ql3 Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qag QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QnG Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT Qag QU QQ QJ QN QED Qat Qau QiN Qas QG QaT QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH Qev QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF.
Import Qc3c QQb.
Import Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qb5 Qqh QJ Qab QQ QG QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN Qau ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdFw.
Import QdG0 QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QcJI QcJM QdF0 QcJw QNJ.
Import SiteTracker QdDo QdG0.
Import QcJg QcJq QdIf QdKM QrN QdKQ QdKS QU QT QN.
Import Qsx QoT Qhj Qem Qet QJ QeQ Qg2 Qag QAf Qay QbM QaP.
Import IRPreSettled.
Import Qm0 Qau QaT.
Import Q0l QSw Qa9 Qat Qb5 QQ QVI Q3o Qb6I Qcz Qcg QzV Q83 QdVU QdVa.
Import extra.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Import SourceSemantics.
Import QNJ Qay.
Import string.
Import mlstring.
Import Ast.
Import QNJ Qay QT.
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
Import QQ Qay FrameIterationWork QJ QbM.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcz Qcg Qvu QbM QAf.
Import QzV IRPreSettled QdKr QeC Qfo Q7h.
Import QdjK QeN.
Import QzV IRPreSettled Q83 Qdha QdkC.
Import QdVb QdkD QdkE Qdlx QaT Qb5 Qat Q3o Qau.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Local Abbreviation YfO:=(Yh guestFn_idx_start_account).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Local Opaque YlVF lean_quote.
  Section Gap.
Context {F:Type}.
Definition gapped(p:prog 64)(d:N):=forall(s t:state 64 F)r,mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s.
Definition idle(p:prog 64):=forall(s t:state 64 F)r,mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s/\has_heap t.
Lemma YlVL calls p:floor_ok p=true ->List.forallb(entry_ok(strlit "heap_ptr")(Qmz.in_list calls))(functions guestAst)=true ->keeps_key(strlit "heap_ptr")(Qmz.in_list calls)p=true ->idle p.
Proof.
intros Fl K1 K2 s t r M H E S.
destruct(YdS p s t r Fl M H E(YGi r S))as(_&Ht);split;[|exact Ht].
pose proof(Yao _ _ K1(p,s)(proj1 M)K2 _ _ E)as Same;cbn[snd]in Same.
unfold room,YoG;rewrite Same;reflexivity.
Qed.
Lemma YlVM p d:@takes F p d ->gapped p d.
Proof. intros T s t r M H E S;right;exact(proj1(T s t r M H E S)). Qed.
Lemma gap_dec key sh e q d:gapped q d ->gapped(Dec key sh e q)d.
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.
Lemma gap_seq p q d:idle p ->gapped q d ->gapped(Seq p q)d.
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;left;exact(proj1(P s u _ M H L S)).
- destruct(P s u None M H L eq_refl)as(X&Y);rewrite<-X;exact(Q u t r(YI _ _ _ _ L M)Y E S).
Qed.
Lemma gap_bind key sh f args q d: (forall(s:state 64 F)body ls rt,mapped s ->QJ.entry_call s f args body ls rt ->idle body) ->gapped q d ->gapped(DecCall key sh f args q)d.
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
destruct(P s body ls rt M ltac:(exists vs;auto)(set_locals ls(dec_clock s))z _ M H B eq_refl)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;pose proof(Q en y o(YI _ _ _ _ B M)Y Qe S)as X2;change(room en)with(room z)in X2 end.
lazymatch goal with|-room ?w=_ \/_=>change(room w)with(room y)end;rewrite<-X;exact X2.
Qed.
End Gap.
Definition part_a:prog 64:=match YfO with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition part_b:prog 64:=match YfO with Dec _ _ _(Seq _(Seq b _))=>b|_=>panLang.Skip end.
Definition part_h:prog 64:=match YfO with Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq h _))))=>h|_=>panLang.Skip end.
Definition find_args:list(exp 64):=[Var Global(Yag false);Var Local(strlit "kb")].
Lemma YlVN:YfO=Dec(strlit "kb")One(Var Global Ybm)(Seq part_a(Seq part_b(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")find_args(Seq part_h YlU5)))).
Proof. vm_compute;reflexivity. Qed.
Definition YlVO:list mlstring:=Eval vm_compute in strlit "htab_get"::(Qoj.YjQ(Seq part_a part_b)++Qoj.YjQ getb).
Lemma YlVP:List.forallb(entry_ok(strlit "heap_ptr")(Qmz.in_list YlVO))(functions guestAst)=true/\ (forallb(fun p=>keeps_key(strlit "heap_ptr")(Qmz.in_list YlVO)p&&floor_ok p)[part_a;part_b;part_h;getb]=true/\taken 60 YlU5=Some 80).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlVQ {F} p:List.In p[part_a;part_b;part_h;getb] ->@idle F p.
Proof.
intro I;destruct YlVP as(K&L&_);rewrite forallb_forall in L;specialize(L p I);apply andb_true_iff in L as(L&Fl).
exact(YlVL YlVO p Fl K L).
Qed.
Lemma YlVR {F}:@gapped F YfO 80.
Proof.
rewrite YlVN;apply gap_dec,gap_seq;[apply YlVQ;cbn;auto|apply gap_seq;[apply YlVQ;cbn;auto|]].
apply gap_bind;[|apply gap_seq;[apply YlVQ;cbn;auto|exact(YlVM _ _(Yl4K 60 YlU5 80(proj2(proj2 YlVP))))]].
intros s b ls rt M En;pose proof(Yte s "htab_get" _ b ls rt _ M En ltac:(vm_compute;reflexivity))as ->;apply YlVQ;cbn;auto.
Qed.
  Definition get28:N:=Eval vm_compute in match YYB 28 with Some c=>100+Yl6B 28+c|None=>0 end.
Lemma quick28 {F}(s:state 64 F)tab:Ya s(strlit "t")tab ->ripe s tab 28 ->calm s(Yh guestFn_htab_get)get28.
Proof. intros T R;destruct(YYB 28)as[c|]eqn:C;[|vm_compute in C;discriminate C];pose proof(Yl6G s tab 28 c T R eq_refl C)as X;vm_compute in C;injection C as<-;exact X. Qed.
Section Index.
Context {F:Type}.
Definition YlVS(hp:word 64)r(buf:word 64)(s:state 64 F):=mapped s/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) /\YaB s hp r/\Ya s(strlit "kb")buf.
Lemma YlVT p s t hp r buf:YvZ p ->w2n buf+64<=dimword 64 ->Yaw r=28 -> (forall b n,YV r b n ->YU b n buf 64) ->YlVS hp r buf s ->evaluate(p,s)=(None,t) ->YlVS hp r buf t.
Proof.
intros Piece Fit Sz Apart(M&Name&Ready&K)Run.
destruct(YKo s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YI _ _ _ _ Run M)|split;[|split;[|unfold Ya;rewrite Loc;exact K]]].
- rewrite<-Name;refine(ProtectedGlobal.globals_check_sound _ _(Yuj _ 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];vm_compute;reflexivity.
- pose proof Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg(Lo&Hi).
specialize(Apart b n Seg);unfold YU in Apart;apply Around;lia.
Qed.
Implicit Type s:state 64 F.
Definition hit_fee:N:=200000.
Theorem YlVU s:mapped s ->index_site s ->calm s YfO hit_fee.
Proof.
intros M(hp&r&buf&_&KB&Fit&Name&Sz&Ready&Apart).
rewrite YlVN;assert(Pa:YvZ part_a)by(left;vm_compute;reflexivity);assert(Pb:YvZ part_b)by(right;left;vm_compute;reflexivity).
unfold hit_fee.
by_dec 199000;[fee|].
intros v V _;cbn[eval]in V;rewrite KB in V;injection V as<-.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(P:YlVS hp r buf s1)by(split;[exact M|split;[exact Name|split;[exact(Yeuz s s1 eq_refl eq_refl eq_refl hp r Ready)|unfold Ya,s1;apply YnZ]]]).
clearbody s1.
by_seq 40000 150000;[lia|exact(Yl6V s1 _(proj1 P)Pa)|intros u E _ _].
pose proof(YlVT _ s1 u hp r buf Pa Fit Sz Apart P E)as Pu.
by_seq 40000 100000;[lia|exact(Yl6V u _(proj1 Pu)Pb)|intros u1 E1 _ _].
pose proof(YlVT _ u u1 hp r buf Pb Fit Sz Apart Pu E1)as(Mu&Nm&Rd&Kb).
by_bind get28 200;[unfold get28;fee| |].
- refine(get_calm u1 _(Yo r)(ValWord buf)28 get28 Mu _(Yl6S u1 hp r 28 Mu Rd Sz)(fun x=>quick28 x _)).
unfold find_args;cbn[extra.OPT_MMAP eval];rewrite Nm,Kb;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[fee|by_quote|intros;exact(Yl5z _ _ _ _(Yl4K 60 YlU5 80(proj2(proj2 YlVP)))eq_refl)].
Qed.
End Index.
Theorem YlVV {F}(root:prog 64)(start:state 64 F)C:least_rate<=C ->(forall s,reached root start YfO s ->index_site s) ->settled root start 0 C YfO hit_fee.
Proof.
intros Le Sites.
assert(Fl:floor_ok YfO=true)by(vm_compute;reflexivity).
refine(YlTt root start 0 C YfO YlVH hit_fee 80 _(N.le_0_l _)_ _ _).
- pose proof(Yl5j root start 0 0 YfO YlVH 0(YlVK root start YfO YlVH YlVI)(Yl4C YfO Fl))as Z.
rewrite N.sub_0_r in Z;exact Z.
- rewrite N.sub_0_r;exact(N.le_trans _ _ _ YlVJ(N.mul_le_mono_r _ _ 80 Le)).
- intros s t r _;exact(YlVR s t r).
- intros s R M;exact(YlVU s M(Sites s R)M).
Qed.
End Qdly.
Module Qdlz.
Import BBCopy QaI.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QbL QN QG Qa2.
Import QpX Qn4 QcJ QfI Qn8 QgZ Qbp QT Qq6 Qcj QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QjX QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qcj Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng Qaw QN QG.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX Qb6 Qcl Qcn QcR Qej Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QuX QcvK Qd7J QcG.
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
Import Qaw QJ QN QG.
Import QdcX Qdds.
  Definition first_heads_code:Prop:=covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall s,reached QG.entry_call start driver s ->2<=clock s ->~Yl3 s ->code_db start s).
Theorem loop_heads_code:first_heads_code ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~Yl3 head ->Qbp.driver_prefix head x ->Yam Yap x=true ->2<=clock x ->code_db start x).
Proof.
intro First;refine(Ya8 _ _ _(Yab _ _ First(Yab _ _ Ye5(Yab _ _ Ycn Yei)))).
intros input ctxt s0 k(Db&D&Facts&Meter&_);cbv zeta;intros head x At Open Pre On Tx.
assert(Time:2<=clock head).
{ pose proof(Yas _ _ _ _(Qcj.Yck head x Pre))as Q;change(clock x<=clock head)in Q;lia. }
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((_&_&Later) &Late) &_).
destruct(Late(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
exact(code_db_heads input ctxt s0 k(0+1)head D U1 P1 Seeds Heads At Time Open(Y0o input ctxt s0 k(0+1)D U1 P1 Seeds Heads Later head At Time Open)(Db head At Time Open)x Pre On ltac:(lia)).
Qed.
End Qdlz.
Module Qdm0.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import Qds Qfo Qcg QF2 Qcl Qcn.
Import QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 Qdx Qcg.
Import QGP QeW QKA.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qcl Qcn Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QyD QlQ QXN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
  Import QdU8 QdU9 QdUA.
Import IRBackCapBuilderShift.
Import QdUB.
Import string.
Import mlstring.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition ds_row:Qhf.YbJ:=(strlit "destroy_storage",([(0,18446744073709551615)],QdTw.quick_fee)).
Lemma ds_row_alive C root(start:state 64 HostMemory):12<=C ->QdU1.cheap_destroys root start ->QlQ.Ybs C root start ds_row.
Proof.
intros Rate Ch ps body sh D s vs At M H _ _ _;cbn[fst snd ds_row]in*.
assert(Ds:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",panLang.One)],(QRM.YEn,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
intros r t k E Nt W A;first[exact(Ch s At r t k E Nt W H A C Rate)|exact(proj2(Ch s At)r t k E Nt W H A C Rate)].
Qed.
Theorem destroy_in_rounds C:12<=C ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(QlQ.Ybs C YR s)[ds_row]).
Proof.
intro Rate;apply(QXN.YTs 3).
refine(Ya8 _ _ _ rounds_quick).
intros input ctxt s0 k Ch Late s t At _;constructor;[|constructor].
exact(ds_row_alive C YR s Rate(Ch Late s At)).
Qed.
End Qdm0.
Module Qdm1.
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
Import Qds QeC Qhc Qfo QmY Qkw QmX QjS QJ QQ QN QT QbT.
Open Scope N_scope.
Import QdkG.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import Qbx Qay Qao Qbn.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition count_new:N:=Eval vm_compute in Qdca.count_steps QrN.YgD.
Definition item_new:N:=Eval vm_compute in Qdcb.item_cost.
Definition fully_new:N:=Eval vm_compute in Qdcb.decode_cost.
Definition lookup_new:N:=Eval vm_compute in Q23.trie_lookup_price.
  Definition leaf_new:N:=QdYY.leaf_steps.
Lemma leaf_new_price F:@Yb1 F YA(Yh guestFn_ws_account_leaf)leaf_new.
Proof. exact(QdYY.YRQ F). Qed.
Definition decoder_rows:=[(strlit "ws_account_leaf",leaf_new);(strlit "trie_lookup",lookup_new);(strlit "rlp_list_count",count_new);(strlit "rlp_item",item_new);(strlit "rlp_decode_fully",fully_new)].
Section Rows.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma decoder_given:List.Forall(YaW root start)decoder_rows.
Proof.
unfold decoder_rows;repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- refine(Qjq.YdK root start "ws_account_leaf" _ leaf_new _(Ydr _ _ _ _(leaf_new_price F)));vm_compute;reflexivity.
- refine(Qjq.YdK root start "trie_lookup" _ lookup_new _(Ydr _ _ _ _(Q23.trie_lookup_work F)));vm_compute;reflexivity.
- refine(Qjq.YdK root start "rlp_list_count" _ count_new _(Ydr _ _ _ _(Qdcb.count_price F)));vm_compute;reflexivity.
- refine(Qjq.YdK root start "rlp_item" _ item_new _(Ydr _ _ _ _(Qdcb.item_price F)));vm_compute;reflexivity.
- refine(Qjq.YdK root start "rlp_decode_fully" _ fully_new _(Ydr _ _ _ _(Qdcb.decode_price F)));vm_compute;reflexivity.
Qed.
End Rows.
Definition wd_clear:=(strlit "destroy_storage",8000000000000)::(strlit "decode_account_from_leaf",QdhW.leaf_cost)::(strlit "htab_set",6349299548827)::decoder_rows.
Definition names_wd:=List.map strlit["record_pre_state_read";"jset";"set_account";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(Ykdm P)names_wd(YBM P).
Lemma wd_env_ok {F} root(start:state 64 F)P:List.Forall(YaW root start)P ->Yhi root start(YaI(wd_map P)).
Proof.
intro G;unfold wd_map;apply(YkUm(Ykdm P) (fun w=>Yhi root start(YaI w)) (fun w f=>YPk root start P w f)).
exact(YMa root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map QeC.rc(Qfo.cost(QeC.known(wd_map P)sharp_rows)Yea 40 p[]).
Definition wd_credit_quote:=wd_cost wd_clear credit_body.
Definition wd_credit_price:N:=Eval vm_compute in match wd_credit_quote with Some n=>n|None=>0 end.
Print wd_credit_price.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(YaW root start)P ->wd_cost P p=Some n ->YbZ root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qfo.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qfo.YakE root start YoX Yea YHQ Ykdq sharp_rows _ 40 _ o(YSl F) (wd_env_ok _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):mapped s ->YlUM credit_body s ->QbT.Ybq s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(YaW credit_body s)wd_clear).
{ constructor;[|constructor;[|constructor;[|apply decoder_given]]].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k).
refine(Qjq.YdK credit_body s "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(@QdhW.account_price F))).
vm_compute;reflexivity.
refine(Qjq.YdK credit_body s "htab_set" _ _ _(Ydr _ _ _ _(QdVR.YWs F))).
vm_compute;reflexivity. }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End Qdm1.
Module Qdm2.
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
Import Qds QeC Qhc Qfo QmY QjS QJ QQ QN QT QdkG Qay Qao.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5 QyK.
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
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QFF QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 Qcs3 QPI QuY QSB Qcsy Qcss QvG QHx QzJ QkV.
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
Import QN QQ QaM QqO QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QkV QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QTi QTO QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import Q6K Q1J QKn Qc3y QkV QUh QyK Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QN QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QdDl Qd9S QdDm QTO QdOp QdOt QdOu QJ Qao Qay Qcz Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qao QQ Qcz Qcg QAf QdW1.
Import QdkF QiA Qhf QeC Qjq.
Import Qdls Qdlt Qdlu Qfo.
Import Qdlv QjS Qdm1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation creditb:=(Yh guestFn_create_ether).
Definition credit_rate:N:=1590000000000.
Definition YlVW:prog 64:=match creditb with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YlVX:=(strlit "destroy_storage",8000000000000)::Qdlv.miss_rows.
Definition YlVY:N:=Qdlv.miss_fee.
Definition rest_quote:=Eval vm_compute in Qdkm.wd_cost YlVX YlVW.
Definition YlVZ:N:=Eval vm_compute in match rest_quote with Some n=>n|None=>0 end.
Print Qdlv.miss_fee.
Print YlVZ.
Print ask_fee.
Lemma YlVa:Qdkm.wd_cost YlVX YlVW=Some YlVZ.
Proof. vm_compute;reflexivity. Qed.
Lemma YlVb:ask_fee+YlVZ+30<=credit_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma YlVc:YlVY+YlVZ+30<=credit_rate*112.
Proof. vm_compute;discriminate. Qed.
Lemma YlVd:exists a1,creditb=DecCall(strlit "a")One(strlit "get_account")a1 YlVW/\(forall q,YA(DecCall(strlit "a")One(strlit "get_account")a1 q:prog 64)<=20) /\QzV.taken 60 YlVW=Some 56.
Proof. eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|vm_compute;reflexivity]]. Qed.
Section Credit.
Context(s:S).
Hypothesis M:mapped s.
Hypothesis Quick:YlUM creditb s.
Lemma YlVe:List.Forall(YaW creditb s)YlVX.
Proof.
constructor;[|constructor;[|constructor;[|constructor;[|apply Qdke.decoder_given]]]].
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(Quick u At r t k).
- refine(YdK creditb s "record_pre_state_read" _ _ _(Ydr _ _ _ _ Qdlw.YlV7));vm_compute;reflexivity.
- refine(YdK creditb s "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(@Qdhi.account_price _)));vm_compute;reflexivity.
- refine(YdK creditb s "htab_set" _ _ _(Ydr _ _ _ _(QdVR.YWs _)));vm_compute;reflexivity.
Qed.
Lemma YlVf:YbZ creditb s YRE YlVY.
Proof.
pose proof YlVe as G;unfold YlVX in G;inversion G as[|? ? _ G1];subst.
exact(Qdkm.wd_cost_sound creditb s Qdlv.miss_rows YRE YlVY G1 Qdlv.miss_checked).
Qed.
Lemma YlVg:YbZ creditb s YlVW YlVZ.
Proof. exact(Qdkm.wd_cost_sound creditb s YlVX YlVW YlVZ YlVe YlVa). Qed.
End Credit.
Theorem credit_paid(s z:S)v k:mapped s ->has_heap s ->YlUM creditb s ->evaluate(creditb,s)=(Some(panSem.Return v),z) ->source_work YA creditb s=Some k ->k+credit_rate*room z<=credit_rate*room s/\has_heap z.
Proof.
intros M H Quick E W.
destruct(YdS creditb s z _ ltac:(vm_compute;reflexivity)M H E eq_refl)as(_&Hz0);split;[|exact Hz0].
destruct YlVd as(a1&Shape&Sa&Tk).
pose proof(reached_root creditb s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work k W)as(jg&jr&Jg&Jr& ->).
pose proof(body_is s _ _ body ls rt YRE M En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Rg:reached creditb s YRE(set_locals ls(dec_clock s)))by exact(reached_child _ _ _ _ _ _ Root(bound_run _ _ _ _ _ s _ ls rt En)).
pose proof(YlVf s Quick _ _ _ _ Rg Me B ltac:(discriminate)Jg)as Miss.
pose proof(get_split _ x w jg Me H B Jg)as Sp;change(room(set_locals ls(dec_clock s)))with(room s)in Sp.
destruct(YdS YRE _ x _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock s)))with(room s)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals s)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Sp.
pose proof(YlVg s Quick _ _ _ _(reached_child _ _ _ _ _ _ Root Step)Mx Q ltac:(discriminate)Jr)as Rest.
destruct(QzV.Yl4K 60 YlVW 56 Tk en y _ Mx Hx Q eq_refl)as(Take&_).
pose proof(Sa YlVW)as Sb.
rewrite(YWm y z T).
pose proof YlVb as A1;pose proof YlVc as A2.
set(st:=YA _)in*;clearbody st.
clear -Rest Miss Sp Take R2 Sb A1 A2.
destruct Sp as[Hit|New].
- assert(X:credit_rate*(room y+56)<=credit_rate*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in X;lia.
- assert(X:credit_rate*(room y+112)<=credit_rate*room s)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in X;lia.
Qed.
End Qdm2.
Module Qdm3.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QrN.
  Definition YlVh:N:=700.
Definition YlVi:N:=25.
Definition YlVj(size:N):N:=YlVh+YlVi*N.min size YgD.
Definition YlVk(h:N) (d s n:word 64) (l:env) (_:world) (a:N):Prop:=exists c,l=[(strlit "i",ValWord c);(strlit "a",ValWord d);(strlit "b",ValWord s);(strlit "n",ValWord n)] /\ (inside d(w2n c) /\w2n c<=w2n n) /\a<=h+YlVi*w2n c.
Ltac fast_to_bound:=try match goal with|- _ _ _(after _ _)=>match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr end|Hx:forall k,_ ->?K k|- ?K _=>apply Hx end.
Ltac fast_equal_bound:=fast_to_bound;unfold after in*;match goal with I:inside ?d(w2n ?c),L:w2n ?c<=w2n ?n,A:_<=_+YlVi*w2n ?c|- _<=YlVj(w2n ?n)=>pose proof(Y3t d _ I);unfold YlVj,YlVh,YlVi,YgD in*;lia end.
Ltac fast_equal_loop h d s n:=apply(Ye2(YlVk h d s n)); [first[eexists;split;[reflexivity|split;[split;[first[assumption|left;reflexivity]|first[assumption|apply N.le_0_l]]|unfold after in*;unfold YlVi in*;first[lia|change(w2n(n2w 0:word 64))with 0;lia]]]] |intros ? ? ? (?c& -> & (?In& ?Le) & ?Co);reduce;split;[fast_equal_bound|split;intro]].
Ltac fast_equal_next:=match goal with G:(if word_cmp asm.NotLower ?n(?c+n2w ?z)%w then _ else _)<>_,E:w2n(?c+n2w ?z)%w=_,I:inside ?d(w2n ?c+?z),Co:_<=_+_*_|- _=>eexists;split;[reflexivity|split;[split;[rewrite E;exact I|rewrite E;exact(YhwK n c z E G)]|rewrite E;unfold after,YlVi in*;lia]]end.
Ltac fast_equal_round:=walk;try solve[fast_equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;fast_equal_bound end];match goal with I:inside ?d(w2n ?c) |- _=>first[match goal with A:ordinaryDomain(d+c)%w,B:ordinaryDomain(d+(c+n2w 24))%w|- _=>destruct(YhwJ d c 24 32 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:YoB(d+c)%w,B:YoB(d+(c+n2w 7))%w|- _=>destruct(copy_step d c 7 8 I eq_refl eq_refl A B)as[?In' ?E']end|match goal with A:ordinaryDomain(d+c)%w|- _=>destruct(YhwJ d c 0 8 I eq_refl eq_refl A)as[?In' ?E'];[rewrite(proj1 WORD_ADD_0);exact A|]end]end;fast_equal_next.
Ltac fast_equal_last d s n:=fast_equal_loop 130 d s n; [walk;try solve[fast_equal_bound];try solve[match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;fast_equal_bound end];match goal with A:YoB(d+?c)%w,G:_<>_,In:inside d(w2n ?c),Co:_<=_+_*_|- _=>destruct(copy_step d c 0 1 In eq_refl eq_refl A)as[In' E'];[rewrite(proj1 WORD_ADD_0);exact A|];apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G;eexists;split;[reflexivity|rewrite E';split;[split;[exact In'|lia]|unfold after,YlVi in*;lia]]end|walk;try solve[fast_equal_bound];match goal with Hr:forall v w' k,_ ->_|- _=>apply Hr;fast_equal_bound end].
Theorem YlVl a b n w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=YlVj(w2n n) ->kx k) ->(forall v w' k,k<=YlVj(w2n n) ->kr v w' k) ->goes[]30(Yh guestFn_memeq) [(strlit "a",ValWord a);(strlit "b",ValWord b);(strlit "n",ValWord n)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold guestFn_memeq.
open_step. walk.
all:try solve[apply Hx;unfold after,YlVj,YlVh;lia]. all:try solve[apply Hr;unfold after,YlVj,YlVh;lia].
- fast_equal_loop 100 a b n;[fast_equal_round|].
fast_equal_loop 110 a b n;[fast_equal_round|].
fast_equal_loop 120 a b n;[fast_equal_round|].
fast_equal_last a b n.
- fast_equal_loop 120 a b n;[fast_equal_round|].
fast_equal_last a b n.
Qed.
Definition YlVm:N:=YlVj YgD.
Lemma YlVn n:YlVj n<=YlVm.
Proof. unfold YlVm,YlVj,YlVi;lia. Qed.
  Ltac fast_dead_loop:=match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a));[split;reflexivity|intros ? ? ? [-> ->];reduce;split;[|exact I]]end.
Ltac fast_close_paid:=unfold after,YlVm,YlVj,YlVh,YlVi,YgD;lia.
Theorem YlVo {F}:@Yb1 F YA(Yh guestFn_memeq)YlVm.
Proof.
refine(Ypa F[]30 _[strlit "a";strlit "b";strlit "n"]_ specs_nil _).
intros vs w L;destruct vs as[|a[|b[|n[|? ?]]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[destruct n as[[n]|?|? ?]; [refine(YlVl a b n w _ _ _ _);[intros k H|intros _ _ k H];exact(N.le_trans _ _ _ H(YlVn(w2n n)))| |]| |]| |].
all:unfold guestFn_memeq;repeat first[progress walk|fast_dead_loop];try fast_close_paid.
Qed.
End Qdm3.
Module Qdm4.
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
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN Qrl QnR QjE QcJi Qem Qa8 Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
  Import QcJq Qbx QDN QdL8 QdVR QdXh.
Import list.
Import ListNotations.
Import Qdm3.
Definition quick_table:=YkTE|+ (strlit "memeq",YlVm).
Definition get_price:N:=Eval vm_compute in match Yda(YaI quick_table) (Yh guestFn_htab_get)with Some n=>n|None=>0 end.
Print get_price.
Lemma YlVp F:@Yb1 F YA(Yh guestFn_htab_get)get_price.
Proof.
assert(E:@Ydq F(YaI quick_table)).
{ refine(YkTG F YkTE(strlit "memeq") (Yh guestFn_memeq)YlVm(YkTI F)_ YlVo);vm_compute;reflexivity. }
refine(YdY _ E _ _ _);vm_cast_no_check(eq_refl(Some get_price)).
Qed.
Definition YlVq:=priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Y0l(w2n n)|_=>0 end) (fun _ _=>True).
Lemma YlVr F f n:YaI YkTE f=Some n ->@spec_ok F f(Ye4 n).
Proof.
intros L ps body sh D;refine(Yt8 F _ _ _ _ _ D _ _ _ _ D);exact(@YkTI F _ _ _ _ _ D L).
Qed.
Definition YlVs:specs:=[(strlit "memeq",YlVq);(strlit "nodedb_lookup",Ye4 1255862677235)].
Lemma YlVt F:@Yb1 F YA(Yh guestFn_ws_get_code)1255862680235.
Proof.
refine(Ypa F YlVs 30 _[strlit "code_hash"]_ _ _).
{ apply specs_cons;[exact(YhwU F)|apply specs_cons;[apply YlVr;vm_compute;reflexivity|apply specs_nil]]. }
intros vs w L;destruct vs as[|a[|? ?]];try discriminate L;clear L.
unfold guestFn_ws_get_code,YlVs,Ye4,YlVq;open_step;walk.
all:repeat match goal with|- context[EL ?i ?xs] =>destruct(EL i xs)as[[?]|?|? ?]eqn:?;walk end.
all:unfold after in*;change(w2n(n2w(a:=64)32))with 32 in*;change(Y0l 32)with 1820 in*;lia.
Qed.
Definition YlVu:specs:=[(strlit "memeq",YlVq);(strlit "htab_get",Ye4 get_price); (strlit "sk_make",Ye4 1700);(strlit "htab_set",Ye4 YJ9); (strlit "ws_get_code",Ye4 1255862680235)].
Definition code_price:N:=Eval vm_compute in 15000+2*get_price+YJ9+1255862680235.
Print code_price.
Lemma code_budget F:@Yb1 F YA(Yh guestFn_get_code)code_price.
Proof.
refine(Ypa F YlVu 35 _[strlit "code_hash";strlit "addr"]_ _ _).
{ apply specs_cons;[exact(YhwU F)|apply specs_cons;[eapply(Yt8 F _ _ _ _ _);[vm_compute;reflexivity|exact(YlVp F)]|]].
apply specs_cons;[eapply(Yt8 F _ _ _ _ _);[vm_compute;reflexivity|exact(key_budget F)]|].
apply specs_cons;[exact(Yt8 F _ _ _ _ _ set_declared(YWs F))|].
apply specs_cons;[eapply(Yt8 F _ _ _ _ _);[vm_compute;reflexivity|exact(YlVt F)]|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_get_code,YlVu,Ye4,YlVq;open_step;walk.
all:repeat match goal with|- context[EL ?i ?xs] =>destruct(EL i xs)as[[?]|?|? ?]eqn:?;walk end.
all:change code_price with(15000+2*get_price+YJ9+1255862680235)in*;unfold after in*;change(w2n(n2w(a:=64)32))with 32 in*;change(Y0l 32)with 1820 in*;change YJ9 with 6349299548827 in*;lia.
Qed.
End Qdm4.
Module Qdm5.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3.
Import Qk7 QxB QrN Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->YoB p ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->(k<=75 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=30+20*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Ye2(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;[lia|assumption]].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YoB p ->YAo len h b ->(f=n2w 0 \/0<w2n h) ->(k<=75 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|first[left;reflexivity|right;numbers;lia]|].
all:first[left;lia|right;split;[numbers;lia|rewrite ?(proj1 WORD_ADD_0)in*;assumption]].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
End Reads.
End Qdm5.
Module Qdm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa0N.
Import panSem panProps.
Import Qqb QT QN.
Import QaC QQ Qa0N Qbn Qao Qay QbM Qa8.
Import QtK Qa0P Qa0Q.
Import list.
Import Qds Qg3 QrN Q8A.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import extra.
Import Qdm5 Qbx Qk7.
Lemma completed_read {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YA(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YA body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YA q(set_var name val(set_locals(locals s)mid))=Some j/\ t=YcX s final name/\ k=YA(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as -> <-.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(Yaz YA q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma header_meter {F} (s u:state 64 F) (p len:word 64)pc ls sh h b f k:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(YQG h b f)),u) ->source_work YA pc(set_locals ls(dec_clock s))=Some k ->YoB p/\ (k<=75 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)).
Proof.
intros M L E W;unfold lookup_code in L;rewrite Qdm5.header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
assert(Keep:forall(x y z:word 64)j, (j<=75 \/ (2<=w2n x/\ YoB(p+n2w 1)%w)) ->YQG x y z=YQG h b f ->j<=75 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)).
{ intros x y z j D Eq;injection Eq as ->_ _;exact D. }
destruct(Qdm5.header_ok F _ _ _ Qdm5.header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun v _ j=>YoB p/\ (v=YQG h b f ->j<=75 \/ (2<=w2n h/\ YoB(p+n2w 1)%w)))M(YB4 F _)eq_refl eq_refl(conj(fun _ _=>I) (fun x y z _ _ _ B _ _ D=>conj B(Keep x y z _ D)))_ _ k E ltac:(discriminate)W)as(w&_&B&D);exact(conj B(D eq_refl)).
Qed.
Definition suffix:=Dec(strlit "payload")One Ya8q(Dec(strlit "after")One Ya8r Ya8a).
Lemma suffix_price F:@Yb1 F YA suffix 145.
Proof.
assert(Q:exists n,Yda(YaI(affine_prices 0))suffix=Some n/\ n<=145)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros s r t k M E G W;exact(N.le_trans _ _ _(YdY _(YSt 0)_ _ Q s r t k M E G W)A).
Qed.
End Qdm6.
Module Qdm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QxB Qa0N Qa0K QU QA8 Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qqb QU QT QN.
Import QaO QaC QA8 QQ Qa0O Qa0N QxB Qa0F Qdb Qaj Qbn Qao Qay QbM Qa8 Qa0K.
Import QtK Qa0H Qa0P Qa0Q Qa0R QeL Qlw QbT.
Import list.
Import Qds QrN Q8A.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qdm6.
  Definition walk_rank base limit pos(ends:list(word 64)):=138+299*YiW(w2n base) (YkF base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Yq2 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YoB pos ->YkF base pos<x ->x<=limit ->1+YiW(w2n base)x limit<=YiW(w2n base) (YkF base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNs base(pos-base)%w B)as S0;fold(YkF base pos)in S0.
pose proof(YkNr(w2n base) (YkF base pos) (YkF base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n base)x limit(YkF base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya75,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya77 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Yq2;subst t.
assert(Hfloor:Ya78 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Yq2 s base limit pos finish top floor ends ->pos=finish ->evaluate(Y9G,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3u _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Yq2;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Yq2 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YQG h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YAo(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8a,s)=(None,t) ->exists pos' finish' top' floor' ends',Yq2 t base limit pos' finish' top' floor' ends' /\ YkF base pos+w2n h<=YkF base pos' /\ YkF base pos<YkF base pos' /\ YkF base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5e _ _ _ _ _ _ _ stack)as U.
destruct(Ya5g _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5d _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8a)in E;cbn[Ya8a evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y4T,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMR _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YAo in fit;repeat split;lia].
unfold Yq2,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y4T,s)=(None,t))in E.
destruct(Ya8Z s t base limit pos finish top floor ends _ _ M ltac:(unfold Yq2;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YAo in fit;destruct tagged as[T|T];[contradiction|];repeat split;lia.
Qed.
Lemma read_two base pos limit x:YoB pos ->YoB(pos+n2w 1)%w ->YkF base pos+2<=x ->x<=limit ->x<wrap ->2+YiW(w2n base)x limit<=YiW(w2n base) (YkF base pos)limit.
Proof.
intros P Q L U R.
assert(E:YkF base(pos+n2w 1)%w=YkF base pos+1).
{ unfold YkF in*;replace(pos+n2w 1-base)%w with((pos-base)+n2w 1)%w by stack_removeProof.wring.
apply YMP;lia. }
pose proof(read_moves base pos limit(YkF base(pos+n2w 1)%w)P ltac:(lia)ltac:(lia)).
pose proof(read_moves base(pos+n2w 1)%w limit x Q ltac:(lia)U);lia.
Qed.
Theorem consume_walks {F} (s t:state 64 F)k base limit pos finish top floor ends:mapped s ->Yq2 s base limit pos finish top floor ends ->evaluate(Ya8p,s)=(None,t) ->source_work YA Ya8p s=Some k ->k<=429 ->exists n,n+k+8<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E K Max;rewrite Ya8s in E,K.
destruct(completed_read _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&ret&z&u&i&j&Args&Look&B&W&U&T& -> &Eq).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8P _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
destruct(header_meter s z pos(finish-pos)%w _ _ _ _ _ _ _ M Look B W)as(Read&Guard).
assert(Tail:j<=145)by(exact(suffix_price F(set_var(strlit "h") (YQG h len flag) (set_locals(locals s)z))_ _ _(YI _ _ _ _ B(M:mapped(set_locals ls(dec_clock s))))U ltac:(discriminate)T)).
change(k=5+i+j)in Eq.
pose proof(Ya8o _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YQG h len flag) (set_locals(locals s)z))in*.
destruct(Yd3 _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8q local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(Yd3 _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8r local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Yq2 s3 base limit pos finish top floor ends).
{ unfold Yq2,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya78 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Header&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split.
{ unfold walk_rank;destruct Guard as[Short|(Long&Second)].
- pose proof(read_moves base pos limit _ Read Moves Room);lia.
- pose proof(read_two base pos limit(YkF base pos')Read Second ltac:(lia)Room(Yi8(pos'-base)%w));lia. }
right.
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7E;[repeat split;discriminate|]);exact post.
Qed.
Import QaP.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdY2.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Yq2 s base limit pos pos top floor ends ->evaluate(snd YnS,s)=(r,t) ->r<>Some TimeOut ->source_work YA(snd YnS)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8v,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8v,YaO in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Y9G,s)=(r,t))in Run.
change(Yix 4(work_layer YA(source_work YA)Y9G s)=Some k)in W.
rewrite<-YaO in W.
destruct(Yaz YA Y9G s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Yda((fun _=>None))Y9G=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YdY(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb1 F YA(snd YnS)433 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YnS) (snd YnS),s)=(r,t) ->r<>Some TimeOut ->source_work YA(While(fst YnS) (snd YnS))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YA(fst YnS) (snd YnS) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YA(While(fst YnS) (snd YnS)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya8y in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YoB pos))as[In|Bad].
+assert(L:YkF base pos<YkF base finish).
{ assert(N:YkF base pos<>YkF base finish).
{ unfold YkF;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5e _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8u(snd YnS)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Yq2(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8v,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*rewrite Ya8v,YaO in H;cbn[work_layer eval local_word]in H.
rewrite P,End in H;cbn[ValWord word_cmp]in H;rewrite Z in H.
change(Yix 4(work_layer YA(source_work YA)Ya8p cur)=Some h)in H.
rewrite<-YaO in H.
destruct(Yaz YA Ya8p cur)as[j J].
rewrite J in H;change(Some(4+j)=Some h)in H;assert(Pay:h=4+j)by congruence.
destruct(consume_walks cur u j base limit pos finish top floor ends Mc Rd B J ltac:(lia))as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(138+299*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb1 F YA(snd YnS)433 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybq s(Yh guestFn__rlp_validate_items_body) (walk_cost 433(YiW(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9P in E,W.
unfold walk_cost;set(size:=YiW(w2n p0)0(w2n len0)).
replace(17+(138+299*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(138+299*size))))))by(change(2+(2+(4+(2+(7+(138+299*size)))))=17+(138+299*size));lia).
eapply Ypt;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Ypt _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YB5 _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ypt _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YkF base(base+len)%w).
assert(off:YkF base base=0)by(unfold YkF;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Yq2,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaO in Work;cbn[work_layer]in Work.
set(loop:=While(fst YnS) (snd YnS))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(Yaz YA loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=138+299*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,YkF;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaO in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(138+299*size)) ||change(1+(q+2)<=7+(138+299*size));nia.
Qed.
End Qdm7.
Module Qdm8.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
Import Qk7 QxB Qo4 QnS Qbx Qa8 Qlw QrN QdIx Q8A.
Import IRBackCapDecoderItems(Y6E).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdXz Qdm7 QdY4.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybq:=(@QbT.Ybq F).
Definition validate_steps size:N:=202+299*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybq s(Yh guestFn_rlp_validate_items) (validate_steps(YiW(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YiW(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybq _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybq s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YA(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YA c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YdY(YaI Y39)Y8B(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGO p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YdY(YaI Y39)Y8B(YaKf(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YdY(YaI Y39)Y8B _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YA in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhsp.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YB4|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=299.
Definition total_table:specs:=[(strlit "rlp_item_header",Qdm5.header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YiW(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(Qdm5.header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YiW(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YoB p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*YiW(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_two(p len h b:word 64):YAo len h b ->YoB p ->YoB(p+n2w 1)%w ->2<=w2n h ->YiW(w2n(p+h)%w)0(w2n b)+2<=YiW(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Next Pos;pose proof(Yi8 len);pose proof(Yi8 p).
pose proof(Y6E p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkNs p(n2w 1)Next)as Second;change(w2n(n2w 1:word 64))with 1 in Second;change(1+1)with 2 in Second.
pose proof(YkNr(w2n p)1 2(w2n h+w2n b)ltac:(lia)ltac:(lia)).
pose proof(YkNr(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(YUZ(w2n p) (w2n h) (w2n h+w2n b)2(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see;unfold Qdm5.header_spec;see.
all:unfold after,Qdm5.header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YAo _ ?h ?b,In:YoB _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlAi p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YAo _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YoB _,Fit:YAo _ ?h ?b|- _=>pose proof(YkNs p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(YUZ(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:match goal with D:_<=75 \/ (2<=w2n ?h/\ YoB _),Fit:YAo _ _ ?b,In:YoB ?addr|- _=>destruct D as[D|[Long Next]];[|pose proof(item_two addr len h b Fit In Next Long)]end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=319.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YiW(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=YiW(w2n p)0(w2n len) ->k<=count_steps(YiW(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=YiW(w2n p)0(w2n o) /\a<=20+count_rate*YiW(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YoB(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YiW(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ YiW(w2n p)0(w2n o)+1<=YiW(w2n p)0(w2n o+w2n t) /\ YiW(w2n p)0(w2n o)+YiW(w2n(p+o)%w)0(w2n t)<=YiW(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Yi8 len);pose proof(Yi8 p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNs p o B);pose proof(Y6E p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNr(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YUZ(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhwD c(n2w 1))as S1;rewrite Y1J in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye2(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YUZ(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YoB _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YUZ(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Y6E p o(w2n(len-o)%w))as R;pose proof(Yi8 p);pose proof(Yi8 len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNr(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End Qdm8.
Module Qdm9.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx Qa8 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb1 F YA(Yh guestFn_rlp_list_count) (count_steps YgD).
Proof.
refine(Ypa F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YgD in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye2(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydq F(YaI decode_table).
Proof.
apply set_price;[exact(YSt 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Yda(YaI decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb1 F YA(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Yda _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YdY _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YgD,item_cost,decode_cost).
End Qdm9.
Module QdmA.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 Qbx QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition slot_cost:N:=300.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiD2:match YaI(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ye4 room_cost).
Proof.
apply(Yt8 F _ _ _ _ _ alloc_lookup);pose proof YiD2 as Q;destruct(YaI(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YSt 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ye4 room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YgD.
Lemma count_all(p len:word 64)k:k<=count_steps(YiW(w2n p)0(w2n len)) ->k<=count_steps YgD.
Proof. pose proof(YkNq(w2n p) (w2n len) (Yi8 p) (N.lt_le_incl _ _(Yi8 len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price:@Yb1 F YA(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps YgD+400*YgD.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps YgD+400*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdmA.
Module QdmB.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 Qk7 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdmA Qad QcJj.
Lemma slice_cap(p n e:word 64):w2n(Yac p(n*e)%w)<=w2n Yy ->ordinaryDomain p ->w2n n<=YgD ->w2n e=16 ->w2n n*w2n e<=251658240.
Proof.
intros Bound D N E16;destruct(YhwE _ D)as[L U];unfold YgD in N.
unfold YNL,Yct in*.
change(w2n Yy)with 2952790016 in Bound;unfold Yac in Bound;rewrite w2n_align in Bound.
assert(E:w2n(n*e)%w=w2n n*w2n e).
{ rewrite<-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold word_add in Bound;rewrite !w2n_n2w,E in Bound;change(w2n(n2w 7:word 64))with 7 in Bound;change(dimword 64)with 18446744073709551616 in Bound.
rewrite !N.mod_small in Bound by lia;change(2^3)with 8 in Bound;pose proof(N.div_mod(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n*w2n e+7))8 ltac:(discriminate));lia.
Qed.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",priced(fun _=>100)Yhxk);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact(Yhxl F)|exact(slot_ok F)]|]);apply specs_nil. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Definition slices_cost:N:=1000+count_steps YgD+400*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps YgD+400*w2n i.
Theorem slices_price:@Yb1 F YA(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ypa F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:unfold Yhxk in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Items.
End QdmB.
Module QdmC.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbx Qa5X Qsy Qa3I Qa5Y Qa5W Qa8 Qar QT QN QQ Qao Qf0 Q7F Qbn QJ Q7t.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qpk QdXz Qdm8 QdY4 Q8A QrN.
Definition quick_read:=Q7t.capped_prices|+ (strlit "rlp_item",QdmA.item_cost) |+ (strlit "rlp_list_count",count_steps YgD) |+ (strlit "rlp_list_to_slices",QdmB.slices_cost) |+ (strlit "rlp_decode_fully",Qdm9.decode_cost).
Definition capped_prices:=List.fold_left YkO1 YkO2 quick_read.
Lemma capped_prices_sound F:@Ydq F(YaI capped_prices).
Proof.
unfold capped_prices;apply YkO4;unfold quick_read.
refine(YlX _ _ _ _ _ _ _ _(Qdm9.decode_price F)).
refine(YlX _ _ _ _ _ _ _ _(QdmB.slices_price F)).
refine(YlX _ _ _ _ _ _ _ _(Qdm9.count_price F)).
refine(YlX _ _ _ _ _ _(Q7t.capped_prices_sound F)_(QdmA.item_price F)).
all:vm_compute;reflexivity.
Qed.
  Definition decoder_row:N:=Eval vm_compute in match Yda(YaI capped_prices) (snd YhK)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:Yda(YaI capped_prices) (snd YhK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yat5(YaI capped_prices) (Y31(YYJ decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yat5(YaI capped_prices) (Y31(YYJ decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaI YYJ Y31 decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YafX F(strlit "_decode_witness_node") (Y31(YYJ decoder_row))).
{ apply(Yat4 _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@Yat2 F(YYJ decoder_row) (fun s hp fp sp=>Yasx decoder_row s hp fp sp Row)). }
exact(Yaff _ _ _(capped_prices_sound F) (Yafn _ _ _(capped_prices_sound F)Node)YafW _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdmC.
Module QdmD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbn Qao Qa8 Qbx Qcg Qcz.
Import panProps.
Import QbM Q7t QdKm QdmC.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some YkdM.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaI capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=YkdB) ->@Yb1 F YA p 150.
Proof.
intros D.
assert(Q:exists n,Yda(YaI capped_prices)p=Some n/\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n&Q&Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(YdY _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Yb1 F YA leaf_body leaf_cost.
Proof.
refine(YCj _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply YkdN with(p:=nonce_step);[exact YkdK|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply YkdN with(p:=YkdB);[exact YkdL|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QdmD.
Module QdmE.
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
Import Qgr Qao QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ Qzy.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QQ Qao Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ Qbx QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM Qao QT Qds QeC Qm0 Qbx QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QAZ QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QaH Qao.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcz Qcg.
Import QGP QeW QKA QDY QdbT Qdc7.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import Qao QT QQ Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QdcB.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdbT QlM QnC QM3.
Import Qao QbM QT QaP Qf0 QJ Qds Qhc QmY QjS Qfl QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qdgt.
Import Qdh5 QdcQ.
Import QdcP QdcQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QwW QJ QeC Qfo.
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
Import Qgr Qao QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ Qzy.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QQ Qao Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ Qbx QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM Qao QT Qds QeC Qm0 Qbx QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QAZ QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QaH Qao.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcz Qcg.
Import QGP QeW QKA QDY QdbT Qdc7.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import Qao QT QQ Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QdcB.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdbT QlM QnC QM3.
Import Qao QbM QT QaP Qf0 QJ Qds Qhc QmY QjS Qfl QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qdgt.
Import Qdh5 QdcQ.
Import QdcP QdcQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcR Q9R QdcE QdhV.
Import Qdgq IRPreSettled.
  Local Abbreviation acctb:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Import Qkm QJf QJe QnR Qdhl.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition seeds:=(strlit "decode_account_from_leaf",QdmD.leaf_cost)::leaf_given.
Definition cheap_rows:=YBM seeds.
Lemma seeds_hold {F} root(start:state 64 F):List.Forall(YaW root start)seeds.
Proof.
constructor;[|exact(leaf_holds root start)].
refine(YdK _ _ "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(QdmD.account_price(F:=F))));vm_compute;reflexivity.
Qed.
Lemma cheap_env {F} root(start:state 64 F):Yhi root start(YaI cheap_rows).
Proof. exact(YMa root start seeds(seeds_hold root start)). Qed.
Definition fine(p:prog 64)(b:N):bool:=match Yrk cheap_rows p with Some n=>andb(n<=?b)(Qcg.floor_ok p)|None=>false end.
Definition cost_of(p:prog 64):N:=match Yrk cheap_rows p with Some n=>n|None=>0 end.
Definition made_fee:N:=Eval vm_compute in cost_of got_rest.
Section Read.
Context {F:Type}(C:N).
Implicit Types e s u:state 64 F.
Lemma YlVv s p b:fine p b=true ->mapped s ->has_heap s ->Ycl C s p b.
Proof.
intros Q M H.
unfold fine in Q;destruct(Yrk cheap_rows p)as[n|]eqn:E;[|discriminate Q];apply andb_true_iff in Q as(Le&Fl);apply N.leb_le in Le.
refine(YiT C s p n b _ Le);refine(YoA C s p n Fl M H _).
pose proof(YTh p s cheap_rows(cheap_env p s)p n E)as B.
intros r t k Ev Nt W;exact(B s r t k(reached_root _ _)M Ev Nt W).
Qed.
End Read.
Lemma made_bound:fine got_rest made_fee=true.
Proof. vm_compute;reflexivity. Qed.
Lemma made_end {F}(s t:state 64 F)r:mapped s ->evaluate(got_made,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros M E A.
assert(P:QdW1.plain_end r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try discriminate A;try exact Logic.I.
change(Qds.Ydc tag(strlit "EvmErr")=true)in A.
destruct(Qds.Yc8 tag(strlit "EvmErr"))as[->|_];[exfalso|discriminate A].
exact(Qf2.YjH(got_made,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ E ex eq_refl). }
unfold got_made in E.
destruct(QdW1.bind_inv _ _ _ _ _ _ _ _ E P)as(body1&ls&rt&w&x&y&_&_&J&_).
unfold got_rest in J;cbn[Yh guestFn_ws_get_account_optional body]in J.
destruct(QdW1.Yl7u _ _ _ _ _ J)as[(u&_&Ret)|(Call&Nz)].
- rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;repeat match type of Ret with context[match ?d with _=>_ end]=>destruct d end;injection Ret as<- _;try contradiction;eexists;reflexivity.
- exfalso;apply Nz;exact(proj1(QdW1.Yl7s _ _ _ _ _ Call P)).
Qed.
Print made_fee.
Print leaf_fee.
Lemma made_pays {F} C(u:state 64 F)G:mapped u ->has_heap u ->made_fee+G<=C*120 ->pays C no_account u got_made(YA got_made+100)G.
Proof.
intros M H Big;pose proof made_bound as Q.
assert(Zero:Ycl 0 u got_made(YA got_made+(100+(made_fee-0*0)))).
{ refine(Yzn 0 0 u _ _ _ _ _ 100 made_fee M H _ _ _ _).
- intros body ls rt En;exact(QJe.YlBU(strlit "alloc")u _ _ _ rt 100(QnR.YKj F)M En).
- vm_compute;reflexivity.
- intros;lia.
- intros x _ Mx Hx _;exact(YlVv 0 x _ _ Q Mx Hx). }
intros r t k E Nt K A;destruct(made_end u t r M E A)as(v& ->).
destruct(Zero _ _ _ E Nt K A)as(Z&Ht);rewrite !N.mul_0_l in Z.
split;[exact Ht|left].
pose proof(YlS1 u t v M H E)as D.
pose proof(N.mul_le_mono_l _ _ C D)as Mu;rewrite N.mul_add_distr_l in Mu;lia.
Qed.
Section Read2.
Context {F:Type}(C:N).
Implicit Types e s u:state 64 F.
Lemma acct_pays e G:made_fee+G<=C*120 ->mapped e ->has_heap e ->pays C no_account e acctb(300+leaf_fee)G.
Proof.
intros Gn M H;pose proof heads as(P1&P2&_);pose proof smalls as(Q1&_&_&_&Q5&Q6).
rewrite acct_shape in P1;rewrite acct_shape.
refine(pays_more C no_account e _ _ _ _ _(pays_bind C no_account e _ _ _ _ _ leaf_fee(1+(100+120))G M _ _)_(N.le_refl _));[| |lia].
- intros b ls rt En;pose proof leaf_known as(p1&s1&D);pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _(proj1 M)En D)as ->.
refine(YoA C(set_locals ls(dec_clock e))leafb leaf_fee Q5 M H _).
intros r t k Ev Nt W;exact(QdYY.YRQ F(set_locals ls(dec_clock e))r t k M Ev Nt W).
- intros en _ Me He;refine(pays_seq C no_account en _ _ _ _ _(fine_alive C en got_none 100 Q1 Me He)_ _).
+intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V&_);injection V as<-;reflexivity.
+intros u Eu Hu;pose proof(YI _ _ _ _ Eu Me)as Mu;unfold got_made in P2|-*.
refine(pays_more C no_account u _ _ _ _ _(made_pays C u G Mu Hu Gn)_(N.le_refl _));vm_compute;first[reflexivity|discriminate].
Qed.
End Read2.
End QdmE.
Module QdmF.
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
Import Qgr Qao QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QQ Qao Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM Qao QT Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QaH Qao.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcz Qcg.
Import QGP QeW QKA QdbT.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import Qao QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QdcB.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdbT QlM QnC QM3.
Import Qao QbM QT QaP Qf0 QJ Qds Qhc QmY Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qdgt.
Import Qdh5 QdcQ.
Import QdcP QdcQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QwW QJ QeC Qfo.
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
Import Qgr Qao QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QQ Qao Qa7 Qum QbM Qab.
Import Qcz Qds Qfo Qcg QF2 QdbT QpU Qdc2.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM Qao QT Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QaH Qao.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcz Qcg.
Import QGP QeW QKA QdbT.
Import Qdc2 QKB Qt1 Qhc QmY.
Import Base.
Import Qao QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import QdcB.
Import QT3 QUT QWv QWP.
Import QiA.
Import QdbT QlM QnC QM3.
Import Qao QbM QT QaP Qf0 QJ Qds Qhc QmY Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qdgt.
Import Qdh5 QdcQ.
Import QdcP QdcQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcR Q9R QdcE QdhV.
Import IRPreSettled.
  Local Abbreviation acctb:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Import Qkm QJf QJe QnR Qdhl.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Lemma made_end {F}(s t:state 64 F)r:mapped s ->evaluate(got_made,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros M E A.
assert(P:QdW1.plain_end r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try discriminate A;try exact Logic.I.
change(Qds.Ydc tag(strlit "EvmErr")=true)in A.
destruct(Qds.Yc8 tag(strlit "EvmErr"))as[->|_];[exfalso|discriminate A].
exact(Qf2.YjH(got_made,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ E ex eq_refl). }
unfold got_made in E.
destruct(QdW1.bind_inv _ _ _ _ _ _ _ _ E P)as(body1&ls&rt&w&x&y&_&_&J&_).
unfold got_rest in J;cbn[Yh guestFn_ws_get_account_optional body]in J.
destruct(QdW1.Yl7u _ _ _ _ _ J)as[(u&_&Ret)|(Call&Nz)].
- rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;repeat match type of Ret with context[match ?d with _=>_ end]=>destruct d end;injection Ret as<- _;try contradiction;eexists;reflexivity.
- exfalso;apply Nz;exact(proj1(QdW1.Yl7s _ _ _ _ _ Call P)).
Qed.
Print made_fee.
Print leaf_fee.
Lemma made_pays {F} C(u:state 64 F)G:mapped u ->has_heap u ->made_fee+G<=C*120 ->pays C no_account u got_made(YA got_made+100)G.
Proof.
intros M H Big;pose proof smalls as(_&_&_&_&_&Q).
assert(Zero:Ycl 0 u got_made(YA got_made+(100+(made_fee-0*0)))).
{ refine(Yzn 0 0 u _ _ _ _ _ 100 made_fee M H _ _ _ _).
- intros body ls rt En;exact(QJe.YlBU(strlit "alloc")u _ _ _ rt 100(QnR.YKj F)M En).
- vm_compute;reflexivity.
- intros;lia.
- intros x _ Mx Hx _;exact(fine_alive 0 x _ _ Q Mx Hx). }
intros r t k E Nt K A;destruct(made_end u t r M E A)as(v& ->).
destruct(Zero _ _ _ E Nt K A)as(Z&Ht);rewrite !N.mul_0_l in Z.
split;[exact Ht|left].
pose proof(YlS1 u t v M H E)as D.
pose proof(N.mul_le_mono_l _ _ C D)as Mu;rewrite N.mul_add_distr_l in Mu;lia.
Qed.
Section Read2.
Context {F:Type}(C:N).
Implicit Types e s u:state 64 F.
Lemma acct_pays e G:made_fee+G<=C*120 ->mapped e ->has_heap e ->pays C no_account e acctb(300+leaf_fee)G.
Proof.
intros Gn M H;pose proof heads as(P1&P2&_);pose proof smalls as(Q1&_&_&_&Q5&Q6).
rewrite acct_shape in P1;rewrite acct_shape.
refine(pays_more C no_account e _ _ _ _ _(pays_bind C no_account e _ _ _ _ _ leaf_fee(1+(100+120))G M _ _)_(N.le_refl _));[| |lia].
- intros b ls rt En;pose proof leaf_known as(p1&s1&D);pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _(proj1 M)En D)as ->.
refine(YoA C(set_locals ls(dec_clock e))leafb leaf_fee Q5 M H _).
intros r t k Ev Nt W;exact(QdYY.YRQ F(set_locals ls(dec_clock e))r t k M Ev Nt W).
- intros en _ Me He;refine(pays_seq C no_account en _ _ _ _ _(fine_alive C en got_none 100 Q1 Me He)_ _).
+intros v t Ev;destruct(guard_returns en _ _ v t Ev)as(V&_);injection V as<-;reflexivity.
+intros u Eu Hu;pose proof(YI _ _ _ _ Eu Me)as Mu;unfold got_made in P2|-*.
refine(pays_more C no_account u _ _ _ _ _(made_pays C u G Mu Hu Gn)_(N.le_refl _));vm_compute;first[reflexivity|discriminate].
Qed.
End Read2.
End QdmF.
Module QdmG.
Import QdPU QdPu QdgY QdTj.
Import option.
Import FrameIterationWork Qds Qhc QmY Qkw Qvu.
Import QdKr QeC Qfo Q7h QAf.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge.
Import Base.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Qdc QPM QaX QWA.
Import words alignment.
Import SourceSemantics.
Import QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF.
Import finite_map alist.
Import Qqh Qa9 QaQ QvP Qh5 QyK QbF QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QaT Qat Q3Y Q3l QdIm QBf QdIw Q7s QcJ Qhv.
Import Basic Ast HostMemory.
Import Qso Qwq QPV.
Import panSem panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPw Qfl IRBackCapBuilderShift Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QdXK IRPreSettled QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QiA.
Import QdVc Qdha QdhZ Q83.
Import ProtectedGlobal.
Import QdVc QAf.
Import IRPreSettled Qdhb.
Local Opaque panSem.evaluate.
Import ListNotations.
Import QJ QnC Qdhc.
Import Qdhd QdVb QlQ QyD.
Import QdVU Qdhe Qhf.
Import Qdho Qdi6.
Import Qdly QdjG Qdlx QdjH QrN.
  Local Abbreviation YfO:=(Yh guestFn_idx_start_account).
Local Abbreviation YzE:=(Yh guestFn_get_pre_tx_account).
Local Abbreviation record_body:=(Yh guestFn_record_pre_state_read).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition acct_short:YbJ:=(strlit "ws_get_account_optional",([top],300+Qdhl.leaf_fee)).
Definition destroy_short:YbJ:=(strlit "destroy_storage",([top],8000000000000)).
Definition get_plan:list(mlstring*list rng):=[(strlit "record_pre_state_read",[top]);(strlit "get_pre_state_account_optional",[top]);(strlit "get_account_optional",[top])].
Definition set_plan:list(mlstring*list rng):=[(strlit "jset",[top;top;top]);(strlit "set_account",[top;top]);(strlit "destroy_account",[top]);(strlit "modify_state_commit",[top;top])].
Definition narrowed f args:=if decide(f=strlit "htab_get")then Some(Qdm4.get_price,top)else match sharp_row f args with Some o=>Some o|None=>op_rows[]f args end.
Lemma narrowed_hold {F} root(start:state 64 F)f args out:narrowed f args=Some out ->YtU root start f args out.
Proof.
unfold narrowed;destruct(decide(f=strlit "htab_get"))as[->|_].
{ intros[= <-]ps body sh D s vs _ M _ _ _ r t k E Nt W.
assert(Fn:QdbT.body_of(FLOOKUP Yi(strlit "htab_get"))=Yh guestFn_htab_get)by(vm_compute;reflexivity).
assert(B:body=Yh guestFn_htab_get)by exact(eq_trans(f_equal QdbT.body_of(eq_sym D))Fn). subst body.
split;[exact(Qdm4.YlVp _ s r t k M E Nt W)|intros v _;apply QdjH.top_all]. }
destruct(sharp_row f args)as[o|]eqn:V.
- intros[= <-];exact(QdjH.sharp_rows root start f args o V).
- exact(op_rows_hold root start[](List.Forall_nil _)f args out).
Qed.
Definition get_rate:N:=690000000000.
Definition get_table:=fold_live get_rate narrowed op_loops[]200 get_plan[acct_short;YlT4].
Definition set_table:=fold_live Yz0 narrowed op_loops[]200 set_plan[destroy_short;YlT4].
Definition get_short:=lwalk get_rate narrowed op_loops[]get_table 200[] (Yh guestFn_get_account).
Definition set_short:=lwalk Yz0 narrowed op_loops[]set_table 200[]Qdm2.YlVW.
Local Abbreviation creditb:=(Yh guestFn_create_ether).
Definition get_fee:=Eval vm_compute in match get_short with Some n=>n|None=>0 end.
Definition set_fee:=Eval vm_compute in match set_short with Some n=>n|None=>0 end.
Print get_fee. Print set_fee.
Lemma get_ok:get_short=Some get_fee. Proof. vm_compute;reflexivity. Qed.
Lemma set_ok:set_short=Some set_fee. Proof. vm_compute;reflexivity. Qed.
Lemma get_paid {F} root(start s:state 64 F):reached root start(Yh guestFn_get_account)s ->mapped s ->has_heap s ->Ycl get_rate s(Yh guestFn_get_account)get_fee.
Proof.
intros R M H.
assert(World:Ybs get_rate root start acct_short).
{ intros ps p sh Lookup e vs Re Me He _ _ _.
change(fst acct_short)with(strlit "ws_get_account_optional")in Lookup.
rewrite Qdhl.acct_known in Lookup;injection Lookup as<- <- <-.
exact(QdhV.pays_done get_rate Qdhl.no_account e _ _ 0(QdmE.acct_pays get_rate e 0 ltac:(vm_compute;discriminate)Me He)). }
pose proof(narrowed_hold root start)as Good.
assert(Rs:List.Forall(Ybs get_rate root start)get_table).
{ unfold get_table;apply fold_live_ok;[exact Good|apply op_loops_hold|constructor|constructor;[exact World|constructor;[exact(YlT7 get_rate root start ltac:(vm_compute;discriminate))|constructor]]]. }
exact(lwalk_ok get_rate _ _ _ _ root start Good(op_loops_hold _ _)(List.Forall_nil _)Rs 200 _[]get_fee s get_ok R M H(knows_none _ s)).
Qed.
End QdmG.
Module QdmH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qa0X Qf0 Qao Qay Qcg Qcz.
Import panProps.
Import QaX5 Qa0X QaWd Q53 QAr QT QdH Qg2.
Import Qc0 QbM.
Section Returned.
Context {F:Type}.
Variable C:N.
Definition returned_at(s:state 64 F) (p:prog 64)n:Prop:=forall v t k,evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YA p s=Some k ->k+C*room t<=n+C*room s.
Lemma YlVw s key sh e q n:(forall v,eval s e=Some v ->returned_at(set_var key v s)q n) ->returned_at s(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros P v t k E W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s e)as[a|]eqn:A;[|discriminate E];destruct(bool_decide _);[|discriminate E].
change(set_locals(locals s|+ (key,a))s)with(set_var key a s)in*.
rewrite<-YaO in W.
destruct(evaluate(q,set_var key a s))as[r u]eqn:B;injection E as -> <-.
destruct(Yaz YA q(set_var key a s))as[j J];rewrite J in W;injection W as<-.
pose proof(P a eq_refl _ _ _ B J)as L.
change(room(set_var key a s))with(room s)in L.
change(YA(Dec key sh e q)+j+C*room u<=YA(Dec key sh e q)+n+C*room s);lia.
Qed.
Lemma YlVx s e n: (forall t k,evaluate(witness_scan,s)=(None,t) ->source_work YA witness_scan s=Some k ->k+C*room t<=n+C*room s) ->returned_at s(Seq witness_scan(panLang.Return e)) (1+(n+YA(panLang.Return e:prog 64))).
Proof.
intros Ps v t k E W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(witness_scan,s))as[[z|]u]eqn:L.
{ injection E as -> <-. exfalso;exact(Qc0.no_return_sound(witness_scan,s)ltac:(vm_compute;reflexivity)_ _ L v eq_refl). }
rewrite<-YaO in W.
destruct(Yaz YA witness_scan s)as[j J];rewrite J in W.
pose proof(Ps u _ eq_refl J).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[w|];[destruct(_<=?_)|];try discriminate E.
injection E as _<-;injection W as<-.
change(1+(j+(YA(panLang.Return e:prog 64)+0))+C*room u<=1+(n+YA(panLang.Return e:prog 64))+C*room s);lia.
Qed.
End Returned.
End QdmH.
Module QdmI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q5o Q53.
Import Ast.
Import Parameters.
Import Qa0z QbC Qa1C Qa1H Qa1D QgX Q7F Qa18 Qf0 Qa1I QdXv QdXs Qdfs.
  Definition YlVy bytes fs mode:=3*bytes+stack_due fs+pending mode+1.
Definition YlVz {F} (fs:list witness_frame)mode(t:state 64 F) :=match mode,fs with 0,[]=>1|_,_=>Qdfs.charge mode t end.
Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=3*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Yro s hp fp sp root fs mode/\ rank=YlVy(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Yro s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+Qdfs.charge 0 t<=YlVy(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFq s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHo s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(YlVy(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold YlVy;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 67.
assert(Z:Qdfs.charge 0 t=1)by(unfold Qdfs.charge;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(Qdfs.charge_zero t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHk in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Yro s hp fp sp root fs mode ->evaluate(snd YhK,s)=(None,t) ->exists rank,rank+YlVz fs mode t<=YlVy(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHD s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(YlVy(residual next) (f::fs)mode);split;[unfold Yph in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold YlVy,residual;change(YlVz(f::fs)2 t)with 15;change(pending 2)with 67;try change(pending 1)with 52;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaA7 s Md Top)in Run.
destruct(Yc5 _ _ _ _ Run)as(w& [= <-] & ->).
exists(3*residual hp);split;[unfold YlVy;cbn[YlVz];lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaFy s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHe s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(YlVy(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold YlVy,residual;cbn[stack_due frame_due];unfold YlVz;match goal with|- context[Qdfs.charge 0 ?u]=>pose proof(Qdfs.charge_zero u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
exists(YlVy(residual next)fs' mode);split;[unfold tally in Rank;unfold YlVy;change(YlVz fs 1 t)with 52;lia|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yro;repeat first[assumption|split].
Qed.
Import QdXy Qay Qao QbM.
Lemma Yaxj {F}(s t:state 64 F)j:Ya s YeL(n2w 0) ->Ya s YbB(n2w 0) ->evaluate(snd YhK,s)=(None,t) ->source_work YA(snd YhK)s=Some j ->j<=100.
Proof.
intros S T E W.
destruct(YlAg s t 1 YRu other j S ltac:(discriminate)E W)as[k[A[B ->]]].
destruct(YlAg s t 2 get2 get0 k S ltac:(discriminate)A B)as[h[L[R ->]]].
rewrite YaO in R.
unfold get0,other in R;cbn[snd YhK Yh guestFn__decode_witness_node_body body work_layer]in R.
rewrite(branch_guard _ _ _ _ T)in R.
change(Some 6=Some h)in R;injection R as<-;vm_compute;discriminate.
Qed.
End QdmI.
Module QdmJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Q7F QaZ Qf0.
Import Qa1I Qay QbM QaP Qao Qcz Qcg.
Lemma YlW0 {F} p:no_loop_control p=true ->forall(s t:state 64 F),evaluate(p,s) <> (Some panSem.Break,t).
Proof.
induction p;intros C st t E;try discriminate C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct(eval st e)as[v|]; [|discriminate E]. destruct(bool_decide _); [|discriminate E].
destruct(evaluate(p,_))as[[r|]u]eqn:Q; [|discriminate E]. injection E as ->_. exact(IHp C _ _ Q).
- destruct(eval st e)as[v'|]; [destruct(is_valid_value _ _ _ _)|];discriminate E.
- apply Bool.andb_true_iff in C as[P Q]. destruct(evaluate(p1,st))as[[r|]u]eqn:L.
+injection E as -> ->. exact(IHp1 P _ _ L).
+exact(IHp2 Q _ _ E).
- apply Bool.andb_true_iff in C as[P Q]. destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _); [exact(IHp1 P _ _ E)|exact(IHp2 Q _ _ E)].
- destruct o as[[[dest|][handler|]]|];try discriminate C.
destruct(extra.OPT_MMAP _ _)as[vs|]; [|discriminate E].
destruct(lookup_code _ _ _)as[[q[ls sh]]|]; [|discriminate E].
destruct(clock st=? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,_))as[[r|]u];try discriminate E;destruct r;try discriminate E.
destruct(negb _);discriminate E.
Qed.
Lemma YlW1 {F} p:body_without_continue p=true ->forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;cbn[body_without_continue];intros Good st t E;try solve[apply Bool.orb_true_iff in Good as[A|A];[exact(YlW0 _ A _ _ E)|exact(YaBZ _ A _ _ _ E)]].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[o u]eqn:L;injection E as ->_;exact(IHp Good _ _ L).
- apply Bool.andb_true_iff in Good as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:L;[injection E as -> ->;exact(IHp1 A _ _ L)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in Good as[A B];destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u];[destruct r|];try discriminate E;destruct(_&&_)%bool;[|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:B;injection E as ->_;exact(IHp Good _ _ B).
Qed.
Lemma YlW2 {F} (s t:state 64 F) :evaluate(snd YhK,s)<>(Some panSem.Break,t).
Proof. apply YlW1;vm_compute;reflexivity. Qed.
Theorem YlW3 {F} C g body(NB:forall(s t:state 64 F),evaluate(body,s)<>(Some panSem.Break,t)) (NC:forall(s t:state 64 F),evaluate(body,s)<>(Some panSem.Continue,t)) (inv:state 64 F ->N ->Prop) (bound:forall s n,inv s n ->C*room s<=n) (step:forall s n v u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(None,u) ->forall j,source_work YA body(dec_clock s)=Some j ->exists m,m<n/\ inv u m/\ YA(While g body)+j+m<=n) :forall n s t,inv s n ->evaluate((While g body),s)=(None,t) ->forall k,source_work YA(While g body)s=Some k ->k+C*room t<=YA(While g body)+n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s t I E k W;pose proof(bound s n I)as B0.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection E as<-;injection W as<-;lia|].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck].
cbn[negb andb]in W.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:B.
{ destruct res;try discriminate E;exfalso;first[exact(NB _ _ B)|exact(NC _ _ B)]. }
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(step _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B _ J)as(m&smaller&Next&Paid).
rewrite<-YaO,J in W;cbn[Ykh]in W.
destruct(Yaz YA(While g body)u)as[h H].
pose proof(IH _ smaller u _ Next E _ H).
rewrite H in W;injection W as<-;lia.
Qed.
End QdmJ.
Module QdmK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X Qf0 Qa1I Qbn Qao Qay QdKg QdKf Qcg Qcz QdXy.
Import Qdfs QdmI QdmJ Q7t QdYA QbM.
Definition exit_due(mode:N):N:=if mode=? 1 then 420 else 130.
Import QaX5 QaWb Qdfa Qdfy.
Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:YcoD s db arr end_db n lo hi fp ->YcoD(dec_clock s)db arr end_db n lo hi fp.
Proof.
intros(hp&sp&top&frames&mode&kinds&live&Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(Ycmt s(dec_clock s)hp hp lo hi kinds live kinds live top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Import Qdfs QdmI QdmJ.
Lemma scan_floor:floor_ok(snd YhK)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb1 F YA(snd YhK)price.
Hypothesis Fits:price<=41900000000000/\ 300000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+3)/3.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Ytr s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold YlVy,residual;nia.
Qed.
Definition assembled(s:state 64 F):Prop:=Ya s go_key(n2w 0) \/exists db arr last count lo hi fp,YcoD s db arr last count lo hi fp/\ sourceBase<=lo.
Lemma funded_cost s n t k:funded_inv s n ->assembled s ->evaluate(witness_scan,s)=(None,t) ->source_work YA witness_scan s=Some k ->k+C*room t<=YA witness_scan+n.
Proof.
intros Start Valid E W.
refine(YlW3 C _ _ YlW2 YaHq(fun z m=>funded_inv z m/\ assembled z) (fun z m A=>bank_room z m(proj1 A))_ n s t(conj Start Valid)E _ W).
intros z m v u I Guard NZ Clock Body j J.
assert(Good:(@None(panSem.result 64))<>Some TimeOut)by discriminate.
set(res:=@None(panSem.result 64)).
destruct I as(I&State).
destruct State as[Off|(db&arr&last&count&lo&hi&frame&Build&Low)].
{ change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Off in Guard;injection Guard as<-;contradiction. }
pose proof(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)as Head.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YdS _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YA witness_scan<=100000000000*exit_due mode).
{ assert(S:YA witness_scan<=100)by(vm_compute;discriminate).
unfold exit_due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(QdYJ.other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YA witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YA witness_scan<=100000000000*YlVz frames mode u).
{ unfold exit_due in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode;change(YlVz frames 1 u)with 52.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlOa _ _ _ _ _ _ _(dec_clock z)u j Head Low Md Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z.
2:{ destruct Config as(Map&_&_&_&Md&_&_&Kind).
apply N.eqb_neq in One;apply N.eqb_neq in Z.
assert(Two:mode=2)by(destruct Kind as[(-> &_)|[(-> &_)| ->]];lia).
subst mode;change(YlVz frames 2 u)with 15.
pose proof(YlPT _ _ _ _ _ _ _(dec_clock z)u j Head Low Md Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
apply N.eqb_eq in Z;subst mode.
destruct frames as[|f fs].
{ destruct Config as(_&_&_&Top&Md&Ch&_).
change(root=n2w 0)in Ch;subst root.
pose proof(Yaxj(dec_clock z)u j Md Top Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate).
change(YlVz[]0 u)with 1;lia. }
change(YlVz(f::fs)0 u)with(if bool_decide(Ya u YeL(n2w 2))then 1 else 130).
destruct(bool_decide(Ya u YeL(n2w 2)))eqn:U;[|exact Bill].
apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlAh(dec_clock z)u j Md U Map Body J).
assert(Small:YA witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YA witness_scan)<=bank(YlVy(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+3))3 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(YlVz frames mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[split;[exact(proj2(Room eq_refl))|exists d;auto]|].
destruct(YcoF _ _ _ _ _ _ _ _ _ Head Body)as[More|Done].
-- right;exists db,arr,last,count,lo,hi,frame;auto.
-- destruct Done as(_&_&_&_&_&_&_&_&_&Off&_);left;exact Off.
*lia.
Qed.
End Funding.
End QdmK.
Module QdmL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qar Qad QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QgX Q7F Qa0X QaZ Qf0 Qa1I Qbn Qao Qa8 QdKg QdKf Qcg Qcz.
Import panProps.
Import QaX5 Qa0X Qa1I Q7F QaWd Qar Qad Q53 QgX QaWu QaVs QAr QT QU QQ QdH QaZ Qg2 QdYL Qdfs QdmI QdmK QdmH.
Definition witness_rate:N:=300000000000.
Definition body_allowance C:=YA witness_scan+19*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp db arr input size n lo hi:YoM s db arr n lo hi ->w2n arr+16*n<=w2n hp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->sourceBase<=lo ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->returned_at C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Db Extent DB P0 N0 Base Low High Cap Big M H P O.
assert(Paid:@Yb1 F YA(snd YhK)decoder_row)by exact(YdY _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=41900000000000/\ 300000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,returned_at C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->returned_at C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E W;pose proof(Q r t k E W);lia. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply YlVw;intros top[= <-];eapply YlVw;intros result[= <-];eapply YlVw;intros curp Pval;eapply YlVw;intros curn Nval;eapply YlVw;intros mode[= <-];eapply YlVw;intros slot[= <-];eapply YlVw;intros go[= <-].
cbn[eval set_var set_locals locals]in Pval,Nval.
rewrite !FLOOKUP_UPDATE,P0 in Pval;injection Pval as<-.
rewrite !FLOOKUP_UPDATE,N0 in Nval;injection Nval as<-.
eapply YlVx with(n:=body_allowance C).
match goal with|- context[evaluate(witness_scan,?st)]=>set(entry:=st)end.
assert(T:Ya entry YbB(n2w 0)).
{ unfold entry,Ya,YbB;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:Ya entry YeL(n2w 1)).
{ unfold entry,Ya,YeL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:YcoD entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact P.
- exact O.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+split;[intros node[]|intros a b[]].
+split;[intros node[]|intros node off[]].
- exact Logic.I.
- exact Logic.I.
- apply(Ycno s entry db arr n lo hi hp(Ycnm s db arr n lo hi hp Db(proj1 P)Extent));reflexivity.
- intros node[].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
assert(Rank:funded entry(YlVy(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yro;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbB(n2w 0) /\ Ya entry YeL(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros t k E W.
assert(I:funded_inv C entry(bank C(YlVy(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
assert(Init:assembled entry)by(right;exists db,arr,hp,n,lo,hi,fp;auto).
pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ I Init E W)as L.
change(room entry)with(room s).
rewrite(Ytr s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,YlVy,residual in L;cbn[stack_due]in L;change(pending 1)with 52 in L;nia.
- repeat match goal with|- context[YA ?p] =>let x:=eval vm_compute in(YA p)in change(YA p)with x end;lia.
Qed.
End QdmL.
Module QdmM.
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
Import Qf0 Qcg.
Import panProps.
Import QbM Q7t Qdfd QdmH QdmL.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ QY Qcc Qar Qcg QdYM Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QJ QdmL.
  Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>forall root st,reached QG.entry_call(set_clock k s0)root st ->Y9Q root st ->forall u,reached root st funded_body u ->mapped u ->has_heap u ->returned_at C u funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros root st Root Scope u Loc Mu H;pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site;set(start:=set_clock k s0)in*.
assert(A:YZ u).
{ refine(Yld scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
destruct(Scope u Loc h(proj1 Ptr) (proj1(proj2 O)))as(db&arr&p0&size&n&lo&hi&Db&Fit&DB&P0&N0&Base&Low&High&Cap).
exact(witness_funded C u h fp sp db arr p0 size n lo hi Db Fit DB P0 N0 Base Low High Cap Big Mu H Ptr O).
Qed.
End QdmM.
Module QdmN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qao Qay Qcg.
Import panProps.
Import QaX5 QaWd Q53 QAr QT QdH Qg2.
Import Qc0 QbM.
Import extra.
Lemma grade_sum g n k:Yix g(Some n)=Some k ->k=g+n.
Proof. intros[= <-];reflexivity. Qed.
Definition YlW4(tag:mlstring) :prog 64:=Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")]) (panLang.Raise tag(Var Local(strlit "e"))).
Definition YlW5 tag dst f args:=panLang.Call(Some(Some(Local,dst),Some(tag,(strlit "e",YlW4 tag))))f args:prog 64.
Lemma thrown {F} tag(s t:state 64 F):evaluate(YlW4 tag,s)<>(None,t).
Proof.
unfold YlW4;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,_))as[[r|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body];intro E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Lemma YlW6 {F}tag dst f args tail(s t:state 64 F)out k:code s=Yi ->evaluate(Seq(YlW5 tag dst f args)tail,s)=(Some(panSem.Return out),t) ->source_work YA(Seq(YlW5 tag dst f args)tail)s=Some k ->exists vs pc ls rt v z j h,0<clock s/\extra.OPT_MMAP(eval s)args=Some vs/\lookup_code Yi f vs=Some(pc,(ls,rt)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\source_work YA pc(set_locals ls(dec_clock s))=Some j/\ evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t) /\ source_work YA tail(set_var dst v(set_locals(locals s)z))=Some h/\k=1+(YA(YlW5 tag dst f args)+j+h).
Proof.
intros C E W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YlW5 tag dst f args,s))as[r u]eqn:Q;rewrite<-!YaO in W.
destruct(Yaz YA(YlW5 tag dst f args)s)as[a A];rewrite A in W.
unfold YlW5 in Q,A;rewrite evaluate_eqn in Q;cbn[evaluate_body]in Q.
rewrite YaO in A;cbn[work_layer]in A;unfold YgK in A.
match type of A with Yix ?g _=_=>change g with(YA(YlW5 tag dst f args))in A end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Q as<- <-;discriminate E].
rewrite C in Q,A;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection Q as<- <-;discriminate E].
destruct(clock s=?0)eqn:Clk;[injection Q as<- <-;discriminate E|];rewrite ?fix_clock_evaluate in Q.
destruct(evaluate(pc,_))as[res z]eqn:R;rewrite<-?YaO in A.
destruct(Yaz YA pc(set_locals ls(dec_clock s)))as[j J];rewrite J in A.
destruct res as[[ | | | |v|tg v|ff]|];try solve[injection Q as<- <-;discriminate E].
- destruct(negb _);[injection Q as<- <-;discriminate E|];destruct(is_valid_value _ _ _ _);[|injection Q as<- <-;discriminate E].
injection Q as<- <-;match type of W with context[source_work YA tail ?x]=>destruct(Yaz YA tail x)as[h H];rewrite H in W end.
exists vs,pc,ls,rt,v,z,j,h;split;[apply N.eqb_neq in Clk;lia|];split;[reflexivity|split;[exact L|split;[exact R|split;[exact J|split;[exact E|split;[exact H|]]]]]].
apply(grade_sum _(j+0))in A;apply(grade_sum 1(a+h))in W;rewrite W,A;lia.
- exfalso;destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try solve[injection Q as<- <-;discriminate E].
destruct(_&&_)%bool;[|injection Q as<- <-;discriminate E].
destruct r as[r|].
+injection E as ->_;exact(Qc0.no_return_sound(YlW4 tag,_)eq_refl _ _ Q out eq_refl).
+exact(thrown tag _ _ Q).
Qed.
End QdmN.
Module QdmO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qbn Qao Qay Qcg Qcz.
Import panProps.
Import QaX5 QaWd Q53 QAr QT QQ QdH Qg2.
Import QbM.
Import QdmH QdmN QJ.
Section Wrappers.
Context {F:Type}.
Variable C:N.
Variable B:prog 64.
Variable e:state 64 F.
Definition priced_return p n:=forall s,reached B e p s ->mapped s ->has_heap s ->returned_at C s p n.
Lemma YlW7 key sh exp q n:priced_return q n ->priced_return(Dec key sh exp q) (YA(Dec key sh exp q)+n).
Proof.
intros P s R M H v t k E W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s exp)as[a|]eqn:A;[|discriminate E];destruct(bool_decide _)eqn:D;[|discriminate E].
change(set_locals(locals s|+ (key,a))s)with(set_var key a s)in*.
rewrite<-YaO in W.
destruct(evaluate(q,set_var key a s))as[r u]eqn:G;injection E as -> <-.
destruct(Yaz YA q(set_var key a s))as[j J];rewrite J in W;injection W as<-.
apply bool_decide_spec in D.
pose proof(P _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ A D))M H _ _ _ G J)as L.
change(room(set_var key a s))with(room s)in L.
change(YA(Dec key sh exp q)+j+C*room u<=YA(Dec key sh exp q)+n+C*room s);lia.
Qed.
Lemma YlW8 tag dst f args tail ps b sh n m:FLOOKUP Yi f=Some(ps,(b,sh)) ->floor_ok b=true ->priced_return b n ->floor_ok tail=true -> @Yb1 F YA tail m ->priced_return(Seq(YlW5 tag dst f args)tail) (1+(YA(YlW5 tag dst f args)+n+m)).
Proof.
intros D Fb P Ft T s R M H v t k E W.
destruct(YlW6 _ _ _ _ _ _ _ _ _(proj1 M)E W)as(vs&pc&ls&rt&val&z&j&h&Tick&Args&Look&Call&J&End&L& ->).
assert(K:pc=b)by(unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool in Look;[injection Look;auto|discriminate]).
subst pc.
assert(At:reached B e b(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
eapply called_run with(rt:=rt);exists vs;rewrite(proj1 M);split;[exact Args|split;[exact Look|lia]]. }
pose proof(P _ At M H _ _ _ Call J)as X.
pose proof(YI _ _ _ _ Call(M:mapped(set_locals ls(dec_clock s))))as Mz.
pose proof(proj2(YdS b(set_locals ls(dec_clock s))_ _ Fb M H Call eq_refl))as Hz.
set(en:=set_var dst val(set_locals(locals s)z))in*.
pose proof(T en _ _ _ Mz End ltac:(discriminate)L).
pose proof(proj1(YdS tail en _ _ Ft Mz Hz End eq_refl))as Y.
change(room en)with(room z)in Y.
change(room(set_locals ls(dec_clock s)))with(room s)in X.
pose proof(N.mul_le_mono_l _ _ C Y);lia.
Qed.
End Wrappers.
End QdmO.
Module QdmP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qao Qay Qcg Qcz.
Import panProps.
Import QaX5 QaWd Q53 QAr QT QQ QdH Qg2.
Import QbM.
Import QdmH QJ QdmO.
Section Wrappers.
Context {F:Type}.
Variable C:N.
Variable B:prog 64.
Variable e:state 64 F.
Lemma YlW9 p a b:priced_return C B e p a ->a<=b ->priced_return C B e p b.
Proof. intros A L s R M H v t k E W;pose proof(A _ R M H _ _ _ E W);lia. Qed.
Lemma YlWA key sh f args q a b: (forall s,reached B e(DecCall key sh f args q)s ->mapped s ->has_heap s ->forall body ls rt,QJ.entry_call s f args body ls rt ->floor_ok body=true/\returned_at C(set_locals ls(dec_clock s))body a) ->priced_return C B e q b ->priced_return C B e(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s R M H out t k E W.
specialize(P _ R M H).
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P _ _ _ En)as[Fb P0].
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:G.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ G M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
pose proof(P0 _ _ _ G J)as X.
change(room(set_locals ls(dec_clock s)))with(room s)in X.
pose proof(proj2(YdS body(set_locals ls(dec_clock s))_ _ Fb M H G eq_refl))as Hz.
rewrite<-?YaO in W.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as -> <-;pose proof(Q entry(reached_child _ _ _ _ _ _ R ltac:(eapply continuation_run;eassumption))Mz Hz _ _ _ Qe Hw)as X2;change(room entry)with(room z)in X2 end.
injection W as<-;lazymatch goal with|-_+C*room ?w<=_=>change(room w)with(room y)end;lia.
Qed.
Lemma YlWB key sh f args q a b ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->priced_return C B e body a ->priced_return C B e q b ->priced_return C B e(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros D Floor P Q;apply YlWA;[|exact Q].
intros s R M H pc ls ret En.
assert(E:pc=body).
{ destruct En as(vs&_&L&_);unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate]. }
subst pc;split;[exact Floor|].
apply P;[eapply reached_child;[exact R|eapply bound_run;exact En]|exact M|exact H].
Qed.
End Wrappers.
End QdmP.
Module QdmQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qao Qa8 Qcg.
Import panProps.
Import QaX5 QaWd Q53 QAr QT QdH Qg2.
Import QbM.
Import QJ QdmO.
Import QdmP.
Definition rel(f:mlstring):option N:=if bool_decide(f=strlit "scratch_release")then Some 5 else None.
Lemma rel_ok F:@Ydq F rel.
Proof.
intros f ps p sh n Fn Q;unfold rel in Q.
destruct(bool_decide _)eqn:D;[|discriminate Q];apply bool_decide_spec in D;subst f;injection Q as<-.
assert(L:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
rewrite L in Fn;injection Fn as _<- _.
refine(YdY _(ltac:(intros ? ? ? ? ? ? Bad;discriminate Bad):@Ydq F(fun _=>None))_ _ _).
vm_compute;reflexivity.
Qed.
Definition mark_args:list(exp 64):=[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n")].
Definition out_nd:prog 64:=panLang.Return(Var Local(strlit "nd")).
Definition YlWC:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")])out_nd.
Section Wrappers.
Context {F:Type}.
Variable C:N.
Variable B:prog 64.
Variable e:state 64 F.
Lemma YlWD n:priced_return C B e(Yh guestFn__decode_witness_node_body)n ->priced_return C B e(Yh guestFn__decode_witness_node_mpt)(n+100).
Proof.
intro P;eapply YlW9.
- unfold Yh;cbn[guestFn__decode_witness_node_mpt body];apply YlW7;apply YlW7.
refine(YlW8 C B e(strlit "MptErr")(strlit "nd")(strlit "_decode_witness_node_body")mark_args out_nd[(strlit "db",One);(strlit "p",One);(strlit "n",One)]_ One n 2 _ _ P _ _);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|].
exact(YdY _(rel_ok F)out_nd 2 eq_refl).
- repeat match goal with|-context[YA ?p]=>let q:=eval vm_compute in(YA p)in change(YA p)with q end;lia.
Qed.
Lemma YlWE n:priced_return C B e(Yh guestFn__decode_witness_node_body)n ->priced_return C B e(Yh guestFn__decode_witness_node)(n+200).
Proof.
intro P;eapply YlW9.
- unfold Yh;cbn[guestFn__decode_witness_node body].
eapply YlWB with(ps:=[])(body:=Yh guestFn_scratch_mark)(rt:=One)(a:=2);[vm_compute;reflexivity|vm_compute;reflexivity| |].
+intros s R M H v t k E W.
pose proof(YdY _(rel_ok F)(Yh guestFn_scratch_mark)2 eq_refl s _ _ _ M E ltac:(discriminate)W).
pose proof(proj1(YdS(Yh guestFn_scratch_mark)s _ _ ltac:(vm_compute;reflexivity)M H E eq_refl))as L.
pose proof(N.mul_le_mono_l _ _ C L);lia.
+apply YlW7;apply YlW7.
refine(YlW8 C B e(strlit "RlpErr")(strlit "nd")(strlit "_decode_witness_node_mpt") (mark_args++[Var Local(strlit "mark")])YlWC[(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)]_ One(n+100)10 _ _(YlWD n P)_ _);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|].
refine(YdY _(rel_ok F)_ _ _);vm_compute;reflexivity.
- repeat match goal with|-context[YA ?p]=>let q:=eval vm_compute in(YA p)in change(YA p)with q end;lia.
Qed.
End Wrappers.
End QdmQ.
Module QdmR.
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
Import QaP QeQ Qay QbM Qao QT Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import QT3 QUT.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import Qbe QT QQ Qao Qay Qa7 Qum QbM.
Import Qcz Qds Qfo Qcg QF2 Qdhs QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QAZ QfW QyS Qee.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcz Qcg.
Import QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 Qdi6 QT3 QUT QWv.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QbM Qay.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QiA Qdi6.
Import Qdi7 QdiB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdiC QdmO.
Eval vm_compute in(memeq_fee,nodedb_fee,small_quote after_node).
Section Flat.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable C:N.
Definition YlWF p a:=match small_quote p with Some n=>n<=?a|None=>false end.
Lemma YlWG s p a:YlWF p a=true ->reached root start p s ->mapped s ->has_heap s ->Ycl C s p a.
Proof.
intros Q Re M H;unfold YlWF in Q;destruct(small_quote p)as[n|]eqn:Sq;[|discriminate Q];apply N.leb_le in Q.
destruct(YJN(op_rows[])op_loops root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) []p n s Sq Re M(knows_none F s))as(D&Fl).
exact(YiT C s p _ _(YoA C s p n Fl M H D)Q).
Qed.
Lemma priced_seq p q a b:YlWF p a=true ->priced_return C root start q b ->priced_return C root start(Seq p q) (1+(a+b)).
Proof.
intros Q P s R M H v t k E W.
pose proof(YlWG _ _ _ Q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ s))M H)as A.
rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[r u]eqn:L;rewrite<-!YaO in W.
destruct(Yaz YA p s)as[j J];rewrite J in W.
destruct r as[r|].
- injection E as -> <-;injection W as<-.
pose proof(proj1(A _ _ _ L ltac:(discriminate)J eq_refl));change(1+j+C*room u<=1+(a+b)+C*room s);lia.
- destruct(A _ _ _ L ltac:(discriminate)J eq_refl)as(X&Y).
destruct(Yaz YA q u)as[h K];rewrite K in W;injection W as<-.
pose proof(P _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L M)Y _ _ _ E K).
change(1+(j+h)+C*room t<=1+(a+b)+C*room s);lia.
Qed.
End Flat.
End QdmR.
Module QdmS.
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
Import QaP QeQ QbM Qao QT QN Qds QeC Qm0 Qbx QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import QT3 QUT.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import Qbe QT QN Qao Qa7 Qum QbM.
Import Qds Qfo Qcg QF2 Qdhs QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qao.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcg.
Import QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 Qdi6 QT3 QUT QWv.
Import QI1.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf QiA Qdi6.
Import Qdi7 QdiB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdiC QdmO QdmP.
Import QdmR.
Section Decode.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable C:N.
Lemma fixed_call f ps p sh n:FLOOKUP Yi f=Some(ps,(p,sh)) ->floor_ok p=true ->YaI(fst fixed)f=Some n ->priced_return C root start p n.
Proof.
intros D Fl Q s R M H v t k E W.
pose proof(proj1(fixed_good F)f _ _ _ _ D Q s _ _ _ M E ltac:(discriminate)W).
pose proof(proj1(YdS p s t _ Fl M H E eq_refl))as L.
pose proof(N.mul_le_mono_l _ _ C L);lia.
Qed.
Lemma YlWH n:priced_return C root start node_body n ->priced_return C root start to_body(n+2400000000000).
Proof.
intro Inner;rewrite to_shape;eapply YlW9.
- eapply YlWB with(ps:=[(strlit "a",One);(strlit "b",One);(strlit "n",One)])(body:=Yh guestFn_memeq)(rt:=One)(a:=memeq_fee).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+eapply fixed_call with(ps:=[(strlit "a",One);(strlit "b",One);(strlit "n",One)])(sh:=One);[|vm_compute;reflexivity|exact(proj1 lows_checked)];vm_compute;reflexivity.
+eapply priced_seq with(a:=100);[exact(proj1 small_checked)|].
eapply YlWB with(ps:=[(strlit "db",One);(strlit "hash",One)])(body:=Yh guestFn_nodedb_lookup)(rt:=Comb[One;One;One])(a:=nodedb_fee).
*vm_compute;reflexivity.
*vm_compute;reflexivity.
*eapply fixed_call with(ps:=[(strlit "db",One);(strlit "hash",One)])(sh:=Comb[One;One;One]);[|vm_compute;reflexivity|exact(proj2 lows_checked)];vm_compute;reflexivity.
*eapply priced_seq with(a:=100);[exact(proj2 small_checked)|].
unfold node_bind.
refine(YlWB C root start _ _ _ _ _ n 1000000[(strlit "db",One);(strlit "p",One);(strlit "n",One)]node_body One _ node_checks Inner _).
-- vm_compute;reflexivity.
-- intros s R M H v t k E W.
exact(proj1(YlWG root start C s after_node 1000000 ltac:(vm_compute;reflexivity)R M H _ _ _ E ltac:(discriminate)W eq_refl)).
- repeat match goal with|-context[YA ?p]=>let q:=eval vm_compute in(YA p)in change(YA p)with q end.
unfold memeq_fee,nodedb_fee;lia.
Qed.
End Decode.
End QdmS.
Module QdmT.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import QJ QY.
Import QeC FrameIterationWork.
Import Qhf Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT.
Import Qds Qfo Qcg QF2 Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcg.
Import QhT QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdi6.
Import Qdi7.
Import Qdi6 QT3 QUT QWv QWP Qdi8.
Import QiA QlQ QyD Qdi8.
Import Qdhs QdiJ QlM QnC QM3.
Import Qdi8.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import QyD QdiJ Qdim QlQ.
Import QdiL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QlQ QyD QwW QJ QeC Qfo.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import QJ QY.
Import QeC FrameIterationWork.
Import Qhf Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT.
Import Qds Qfo Qcg QF2 Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcg.
Import QhT QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdi6.
Import Qdi7.
Import Qdi6 QT3 QUT QWv QWP Qdi8.
Import QiA QlQ QyD Qdi8.
Import Qdhs QdiJ QlM QnC QM3.
Import Qdi8.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import QyD QdiJ Qdim QlQ.
Import QdiL.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdiy QdiC Qdj6.
Import Qdj8 QdjA.
Import panSem.
Import QdjD.
  Import QdjE QdjG.
  Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Definition decode_row D:YbJ:=(strlit "decode_witness_to_mpt",([top;top],D)).
Definition YlWI C D:=fold_live C Y5m op_loops[]200[(strlit "ws_storage_trie",[top])] [QdjH.YlT4;decode_row D].
Definition mid_walk C D:=lwalk C Y5m op_loops[] (YlWI C D)200[]read_mid.
  Definition YlWJ:N:=54470446031347.
Definition YlWK:N:=Eval vm_compute in fee_or_zero(mid_walk 0 YlWJ).
  Definition YlWL:N:=2900000000000.
Definition low_mid:N:=Eval vm_compute in fee_or_zero(mid_walk 0 YlWL).
Definition low_rate:N:=260000000000.
Print YlWK. Print low_mid.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live Y5m op_loops YlWK low_mid Y8x read_mid.
Lemma YlWM {F} C B q(e x:state 64 F)a:Ybs C B e a ->reached B e q x ->Ybs C q x a.
Proof. intros H R ps body sh D s vs Re;exact(H ps body sh D s vs(reached_trans _ _ _ _ _ _ R Re)). Qed.
Theorem first_read {F} C D m B(e:state 64 F):QdjH.Yz0<=C ->mid_walk C D=Some m ->Y8x+(301+m)<=C*120 ->Ybs C B e(decode_row D) ->Y7z B e ->(forall w,reached B e worldb w ->leaf_here w) ->YlSm B e ->Ybs C B e QdjG.world_row.
Proof.
intros Low Q Fits Dec Ww.
refine(YlSr C m(301+m)(conj Fits _)B e _ Ww);[rewrite<-(N.add_assoc 101 m 200)||idtac;clear;lia|].
intros w en At Re M H;unfold mid_walk in Q.
pose proof(YlSc worldb w(YlSq _ _ _ _ Ww At))as Fr.
refine(lwalk_ok C _ _ _ _ worldb w Fr(op_loops_hold _ _) (List.Forall_nil _)_ 200 read_mid[]m en Q Re M H(knows_none _ en)).
unfold YlWI;apply fold_live_ok;[exact Fr|apply op_loops_hold|constructor|].
constructor;[exact(QdjH.YlT7 C _ _ Low)|constructor;[exact(YlWM C B worldb e w(decode_row D)Dec At)|constructor]].
Qed.
End QdmT.
Module QdmU.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl QwT Qa2 Qdx Qcz Qcg.
Import Qsp QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QzV QiA QlQ.
Import Qdi7.
Import QT3 QUT QWv QWP Qdi8.
Import QiA QlQ QyD Qdi8.
Import Qdhs QlM QnC QM3.
Import Qdi8.
Import Qao Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QwT Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import QyD Qdim QlQ QdiM.
Import QdiL QdiM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QlQ QyD QwW QJ QeC Qfo.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl QwT Qa2 Qdx Qcz Qcg.
Import Qsp QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QzV QiA QlQ.
Import Qdi7.
Import QT3 QUT QWv QWP Qdi8.
Import QiA QlQ QyD Qdi8.
Import Qdhs QlM QnC QM3.
Import Qdi8.
Import Qao Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QwT Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import QyD Qdim QlQ QdiM.
Import QdiL QdiM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdiy QdiC Qdj6.
Import Qdj8.
Import panSem.
Import QdjD.
  Import QdjG QdmT.
Import QaAF.
  Local Abbreviation decodeb:=(Yh guestFn_decode_witness_to_mpt).
Definition YlWN f:bool:=QdcD.listed QdcD.quiet_names f||Ydc f(strlit "memcpy").
Fixpoint silent(p:prog 64):bool:=match p with|Seq a b|If _ a b=>silent a&&silent b|Dec _ _ _ q=>silent q|DecCall _ _ f _ q=>YlWN f&&silent q|panLang.Call(Some(None,None))f _=>YlWN f|_=>avoids_exception evm_tag QdcD.none_called p end.
Lemma YlWO:avoids_exception evm_tag QdcD.none_called(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_known:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlWP:silent decodeb=true/\floor_ok decodeb=true/\QM3.loose decodeb=false/\QM3.settles decodeb=true.
Proof. vm_compute;repeat split. Qed.
Lemma YlWQ:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(decodeb,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst source_work.
Section Returns.
Context {F:Type}.
Implicit Types s t e:state 64 F.
Lemma YlWR f(vs:list(panSem.v 64))b ls rt s t v:YlWN f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->mapped s ->evaluate(b,s)=(Some(Exception evm_tag v),t) ->False.
Proof.
intros Q L M E;apply orb_true_iff in Q as[Q|Q].
- exact(QdcD.quiet_ok(clock s)b s t v(N.le_refl _)M(QdcD.looked f vs b ls rt Q L)E).
- destruct(Yc8 f(strlit "memcpy"))as[->|];[|discriminate Q].
unfold lookup_code in L;rewrite copy_known in L;cbv beta iota in L;destruct(andb _ _);[|discriminate L];injection L as<- _ _.
exact(QdcD.leaf_quiet _ s t v YlWO M E).
Qed.
Lemma YlWS p:silent p=true ->forall s t v,mapped s ->evaluate(p,s)=(Some(Exception evm_tag v),t) ->False.
Proof.
induction p;cbn[silent];intros Q s0 t0 v0 M E;try(destruct o as[[[?|][?|]]|]);try solve[exact(QdcD.leaf_quiet _ s0 t0 v0 Q M E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s0 e)as[w|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as ->_;refine(IHp Q _ _ _ _ R);exact M.
- apply andb_true_iff in Q as[X Y];destruct(evaluate(p1,s0))as[[res|]u]eqn:R.
+injection E as -> <-;exact(IHp1 X _ _ _ M R).
+exact(IHp2 Y _ _ _(YI _ _ _ _ R M)E).
- apply andb_true_iff in Q as[X Y];destruct(eval s0 e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 X _ _ _ M E)|exact(IHp2 Y _ _ _ M E)].
- destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
+destruct(negb _);discriminate E.
+injection E as -> -> <-;refine(YlWR _ _ _ _ _ _ _ _ Q L _ R);exact M.
- apply andb_true_iff in Q as[X Y];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
+destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as ->_;refine(IHp Y _ _ _ _ T).
assert(Mu:mapped u)by(refine(YI _ _ _ _ R _);exact M);exact Mu.
+injection E as -> -> <-;refine(YlWR _ _ _ _ _ _ _ _ X L _ R);exact M.
Qed.
Definition YlWT C B e D:Prop:=forall s t v k,reached B e decodeb s ->mapped s ->has_heap s ->evaluate(decodeb,s)=(Some(panSem.Return v),t) ->source_work YA decodeb s=Some k ->k+C*room t<=D+C*room s.
Theorem YlWU C B e D:YlWT C B e D ->Ybs C B e(decode_row D).
Proof.
intros Ret ps body sh Dl s vs Re M H _ _ _ r t k E Nt W A;pose proof YlWP as(Qt&Fl&Lo&St).
change(fst(decode_row D))with(strlit "decode_witness_to_mpt")in Dl;rewrite YlWQ in Dl;injection Dl as _<- _.
split;[|exact(proj2(YdS decodeb s t r Fl M H E(YkZ3 r A)))].
cbn[snd decode_row].
destruct(QM3.YkbR _ Lo _ _ _ E)as(Nb&Nc);pose proof(QM3.YkbS _ St s t)as Nn.
destruct r as[[| | | |v|tag x|ev]|];try discriminate A;try contradiction;try congruence.
- exact(Ret s t v k Re M H E W).
- cbn[alive]in A;destruct(Yc8 tag evm_tag)as[->|];[|discriminate A].
destruct(YlWS decodeb Qt s t x M E).
Qed.
End Returns.
End QdmU.
Module QdmV.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qyl QaP QbT QbM.
Import QJ Qff.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QF2 Qnv Qxq Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QbT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QbT QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QN QEG QE7 QGh QaH Qao Qay.
Import QJ Qbc FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ Qdx Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ Qnv Qsp QGP QKa QeW Qff QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 Qjl QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdi6.
Import Qdi7.
Import Qdi6 QT3 QUT QWv QWP Qdi8.
Import QiA QlQ QyD Qdi8.
Import Qdhs QdiH QlM QnC QM3.
Import Qdi8.
Import Qao Qay QbM Qbc QN QT QaP Qf0 QJ Qds Qhc QmY Qfl QQ Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import Qnv QyD Qdim QlQ QdiM.
Import QdiL QdiM QdhH QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QlQ QyD QwW QJ QeC Qfo.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qyl QaP QbT QbM.
Import QJ Qff.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QF2 Qnv Qxq Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QbT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QbT QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QbT QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QN QEG QE7 QGh QaH Qao Qay.
Import QJ Qbc FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ Qdx Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ Qnv Qsp QGP QKa QeW Qff QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 Qjl QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdi6.
Import Qdi7.
Import Qdi6 QT3 QUT QWv QWP Qdi8.
Import QiA QlQ QyD Qdi8.
Import Qdhs QdiH QlM QnC QM3.
Import Qdi8.
Import Qao Qay QbM Qbc QN QT QaP Qf0 QJ Qds Qhc QmY Qfl QQ Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import Qnv QyD Qdim QlQ QdiM.
Import QdiL QdiM QdhH QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdhJ Qdiy Qdj2 QWE QdiC Qdj6.
Import Qdj8 QdjA.
Import panSem.
Import QdjD.
  Import QdjE QdjG QdmT.
  Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Fixpoint last_part(n:nat)(p:prog 64):prog 64:=match n with O=>p|Datatypes.S m=>match p with Seq _ q=>last_part m q|DecCall _ _ _ _ q=>last_part m q|_=>p end end.
Definition size_test:prog 64:=If(Cmp Lower(panLang.Const(n2w 32))(RField 2(Var Local(strlit "it"))))(Raise(strlit "StateErr")(panLang.Const(n2w 1)))panLang.Skip.
Definition YlWV:prog 64:=panLang.Return(Var Local(strlit "v")).
Definition YlWW:prog 64:=DecCall(strlit "v")(Comb[One;One;One;One])(strlit "u256_from_be")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]YlWV.
Definition YlWX:prog 64:=Seq size_test YlWW.
Lemma YlWY:Y5m(strlit "u256_from_be")[top;(0,32)]=Some(2143,top). Proof. vm_compute;reflexivity. Qed.
Definition YlWZ:N:=2300.
Lemma top_all(v:panSem.v 64):ranged top v.
Proof.
destruct v as[[w]| |];cbn;try exact I;unfold inside,top;cbn[fst snd];pose proof(w2n_lt w)as B;change(dimword 64)with 18446744073709551616 in B;lia.
Qed.
Section Spine.
Variables(C:N)(R:list YbJ)(tail_price:N).
Fixpoint spine(n:nat)(l:renv)(p:prog 64):option N:=match n with O=>Some tail_price|Datatypes.S m=>match p with|Seq a q=>plus(Some 1)(plus(lwalk C Y5m op_loops[]R 200 l a)(if gone l a then Some 0 else spine m(behind a l)q)) |DecCall x sh f args q=>plus(Some(YA p))(match Ybh R f(List.map(range l)args)with Some a=>plus(Some a)(spine m(rdrop x l)q) |None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(Y5m f(List.map(range l)args)))(spine m(rdrop x l)q)else None end) |_=>None end end.
End Spine.
  Fixpoint steps_spine(T:N)(n:nat)(l:renv)(p:prog 64):option N:=match n with O=>Some T|Datatypes.S m=>match p with|Seq a q=>match cost Y5m op_loops 40 a l with Some o=>plus(Some 1)(plus(Some(rc o))(match rn o with None=>Some 0|Some l1=>steps_spine T m l1 q end))|None=>None end|DecCall x sh f args q=>plus(Some(YA p))(plus(option_map fst(Y5m f(List.map(range l)args)))(steps_spine T m(rdrop x l)q)) |_=>None end end.
Definition YlWa:prog 64:=Eval vm_compute in last_part 3 read_mid.
Definition YlWb:N:=Eval vm_compute in fee_or_zero(steps_spine YlWZ 8[]YlWa).
Print YlWb.
Lemma YlWc:steps_spine YlWZ 8[]YlWa=Some YlWb. Proof. vm_cast_no_check(eq_refl(Some YlWb)). Qed.
Lemma YlWd:last_part 3 read_mid=YlWa/\last_part 8 YlWa=YlWX/\floor_ok YlWa=true. Proof. vm_compute;repeat split. Qed.
Definition YlWe C D:=spine C(YlWI C D)YlWb 3[]read_mid.
Definition YlWf:N:=9700000000000.
Definition YlWg:N:=Eval vm_compute in fee_or_zero(YlWe 0 YlWf).
Definition YYR:N:=300000000000.
Print YlWg.
Lemma YlWh C:YlWe C YlWf=Some YlWg.
Proof. destruct C as[|p];vm_cast_no_check(eq_refl(Some YlWg)). Qed.
Lemma YlWi:Y8x+(301+YlWg)<=YYR*120. Proof. vm_compute;discriminate. Qed.
Definition YlWj p:=match cost Y5m op_loops 40 p[]with Some o=>rc o|None=>0 end.
Definition test_fee:N:=Eval vm_compute in YlWj size_test.
Definition YlWk:N:=Eval vm_compute in YlWj YlWV.
Lemma YlWl:exists o1 o2,cost Y5m op_loops 40 size_test[]=Some o1/\cost Y5m op_loops 40 YlWV[]=Some o2/\rc o1=test_fee/\rc o2=YlWk.
Proof. eexists;eexists;split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity]]. Qed.
Lemma YlWm:1+(test_fee+(YA YlWW+(2143+YlWk)))<=YlWZ. Proof. vm_compute;discriminate. Qed.
Local Opaque cost YlWa YlWb evaluate Yi guestAst source_work lwalk fold_live Y5m op_loops YlWg Y8x read_mid YlWZ test_fee YlWk.
Section Tail.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Ts:forall f args out,Y5m f args=Some out ->YtU root start f args out.
Implicit Types s t u en:state 64 F.
Local Abbreviation Ybq:=QbT.Ybq.
Lemma work_seq s p q a b:Ybq s p a ->(forall u,evaluate(p,s)=(None,u) ->Ybq u q b) ->Ybq s(Seq p q)(1+(a+b)).
Proof.
intros Ps Q r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:G;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(Ps _ _ _ G Nt J)as X;injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(Ps _ _ _ G ltac:(discriminate)J)as X;pose proof(Q u eq_refl _ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma YlWn s key sh f args q a b:mapped s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->Ybq(set_locals ls(dec_clock s))body a) -> (forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Ybq en q b) ->Ybq s(DecCall key sh f args q)(YA(DecCall key sh f args q)+(a+b)).
Proof.
intros M P Q r t k E good W;set(c:=YA(DecCall key sh f args q))in*.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W;fold c in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|change(Some(c+0)=Some k)in W;injection W as<-;clear;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:G;[|change(Some(c+0)=Some k)in W;injection W as<-;clear;lia].
destruct(clock s=?0)eqn:Z;[change(Some(c+0)=Some k)in W;injection W as<-;clear;lia|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
pose proof(Bd _ _ _ B Good J)as X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[change(Some(c+(j+0))=Some k)in W;injection W as<-;clear -X;lia].
destruct(andb _ _)eqn:Sh;[|change(Some(c+(j+0))=Some k)in W;injection W as<-;clear -X;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;pose proof(Q entry ltac:(eapply continuation_run;eassumption)Mz ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe good Hw)as X2 end.
change(Some(c+(j+h))=Some k)in W;injection W as<-;clear -X X2;lia.
Qed.
Lemma YlWo s u:evaluate(size_test,s)=(None,u) ->u=s/\forall v,eval s(RField 2(Var Local(strlit "it")))=Some v ->ranged(0,32)v.
Proof.
intro E;unfold size_test in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp _ _ _))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|].
intros v V;apply bool_decide_spec in Z;subst w;cbn[eval]in G,V;rewrite V in G.
destruct v as[[x]| |];try discriminate G;injection G as G;unfold ranged,inside;cbn[fst snd].
cbn[asm.word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 32:word 64))with 32 in G.
destruct(32<?w2n x)eqn:Q;[apply(f_equal w2n)in G;vm_compute in G;discriminate G|apply N.ltb_ge in Q;clear -Q;split;[apply N.le_0_l|exact Q]].
- exfalso;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Lemma YlWp p n s:cost Y5m op_loops 40 p[]=Some n ->reached root start p s ->mapped s ->Ybq s p(rc n).
Proof. intros Q Re M r t k E Nt W;exact(proj1(YkUf root start Y5m op_loops 40%nat Ts(op_loops_hold _ _)p s[]n Re M(knows_none _ s)Q r t k E Nt W)). Qed.
Lemma YlWq s:reached root start YlWX s ->mapped s ->Ybq s YlWX YlWZ.
Proof.
intros Re M;unfold YlWX in*.
assert(X:Ybq s(Seq size_test YlWW)(1+(test_fee+(YA YlWW+(2143+YlWk))))).
2:{ intros r t k E Nt W;exact(N.le_trans _ _ _(X r t k E Nt W)YlWm). }
destruct YlWl as(o1&o2&Q1&Q2&R1&R2);rewrite<-R1,<-R2.
apply work_seq;[exact(YlWp size_test o1 s Q1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s))M)|].
intros u E;destruct(YlWo s u E)as(-> &Short);pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run size_test YlWW s s E))as Rv.
apply YlWn;[exact M| |].
- intros body ls rt En r t k E1 Nt W;pose proof En as(vs&V&Lk&_);rewrite(proj1 M)in Lk.
pose proof(reached_child _ _ _ _ _ _ Rv(bound_run _ _ _ _ _ s body ls rt En))as Rb.
cbn[extra.OPT_MMAP]in V;destruct(eval s(RField 1 _))as[a|]eqn:A1;[|discriminate V];destruct(eval s(RField 2 _))as[b|]eqn:B1;[|discriminate V];injection V as<-.
assert(V:List.Forall2 ranged[top;(0,32)][a;b])by(constructor;[apply top_all|constructor;[exact(Short b eq_refl)|constructor]]).
unfold lookup_code in Lk;destruct(FLOOKUP Yi _)as[[ps[b0 sh']]|]eqn:D;[|discriminate Lk].
destruct(andb _ _)eqn:Cc;[|discriminate Lk];injection Lk as<- <- <-;apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map(shape_of(a:=64)) [a;b]).
{ clear -Sh;revert Sh;generalize[a;b];induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
exact(proj1(Ts _ _ _ YlWY ps b0 sh' D(set_locals _(dec_clock s))[a;b]Rb M eq_refl Shp V r t k E1 Nt W)).
- intros en Step Me _;exact(YlWp YlWV o2 en Q2(reached_child _ _ _ _ _ _ Rv Step)Me).
Qed.
Theorem YlWr T0 n:forall p l m s,steps_spine T0 n l p=Some m -> (forall en,reached root start(last_part n p)en ->mapped en ->Ybq en(last_part n p)T0) ->reached root start p s ->mapped s ->knows s l ->Ybq s p m.
Proof.
induction n as[|n IH];intros p l m s Q Tl Re M K;cbn[steps_spine]in Q.
{ injection Q as<-;exact(Tl s Re M). }
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q;cbn[last_part]in Tl.
- destruct(cost _ _ _ p1 l)as[o|]eqn:Co;[|discriminate Q].
apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b& [= <-] &Qb& ->).
assert(Cr:forall r t k,evaluate(p1,s)=(r,t) ->r<>Some TimeOut ->source_work YA p1 s=Some k ->meets o r t k)by exact(YkUf root start Y5m op_loops 40%nat Ts(op_loops_hold _ _)p1 s l o(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M K Co).
apply work_seq;[intros r t k E Nt W;exact(proj1(Cr r t k E Nt W))|intros u E].
destruct(Yaz YA p1 s)as[j J];pose proof(Cr _ _ _ E ltac:(discriminate)J)as(_&Kn);cbn in Kn;destruct Kn as(l1&Rn&Ku).
rewrite Rn in Qb;exact(IH _ _ _ _ Qb Tl(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E))(YI _ _ _ _ E M)Ku).
- apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(Y5m _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
apply YlWn;[exact M| |].
+intros body ls rt En r t k E Nt W;pose proof En as(vs&V&Lk&_);rewrite(proj1 M)in Lk.
exact(proj1(YEH root start Y5m Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V Lk E Nt W)).
+intros en Step Me Oth;exact(IH _ _ _ _ Qb Tl(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l y s en K Oth)).
Qed.
Lemma YlWs C s:reached root start YlWa s ->mapped s ->has_heap s ->Ycl C s YlWa YlWb.
Proof.
intros Re M H;apply YoA;[exact(proj2(proj2 YlWd))|exact M|exact H|].
refine(YlWr YlWZ 8 YlWa[]YlWb s YlWc _ Re M(knows_none _ s)).
rewrite(proj1(proj2 YlWd));exact YlWq.
Qed.
Variables(C:N)(R:list YbJ).
Hypothesis Rs:List.Forall(Ybs C root start)R.
Variable tail_price:N.
Theorem spine_ok n:forall p l m s,spine C R tail_price n l p=Some m -> (forall en,reached root start(last_part n p)en ->mapped en ->has_heap en ->Ycl C en(last_part n p)tail_price) ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Ycl C s p m.
Proof.
induction n as[|n IH];intros p l m s Q Tl Re M H K;cbn[spine]in Q.
{ injection Q as<-;exact(Tl s Re M H). }
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- cbn[last_part]in Tl;apply plus_some in Q as(x0&y0& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
apply YiA;[exact(lwalk_ok C _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200 p1 l a s Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkV6 p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb Tl(reached_child _ _ _ _ _ _ Re(seq_right_run p1 p2 s u E))(YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- cbn[last_part]in Tl;apply plus_some in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,spine C R tail_price n(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Ycl C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb Tl(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth)). }
destruct(Ybh R _ _)as[a0|]eqn:Rt.
+apply plus_some in Q as(a&b& [= <-] &Qb& ->);apply YuU;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as(vs&V&Lk&_);rewrite(proj1 M)in Lk.
exact(row_live C R root start Rs _ _ a0 vs body ls rt s l Rt(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M H K V Lk).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(Y5m _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
refine(YiT C _ _ _ _(Yzn C 0 s y sh f args p a1 b M H _ Fl _(Cont b Qb))_);[| |rewrite N.mul_0_r,N.sub_0_r;apply N.le_refl].
*intros body ls rt En r t k E Nt W;pose proof En as(vs&V&Lk&_);rewrite(proj1 M)in Lk.
exact(proj1(YEH root start Y5m Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V Lk E Nt W)).
*intros;lia.
Qed.
End Tail.
Theorem YlWt {F} C D m B(e:state 64 F):QdjH.Yz0<=C ->YlWe C D=Some m ->Y8x+(301+m)<=C*120 ->Ybs C B e(decode_row D) ->Y7z B e ->(forall w,reached B e worldb w ->leaf_here w) ->YlSm B e ->Ybs C B e QdjG.world_row.
Proof.
intros Low Q Fits Dec Ww.
refine(YlSr C m(301+m)(conj Fits _)B e _ Ww);[rewrite<-(N.add_assoc 101 m 200)||idtac;clear;lia|].
intros w en At Re M H;unfold YlWe in Q.
pose proof(YlSc worldb w(YlSq _ _ _ _ Ww At))as Fr.
refine(spine_ok worldb w Fr C(YlWI C D)_ YlWb 3 read_mid[]m en Q _ Re M H(knows_none _ en)).
- unfold YlWI;apply fold_live_ok;[exact Fr|apply op_loops_hold|constructor|].
constructor;[exact(QdjH.YlT7 C _ _ Low)|constructor;[exact(YlWM C B worldb e w(decode_row D)Dec At)|constructor]].
- rewrite(proj1 YlWd);exact(YlWs worldb w Fr C).
Qed.
  Theorem YlWu {F} C B(e:state 64 F):YYR<=C ->Ybs C B e(decode_row YlWf) ->Y7z B e ->(forall w,reached B e worldb w ->leaf_here w) ->YlSm B e ->Ybs C B e QdjG.world_row.
Proof.
intro Rate;refine(YlWt C _ _ B e _(YlWh C)_);[unfold QdjH.Yz0,YYR in*;lia|].
exact(N.le_trans _ _ _ YlWi(N.mul_le_mono_r _ _ 120 Rate)).
Qed.
End QdmV.
Module QdmW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qcg Qcz.
Import panProps.
Import QbM Q7t.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN Qcg QdYM Qcl Qcn.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QJ.
Import Qdfd QeC Qhf QiA QlQ.
Import QdmM QdmQ QdmS QdjA QdjE QdmU QdjG QdmV.
  Definition YlWv:N:=8100000000304.
Theorem YlWw:covered_starts(fun _ _ s0 k=>forall B e,reached QG.entry_call(set_clock k s0)B e ->Qdfd.Y9Q B e ->forall C,YYR<=C ->YlWT C B e YlWv).
Proof.
refine(Ya8 _ _ _(QdmM.body_paid YYR(N.le_refl _))).
intros input ctxt s0 k Body B e R S C Rate s t v j At M H E W.
pose proof(YlWE YYR B e _(Body B e R S))as Nodes.
pose proof(YlWH B e YYR _ Nodes s At M H _ _ _ E W)as X.
change(j+YYR*room t<=YlWv+YYR*room s)in X.
pose proof(proj1(YdS(Yh guestFn_decode_witness_to_mpt)s t _ ltac:(vm_compute;reflexivity)M H E eq_refl)).
nia.
Qed.
Theorem YlWx:covered_starts(fun _ _ s0 k=>forall B e,reached QG.entry_call(set_clock k s0)B e ->Qdfd.Y9Q B e ->Y7z B e -> (forall w,reached B e(Yh guestFn_ws_get_storage)w ->leaf_here w) ->YlSm B e ->forall C,YYR<=C ->Ybs C B e QdjG.world_row).
Proof.
refine(Ya8 _ _ _ YlWw).
intros input ctxt s0 k Decode B e R S Ex Ls L C Rate.
refine(YlWu C B e Rate(YlWU C B e YlWf _)Ex Ls L).
intros s t v j At M H E W.
pose proof(Decode B e R S C Rate s t v j At M H E W).
unfold YlWv,YlWf in*;lia.
Qed.
End QdmW.
Module QdmX.
Import QdPU QdPu QdgY QdTj.
Import option.
Import FrameIterationWork Qds Qhc QmY Qvu.
Import QdKr QeC Qfo Q7h QAf.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge.
Import Base.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Qcc Qdc QPM QaX QWA.
Import words alignment.
Import SourceSemantics.
Import QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF.
Import finite_map alist.
Import Qqh Qa9 QaQ QvP Qh5 QyK QbF QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QaT Qat Q3Y Q3l QdIm QBf QdIw Q7s QcJ.
Import Basic Ast HostMemory.
Import QG Qaw Qcy Qb6 Qso Qwq QPV.
Import panSem panProps.
Import QT QQ QN QbM Qay.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qao Qar Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg Qac QdPw Qfl IRBackCapBuilderShift Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl QcR QdQA QdTl QXS Qwc QxY QdXK IRPreSettled QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdgp QiA.
Import QdVc Qdha QdhZ Q83.
Import ProtectedGlobal.
Import QdVc Qcz QAf.
Import IRPreSettled Qdhb.
Local Opaque panSem.evaluate.
Import ListNotations.
Import QJ QnC Qdhc.
Import Qdhd QdVb QlQ QyD.
Import QdVU Qdhe Qhf.
Import Qdho Qdi6.
Import Qdly QdjG Qdlx QrN.
  Local Abbreviation YfO:=(Yh guestFn_idx_start_account).
Local Abbreviation YzE:=(Yh guestFn_get_pre_tx_account).
Local Abbreviation record_body:=(Yh guestFn_record_pre_state_read).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qcy Qaw Qb6.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ QY Qcc Qar Qcg Qcl Qcn QcR.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qcz QyO QJ.
Import QdZF QdfH QdfI QdfJ Qdfr Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YlWy:=[QdmT.decode_row QdmW.YlWv].
Definition YlWz:=lwalk 470000000000 QdmG.narrowed op_loops[]YlWy 200[]mpt_in.
Definition YlX0:=Eval vm_compute in match YlWz with Some k=>k|None=>0 end.
Print YlX0.
Lemma win_ok:lwalk 470000000000 QdmG.narrowed op_loops[]YlWy 200[]mpt_in=Some YlX0.
Proof. vm_compute;reflexivity. Qed.
Theorem YlX1:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en,reached QG.entry_call start replay en ->1<=clock en ->forall s,reached replay en mpt_in s ->mapped s ->forall v t j,evaluate(mpt_in,s)=(Some(panSem.Return v),t) ->source_work YA mpt_in s=Some j ->j+470000000000*room t<=YlX0+470000000000*room s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YlNJ QdmW.YlWw)))).
intros input ctxt s0 k(D&Facts&Seed&Prices).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros start en At Cut u As Mu.
pose proof(reached_trans _ _ _ _ _ _ At As)as Site.
assert(A:YZ u).
{ refine(Yld mpt_mark start u mpt_in 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct(Seed en At Cut)as(ws&lo&hi&upper&cache&Ready&Heap&Limit&Older&Gap&Ws&Quiet).
destruct A as(h&fp&sp&Ptr&Ord).
destruct(YlNN start en u ws lo hi upper cache h(path_mapped _ _ _ _ M At)Ready Heap Limit Older Gap Ws Quiet As(proj1 Ptr))as(db&hash&arr&count&Own&Room&Cap&Low0&DB&Hsh).
pose proof(YlPM u h fp sp db hash arr count lo hi Mu Ptr Ord Own Room Cap Low0 DB Hsh)as Scope.
destruct Ptr as(Ph&_);destruct Ord as(Low&High&_).
assert(H:has_heap u)by(exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]).
pose proof(Prices mpt_in u Site Scope 470000000000 ltac:(vm_compute;discriminate))as D0.
assert(Rs:List.Forall(Ybs 470000000000 mpt_in u)YlWy).
{ constructor;[exact(QdmU.YlWU _ _ _ _ D0)|constructor]. }
intros v t j E W.
exact(proj1(lwalk_ok 470000000000 _ _ _ _ mpt_in u(QdmG.narrowed_hold _ _)(op_loops_hold _ _)(List.Forall_nil _)Rs 200 _[]YlX0 u win_ok(reached_root _ _)Mu H(knows_none _ u)_ _ _ E ltac:(discriminate)W eq_refl)).
Qed.
End QdmX.
Module QdmY.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Import Qys QJ QyO Qzt Qwh Qzw QdZI Qcg Qdg3 QdYu QdYy.
Import QdbH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdZN.
Import QdgK Qdeu QdbC Qdex.
Definition frost_witness:=Qdg1.from_base.
Import QkT Qj2 Qdev Qdf0 Qdf2 QdgL QdgM QdgP.
  Definition YlX2 name:N:=match over YlPt name with Some n=>n|None=>0 end.
Definition YlQ4:N:=Eval vm_compute in YlX2(strlit "htab_set").
Definition YlQ5:N:=Eval vm_compute in YlX2(strlit "htab_has").
Lemma YlX3:over YlPt(strlit "htab_set")=Some YlQ4/\over YlPt(strlit "htab_has")=Some YlQ5.
Proof. vm_compute;split;reflexivity. Qed.
  Definition touched_quote:=sharp_quote rate reserve no_marks(Qdew.ordinary(over YlPt)) (over YlPt)YlHz(YlNC root_paid frost_witness) (YlQ3 YlQ4 YlQ5)YEU.
Definition YlX4:grade:=Eval vm_compute in match touched_quote with Some g=>g|None=>(0,0,0)end.
Print YlX4.
Lemma YlX5:touched_quote=Some YlX4.
Proof. vm_compute;reflexivity. Qed.
Definition grades_now:=Eval vm_compute in QdgS.root_grades QdmX.YlX0 YlHz reserve QdZO.YlCx rate root_paid(over YlPt)frost_witness.
Print grades_now.
Lemma grades_checked:QdgS.root_grades QdmX.YlX0 YlHz reserve QdZO.YlCx rate root_paid(over YlPt)frost_witness=grades_now.
Proof. vm_compute;reflexivity. Qed.
Definition state_at n:=Qj2.bind grades_now(fun g=>let '(g1,_,g4,e):=g in region_quote(mark_at "cap" (exit_cost(risk g1) (N.max(risk YlX4)(risk g4))n(spent g1) (spent YlX4) (spent g4)frost_witness e QdZO.YlCx rate))no_loops(over YlPt)replay).
Lemma state_at_root n:state_at n=QdgS.root_with QdmX.YlX0 YlX4 YlHz reserve n QdZO.YlCx rate root_paid(over YlPt)frost_witness.
Proof. unfold QdgS.root_with;rewrite grades_checked;reflexivity. Qed.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb(fun i=>size_ok(N.of_nat i*16384)) (List.seq 0(N.to_nat 15850))=true.
Proof. vm_compute;reflexivity. Qed.
End QdmY.
Module QdmZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QT QJ QN QG.
Import words.
Import QG QQ QJ QN QT Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qao Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qbq Qwt QnP Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QNI QYN Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qao Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2 QgE.
Import Qbq.
Import QgM.
Import ProtectedGlobal.
Import QaM QnP Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QN QQ Qao Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G Qbq.
Import QAw QgE Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 Q8e QRk Q3y QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 Qao Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qbq QMA QgM Qwt QnP QCF QAR QCl QCy QDk QOb QOo QgE QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qao Qay QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp Qao Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QmN QS7.
Import FrameIterationWork Qa3 QaP QhK Qn6 QqK.
Import QpX Qoz QgQ Qay Qbu Qa2 Qao QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs.
Import BBCopy.
Import QoF Qn8 QgZ Qbp Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QQ QJ QN QED Qat QiN Qas QG QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH.
Import Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF.
Import Qc3c QQb.
Import Qa9.
Import QcK QaQ QED QnP Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QaM Qao4 Qao3 Qao7 QdE7 QdEB QdEC QdEG QdEA QdEe QdF0 QdEy QdFw.
Import Qj2 QdIc QdBz Qaqw Qat Qap2 Qaqq Qaog.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Import Qyl Qys QdIc Qaqr Qaqq Qaot.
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
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qbq Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QdZF QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdYy QdZM QdZN Qdeq Qder.
Import Qcg Qdez Qdf0 Qdf1 Qdf2 QdgL QdgN.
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
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qao Qbq Qg2 QaP QkT Qm0 QdYQ QdYu Qcg QdZF QyO QAf QdYx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Import QdYy QdZM QdZN Qdeq Qder Qdez Qdf0 Qdf1 Qdf2 QdgL QdgM QdgP.
Open Scope N_scope.
  Section Touched.
Variable en:state 64 HostMemory.HostMemory.
Local Abbreviation root:=replay.
Local Abbreviation start:=en.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Variable witness_flat:N.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in witness_flat.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=available.
Variable price:mlstring ->option N.
Variable extra:N.
Hypothesis Calls:forall p s f args body ls rt a,reached root start p s ->mapped s ->price f=Some a ->child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->forall r t k,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=a+match r with Some(panSem.Return _)=>0|_=>extra end.
Variables YlQ4 YlQ5:N.
Hypothesis Men:mapped en.
Hypothesis Tables:row_tables en.
Hypothesis Rate:12<=C.
Hypothesis Fset:callee(strlit "htab_set")=Some YlQ4.
Hypothesis Fhas:callee(strlit "htab_has")=Some YlQ5.
Theorem YlX6 a3 d3 x3:sharp_quote C extra no_marks(Qdew.ordinary callee)callee price(YlNC za witness_flat) (YlQ3 YlQ4 YlQ5)YEU=Some(a3,d3,x3) ->row_bound C replay en YEU(a3-d3)(x3+d3).
Proof.
intros Qq.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
assert(Cheap:forall p a,Qdew.ordinary callee p=Some a ->paid C root start p a).
{ intros p a H s R M;unfold Qdew.ordinary in H;destruct(arena_check heap_checked p)eqn:Chk;[|discriminate H].
refine(pays_flat C heap_checked s p a(fun j=>Qdew.growing_env j)Chk M _);intros o fin k;exact(Plain _ _ H s o fin k R M). }
refine(sharp_row C extra no_marks _ _ _ _ _ replay en Env Cheap _ Calls(YlQB en C callee YlQ4 YlQ5 Men Tables Rate Env Fset Fhas)_ _ _ _(proj1(proj2 root_shapes)) (fun q m In=>False_ind _(None1 _ _ _ In))Qq).
intros p s f args body ls rt u;exact(Qdf2.bodies_pay replay en C za Rootp witness_flat Fund p s f args body ls rt u).
Qed.
End Touched.
End QdmZ.
Module Qdma.
Import words.
Import Qet.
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
Import QG Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR Qj2 Qyl QaP QbM QY.
Import Qys QJ QY QyO Qzt QcR Qwh Qzw QdXb Qcg Qdg3 QdYQ QdYu QdYy QdYz.
Import QdbH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaw Qcy Qb6 QcR QdZK QdZN QdgK Qdeo Qcz.
Import IRBackCapBuilderShift Qdeu QdZ0 QdbC Qdex Qdf2 QdmY QdgM QdgP QdmZ QdgN QdgL Qdf4.
Definition step x:=(N.min(x+depth+100) (251658241+depth))/16384+1.
Definition span x:=step x*16384.
Lemma YlX7 n:size_ok n=true ->state_at n=Some(state_fixed+rate*n).
Proof. unfold size_ok;generalize(state_at n) (state_fixed+rate*n);intros[k|]v H;[apply N.eqb_eq in H;now subst|discriminate]. Qed.
Lemma YlX8 x:state_at(span x)=Some(state_fixed+rate*span x).
Proof.
assert(L:step x<=15849).
{ unfold step;pose proof(N.Div0.div_le_mono _ _ 16384(N.le_min_r(x+depth+100)(251658241+depth)))as A.
change((251658241+depth)/16384)with 15418 in A;lia. }
pose proof sizes as S;rewrite List.forallb_forall in S.
specialize(S(N.to_nat(step x))ltac:(apply List.in_seq;lia));rewrite N2Nat.id in S.
exact(YlX7 _ S).
Qed.
Definition YlX9:N:=470000000000.
Definition YlXA:=state_fixed+YlX9*(depth+100+16384).
Definition YlXB s:=YlXA+YlX9*(Qcz.room(s:state 64 HostMemory.HostMemory)).
Lemma YlXC x:N.min(x+depth+100) (251658241+depth)<=span x<=x+depth+100+16384.
Proof.
unfold span,step;pose proof(N.div_mod(N.min(x+depth+100) (251658241+depth))16384 ltac:(discriminate)).
pose proof(N.mod_lt(N.min(x+depth+100) (251658241+depth))16384 ltac:(discriminate));lia.
Qed.
Local Opaque low_root_calc rate root_paid over frost_witness state_fixed YlPt.
Theorem YlXD(Ready:Qdf4.YlNF):covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)YHG s ->mapped s ->has_heap s ->YbZ YHG s replay(YlXB s)).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _ QdmX.YlX1(YlNG Ready)) (Yab _ _ Qdel.YlMi YlPz))QdZI.cached_prices_ok) (Yab _ _(Yab _ _ Ye5 Ycn) (Yab _ _ covered_pool_counts(Yab _ _(Yab _ _ Qdb2.YlGI(Yab _ _ YlPu QdgJ.short_keys_ok)) (Yab _ _(Qdg2.YlPU rate ltac:(vm_compute;discriminate))root_heap_paid)))))).
intros input ctxt s0 k((((Speed&Leaves)&Looks&Tabs)&Rows)&(D&Facts) &Counts& (Old&Env&Erase) &Fund&Rootp)s Site Ms H en r t j At0 M E Good Work.
pose proof(reached_trans _ _ _ _ _ _ Site At0)as At.
set(x:=Qcz.room s);destruct(YlXC x)as[Lo Hi].
assert(Price:state_fixed+rate*span x<=YlXB s)by(unfold YlXB,YlXA;change rate with YlX9;unfold YlX9,x in*;lia).
refine(N.le_trans _ _ _ _ Price).
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)(N.le_trans _ _ _ base_correct(N.le_add_r _ _))).
- assert(Priced:YlCW replay en reserve YlHz).
{ refine(YlI0 replay en _ _ _ _).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Old f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Rows f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
*intros u R _;exact(Leaves en u At R).
*intros u R _;exact(Looks en u At R). }
pose proof(Qac.path_mapped _ _ _ _(proj1 Facts)At)as Men.
pose proof(Tabs en At ltac:(lia))as Tab.
refine(QdgS.split_with_row QdmX.YlX0 replay en QdZO.YlCx rate root_paid(span x) (over YlPt)_(Counts en At _)_ _ _ _ _ frost_witness _ _ YlHz reserve _ _ YlX4 _ _(eq_trans(eq_sym(state_at_root _))(YlX8 x))en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Erase f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+intros s1 As;exact(Rootp s1(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As M1;exact(shifted _ _ _ _(Fund en At ltac:(lia)s1 As M1)).
+intros s1 As;refine(N.le_trans _ _ _ _ Lo);apply N.min_glb.
{ pose proof(Qdep.tail_blocks s s1 Ms H(reached_trans _ _ _ _ _ _ At0 As))as Bound.
unfold QdYQ.room,lift,x,Qcz.room in*;destruct(N.ltb _ _);lia. }
apply cap_space.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites))as(Un&P).
exact(cap_arenas _ s1 0 M0 B Un P(N.le_0_l _) (reached_trans _ _ _ _ _ _ At As)).
+exact(YlCY replay en reserve _ Priced).
+intros s1 As M1 vFast tFast jFast EvFast WFast.
pose proof(Speed en At ltac:(lia)s1 As M1 vFast tFast jFast EvFast WFast)as XFast.
pose proof(proj2(Fund en At ltac:(lia)s1 As M1 _ _ _ EvFast ltac:(discriminate)WFast)eq_refl)as HeapFast.
assert(UpFast:Qcz.room s1+depth<=QdYQ.room s1)by(unfold Qcz.room,QdYQ.room,lift;lia).
assert(LowFast:QdYQ.room tFast=Qcz.room tFast+depth).
{ destruct HeapFast as(lowFast&HqFast);destruct(YkUp lowFast tFast HqFast)as(hpFast& (hqFast&HhFast&LqFast&HtFast) &RqFast).
pose proof(Qcg.Ytr tFast hqFast HhFast HtFast)as EqFast;clear -EqFast;unfold Qcz.room,QdYQ.room,lift in*;destruct(N.ltb_spec(w2n Qad.Yy)(YoG(globals tFast)));lia. }
rewrite LowFast;clear -XFast UpFast;change 470000000000 with rate in XFast;nia.
+pose proof YlX5 as Tq;unfold touched_quote in Tq;destruct YlX4 as[[a3 d3]x3].
refine(YlX6 en rate root_paid(over YlPt)_ _ frost_witness _ YlHz reserve(YlCY replay en reserve _ Priced)YlQ4 YlQ5 Men Tab _(proj1 YlX3)(proj2 YlX3)a3 d3 x3 Tq).
*intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
*intros s1 As;exact(Rootp s1(reached_trans _ _ _ _ _ _ At As)).
*intros s1 As M1;exact(shifted _ _ _ _(Fund en At ltac:(lia)s1 As M1)).
*vm_compute;discriminate.
Qed.
End Qdma.
Module Qdmb.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.
Import List.
Import ListNotations.
Open Scope N_scope.
  Definition bill(i:N) :nat:=if i=? 84 then 3%nat else if i=? 86 then 1%nat else if i=? 88 then 1%nat else if i=? 99 then 1%nat else if i=? 102 then 3%nat else if i=? 104 then 1%nat else if i=? 115 then 2%nat else if i=? 116 then 3%nat else if i=? 117 then 9%nat else if i=? 119 then 5%nat else if i=? 120 then 6%nat else if i=? 121 then 20%nat else if i=? 129 then 1%nat else if i=? 130 then 1%nat else if i=? 147 then 1%nat else if i=? 151 then 326%nat else if i=? 154 then 535%nat else if i=? 156 then 1210%nat else if i=? 197 then 3%nat else if i=? 206 then 98%nat else if i=? 207 then 65%nat else if i=? 211 then 2%nat else if i=? 215 then 2%nat else if i=? 223 then 4%nat else if i=? 224 then 5%nat else if i=? 437 then 1%nat else if i=? 475 then 1%nat else if i=? 627 then 6%nat else if i=? 633 then 5%nat else if i=? 645 then 95%nat else if i=? 646 then 51%nat else if i=? 650 then 4%nat else if i=? 651 then 5%nat else if i=? 661 then 175%nat else if i=? 708 then 3%nat else if i=? 709 then 4%nat else if i=? 710 then 2%nat else if i=? 711 then 4%nat else if i=? 714 then 108%nat else if i=? 718 then 2%nat else if i=? 719 then 4%nat else if i=? 725 then 8%nat else if i=? 731 then 5%nat else if i=? 734 then 6%nat else if i=? 739 then 5%nat else if i=? 741 then 3%nat else if i=? 742 then 5%nat else if i=? 750 then 1%nat else if i=? 771 then 3%nat else if i=? 844 then 7%nat else O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=match n with O=>p|S k=>Seq Tick(ticks k p)end.
Definition meter {a} (x:N*prog a) :=let '(i,p):=x in(i,match p with Seq h b=>Seq h(ticks(bill i)b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted(p:list(N*prog 64)):=filter_skip(List.map prog_to_section p).
Import misc.
Import stack_to_labProof.
Lemma tick_erases i(h p:prog 64) :emitted[(i,Seq h(Seq Tick p))] =emitted[(i,Seq h p)].
Proof.
unfold emitted;cbn[List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct(flatten false h i _[] [])as[x[b m]].
destruct(flatten false p i m[] [])as[y[d k]].
cbn[filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i(h p:prog 64)n:emitted[(i,Seq h(ticks n p))] =emitted[(i,Seq h p)].
Proof. induction n;[reflexivity|cbn[ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list(ds:list(N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as[|[i p]ds IH];[reflexivity|].
assert(Head:emitted[meter(i,p)]=emitted[(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in*;cbn[List.map filter_skip]in*.
destruct(prog_to_section(meter(i,p))), (prog_to_section(i,p)).
cbn[filter_skip]in*. rewrite IH. now inversion Head.
Qed.
Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End Qdmb.
Module Qdmc.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
  Section Segments.
Context {a:N}.
    Definition esc:N:=3.
Definition C:N:=10.
Variable extra:option N->N.
Fixpoint fee(p:wordLang.prog a)(post:N):N:=match p with|wordLang.Seq l r=>fee l(fee r post) |wordLang.If _ _ _ l r=>N.max(fee l post)(fee r post) |wordLang.Loop _ b _=>N.max C post+1|wordLang.Call None d _ _=>C+extra d-1|wordLang.Call(Some(_,(_, (q,_))))d _ h=>extra d-1+N.max C(N.max(fee q post)(match h with None=>C|Some(_, (t,_))=>esc+fee t post end)) |wordLang.Tick=>post-1|wordLang.Raise _=>C+1-esc|wordLang.ShareInst _ _ _=>post+1|wordLang.Break _|wordLang.Continue _|wordLang.Return _ _=>C|_=>post end.
Fixpoint loops(p:wordLang.prog a):N:=match p with|wordLang.Seq l r|wordLang.If _ _ _ l r=>N.max(loops l)(loops r) |wordLang.Loop _ b _=>N.max(fee b C) (loops b) |wordLang.Call(Some(_,(_, (q,_))))_ _ h=>N.max(loops q)(match h with None=>0|Some(_, (t,_))=>loops t end) |_=>0 end.
Fixpoint supported(p:wordLang.prog a) :bool:=match p with|wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l&&supported r|wordLang.Loop _ b _=>supported b|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q&&match h with None=>true|Some(_, (t,_))=>supported t end|wordLang.Call None _ _ None=>true|_=>match Yald p with Some _=>true|None=>false end end.
End Segments.
Definition premium(d:option N):N:=match d with|None=>4|Some i=>if i=?304 then 4 else if(i=?165)||(i=?319)then 2 else if(i=?300)||(i=?301)||(i=?303)||(i=?333)||(i=?599)then 3 else 1 end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=let p:=snd(snd t)in supported p&& (fee premium p C<=? C+premium(Some(fst t))) && (loops premium p<=? C+1).
Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
End Qdmc.
Module Qdmd.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W Qa4P.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition due(post:N) (r:option(wordSem.result a)):=match r with|None=>post|Some(wordSem.Exception _ _)=>7|Some(wordSem.Result _ _)|Some(wordSem.Break _)|Some(wordSem.Continue _)=>10|_=>0 end.
Definition paid ac p s post:Prop:=exists k,YvJ k ac(p,s) /\ forall r u,wordSem.evaluate(p,s)=(r,u) ->k+due post r+wordSem.clock u<=fee premium p post+wordSem.clock s.
Lemma seq_paid ac p q s post:paid ac p s(fee premium q post) -> (forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u post) ->paid ac(wordLang.Seq p q)s post.
Proof.
intros(k&B&L)H.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- exists(Yalg p s k(fun _=>0));split.
+apply sequence_simulation;[exact B|intros ? X;congruence].
+specialize(L _ _ eq_refl);unfold Yalg;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as<- <-.
cbn[fee];destruct z;cbn[due]in*;lia.
- destruct(H _ eq_refl)as(j&D&J).
exists(Yalg p s k(fun _=>j));split.
+apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as<-;exact D].
+specialize(L _ _ eq_refl);unfold Yalg;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn[fee due]in*;lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:paid ac p s post ->paid ac q s post ->paid ac(wordLang.If cmp reg ri p q)s post.
Proof.
intros(k&B&L)(j&D&J).
exists(Yalh cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold Yalh;rewrite wordSem.evaluate_eqn in R;cbn[wordSem.evaluate_body]in R;cbn[fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as<- _;cbn[due];lia].
- specialize(L _ _ R);lia.
- specialize(J _ _ R);lia.
Qed.
End Credit.
End Qdmd.
Module Qdme.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc Qdmd.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma call_path_credit post ret dest args h s p x r u z v:call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->wordSem.evaluate(p,x)=(r,u) ->wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->z<>Some wordSem.Error ->match YKp ret h r u with|None=>v=u/\ due post z<=due C r|Some(q,y)=>wordSem.evaluate(q,y)=(z,v)end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct(wordSem.get_vars args s)as[xs|]; [|discriminate C0].
destruct(wordSem.bad_dest_args dest args); [injection parent as<- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[q ss]]|]; [|discriminate C0].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_||_)%bool; [injection parent as<- _;contradiction|].
destruct(wordSem.cut_envs live(wordSem.locals s))as[envs|]; [|discriminate C0].
injection C0 as<- <-. rewrite(proj2(N.eqb_neq _ _)nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as[[loc vals|loc val| | | | | |]|];cbn[YKp];try(injection parent as<- <-;first[contradiction|split;reflexivity]).
+destruct(_||_)%bool; [injection parent as<- _;contradiction|].
destruct(wordSem.pop_env u)as[y|]; [|injection parent as<- _;contradiction].
destruct(bool_decide _); [exact parent|injection parent as<- _;contradiction].
+destruct h as[[hv[handler[lab1 lab2]]]|]; [|injection parent as<- <-;split;reflexivity].
destruct(negb _); [injection parent as<- _;contradiction|].
destruct(bool_decide _); [exact parent|injection parent as<- _;contradiction].
- injection C0 as<- <-. destruct(bool_decide _); [|injection parent as<- _;contradiction].
rewrite(proj2(N.eqb_neq _ _)nz),body in parent.
destruct r as[[| | | | | | |]|];injection parent as<- <-;try contradiction;split;reflexivity.
Qed.
Lemma miss ret dest args h s z v post:wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) -> (wordSem.clock s=0 \/call_child ret dest args h s=None) ->due post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct(wordSem.get_vars args s);[|injection R as<- _;reflexivity].
destruct(wordSem.bad_dest_args dest args);[injection R as<- _;reflexivity|].
destruct(wordSem.find_code _ _ _)as[[ys[q ss]]|];[|injection R as<- _;reflexivity].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_||_)%bool;[injection R as<- _;reflexivity|].
destruct(wordSem.cut_envs live(wordSem.locals s));[|injection R as<- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as<- _;reflexivity|discriminate].
- destruct(bool_decide _);[|injection R as<- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as<- _;reflexivity|discriminate].
Qed.
End Credit.
End Qdme.
Module Qdmf.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc Qdmd Qdme.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma cont_fee post ret dest args h r u q y:YKp ret h r u=Some(q,y) ->premium dest+fee premium q post+C<=fee premium(wordLang.Call ret dest args h)post+1+due C r.
Proof.
unfold YKp. destruct ret as[[vs[live[k labels]]]|],r as[[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros[= <- _];cbn[fee due];unfold C;lia.
- destruct h as[[v[p lab]]|];[|discriminate];intros[= <- _];cbn[fee due];unfold C,esc;lia.
Qed.
Lemma paid_call ac ret dest args h s post: (forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->paid ac p x C/\ fee premium p C<=C+premium dest) -> (forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->wordSem.evaluate(p,x)=(r,u) ->YKp ret h r u=Some(q,y) ->paid ac q y post) ->paid ac(wordLang.Call ret dest args h)s post.
Proof.
intros Body Next.
assert(Off:(wordSem.clock s=0 \/call_child ret dest args h s=None) ->paid ac(wordLang.Call ret dest args h)s post).
{ intro A;exists(0+0);split.
- apply Yaln;destruct A;intros;congruence.
- intros z v D;rewrite(miss _ _ _ _ _ _ _ _ D A);pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));lia. }
destruct(N.eq_dec(wordSem.clock s)0)as[Z|NZ];[apply Off;auto|].
destruct(call_child ret dest args h s)as[[p x]|]eqn:X;[|apply Off;auto].
destruct(Body _ _ eq_refl NZ)as((k&K&L) &Fee).
pose proof(proj1(proj2(Yall _ _ _ _ _ _ _ X)))as T.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U;specialize(L _ _ eq_refl).
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[Bad|Ok].
{ exists 0;split.
- intros ? ? ? ? ? ? ? ? ? ? ? ? [run[good _]];congruence.
- intros ? ? E;rewrite D in E;injection E as<- <-;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));subst z;cbn[due];lia. }
pose proof(call_path_credit post _ _ _ _ _ _ _ _ _ _ _ X NZ U D Ok)as Path.
destruct(YKp ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ eq_refl NZ U Y)as(j&J&B).
exists(k+j);split.
+apply Yaln.
*intros a1 a2 A _;rewrite X in A;injection A as<- <-;exact K.
*intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as<- <-;rewrite U in E;injection E as<- <-;rewrite Y in F0;injection F0 as<- <-;exact J.
+intros ? ? E;rewrite D in E;injection E as<- <-.
specialize(B _ _ Path);pose proof(proj2(Yalm _ _ _ _ _ _ Y)).
pose proof(cont_fee post ret dest args h r u q y Y);lia.
- exists(k+0);split.
+apply Yaln.
*intros a1 a2 A _;rewrite X in A;injection A as<- <-;exact K.
*intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as<- <-;rewrite U in E;injection E as<- <-;congruence.
+intros ? ? E;rewrite D in E;injection E as<- <-;destruct Path as[->Le].
destruct ret as[[vs[live[pr labels]]]|];cbn[fee];lia.
Qed.
End Credit.
End Qdmf.
Module Qdmg.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc Qdmd.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma basic_paid ac p b s post:Yald p=Some b ->paid ac p s post.
Proof.
intros P;destruct p;try discriminate P;first[exists 0;split;[apply Yklo|] |exists b;split;[apply Yalf;exact P|]];intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;injection P as<-;cbn[fee];unfold C,esc;wev E.
all:repeat match type of E with|context[if ?d then _ else _]=>destruct d eqn:? |context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- _;cbn[due];lia].
all:try solve[injection E as<- <-;cbn[due];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as<- <-;cbn[due];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;repeat match type of E with|context[if ?d then _ else _]=>destruct d eqn:? |context[match ?v with _=>_ end]=>destruct v eqn:? |context[wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E|context[wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E|context[wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E|context[wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E end;try solve[injection E as<- _;cbn[due];lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due];lia.
Qed.
End Credit.
End Qdmg.
Module Qdmh.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W Qa4P.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc Qdmd.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma loop_paid ac names p en s post:fee premium p C<=11 -> (forall x,wordSem.cut_state(names,LN)s=Some x ->paid ac p x C) -> (forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->wordSem.cont_loop r=true ->wordSem.clock u<>0 ->paid ac(wordLang.Loop names p en) (wordSem.dec_clock u)post) ->paid ac(wordLang.Loop names p en)s post.
Proof.
intros P B H.
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X.
2:{ exists(Yali names p s(fun _=>0)(fun _=>0));split.
- apply loop_step;intros;congruence.
- unfold Yali;rewrite X;intros r t R;rewrite wev_loop,X in R;injection R as<- <-;cbn[due fee];ws_fields;lia. }
destruct(B x eq_refl)as(k&K&L).
pose proof(proj1(wcut_state_fields _ _ _ X))as Clock.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U.
specialize(L _ _ eq_refl).
assert(A:exists j,(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->YvJ j ac(wordLang.Loop names p en,wordSem.dec_clock u) /\ forall z v,wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u)=(z,v) ->j+due post z+wordSem.clock v<=fee premium(wordLang.Loop names p en)post+wordSem.clock(wordSem.dec_clock u))).
{ destruct(wordSem.cont_loop r)eqn:R;[|exists 0;congruence].
destruct(N.eq_dec(wordSem.clock u)0)as[Z|NZ];[exists 0;intros;contradiction|].
destruct(H x r u eq_refl U R NZ)as(j&J);exists j;intros;exact J. }
destruct A as(j&J).
exists(Yali names p s(fun _=>k)(fun _=>j));split.
- apply loop_step.
+intros y Y;rewrite X in Y;injection Y as<-;exact K.
+intros y q v Y V R Z;rewrite X in Y;injection Y as<-;rewrite U in V;injection V as<- <-;exact(proj1(J R Z)).
- unfold Yali;rewrite X,U;intros z v V;rewrite wev_loop,X,U in V.
cbn[fee];unfold C in*.
destruct(wordSem.cont_loop r)eqn:R.
+assert(Q:due 10 r=10)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
destruct(wordSem.clock u=?0)eqn:Z.
*injection V as<- <-;cbn[due];unfold wordSem.flush_state;ws_fields;lia.
*apply N.eqb_neq in Z;pose proof(proj2(J eq_refl Z)_ _ V)as M;cbn[fee]in M;unfold C,wordSem.dec_clock in M;ws_fields;lia.
+destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
*apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W.
-- pose proof(proj1(wcut_state_fields _ _ _ W));injection V as<- <-;cbn[due]in*;lia.
-- injection V as<- <-;cbn[due]in*;ws_fields;lia.
*destruct r as[[| | | | | | |]|];try discriminate;injection V as<- <-;cbn[due]in*;lia.
Qed.
End Credit.
End Qdmh.
Module Qdmi.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc Qdmd Qdmf Qdmg Qdmh.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition valid(code:num_map(N*wordLang.prog a)):=forall i n q,lookup i code=Some(n,q) ->supported q=true/\ fee premium q C<=C+premium(Some i) /\ loops premium q<=11.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported Yald]in B;unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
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
Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Lemma child_credit ret dest args h s p x:call_child ret dest args h s=Some(p,x) ->exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ premium(Some idx)<=premium dest.
Proof.
intros C. destruct(Yall _ _ _ _ _ _ _ C)as(_&_&i&n&L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _=? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as<- _. exists d,m;split; [exact E|lia].
+injection C as<- _. exists d,m;split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. repeat match goal with|-context[if ?test then _ else _]=>destruct test end;lia.
Qed.
Lemma continuation ret dest args h r u q y:supported(wordLang.Call ret dest args h)=true ->loops premium(wordLang.Call ret dest args h)<=11 ->YKp ret h r u=Some(q,y) ->supported q=true/\ loops premium q<=11.
Proof.
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler lab]]|],r as[[| | | | | | |]|];cbn[YKp supported loops];try solve[intros;discriminate].
all:repeat match goal with|-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u)end;intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];injection E as<- _;split;first[assumption|lia].
Qed.
End Credit.
End Qdmi.
Module Qdmj.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmc Qdmd Qdmf Qdmg Qdmh Qdmi.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Theorem word_credit ac cap:forall p s post,wordSem.clock s<=cap ->valid(wordSem.code s) ->supported p=true ->loops premium p<=11 ->paid ac p s post.
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st post Lim Tab Supp Loop;try solve[eapply basic_paid;reflexivity|discriminate Supp].
- apply paid_call.
+intros q x Call NZ;destruct(Yall _ _ _ _ _ _ _ Call)as(E&T&_).
destruct(child_credit _ _ _ _ _ _ _ Call)as(i&n&Look&Le).
destruct(Tab _ _ _ Look)as(Q&Price&Cy).
split;[apply(lower(wordSem.clock x));try lia;try assumption;now rewrite E|lia].
+intros b x r u q y Call NZ Run Follow.
destruct(Yall _ _ _ _ _ _ _ Call)as(E&T&i&n&Look).
destruct(continuation _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(Yalm _ _ _ _ _ _ Follow)as[Ey Ty].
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
+intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(lower(wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(valid(wordSem.code u));now rewrite(stable _ _ _ _ T Supp E).
Qed.
End Credit.
Theorem YlXE:valid(fromAList WordPipeline.optimized).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff,!N.leb_le in H;unfold C in*;change(10+1)with 11 in H;tauto.
Qed.
End Qdmj.
Module Qdmk.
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
Import Qdmj Qdmi Qdmc Qdmd.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry:forall ac start(s:wordSem.state a(N*c)ffi_t)k res s1(t:stackSem.state a c ffi_t)lens,valid(wordSem.code s) ->premium(Some start)=1 ->wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\ res<>SOME wordSem.Error/\ state_rel ac k 0 0 s t lens 0 ->exists ck(t1:stackSem.state a c ffi_t)res1,ck<=wordSem.clock s+10/\ evaluate(Call NONE(inl start)NONE,set_clock(clock t+ck)t) = (res1,t1) /\ (n2w 1:word a) <>n2w 0/\ (n2w 2:word a) <>n2w 0/\ if ⌜OPTION_MAP compile_result res=res1⌝ then wordSem.ffi s1=ffi t1/\ wordSem.clock s1=clock t1 else res1=SOME(Halt(Word(n2w 2))) /\ isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\ the(wordSem.stack_limit s1+1) (wordSem.stack_max s1) >wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero(Hev&Hres&H).
pose proof H as HS. sr_destr HS.
destruct(word_credit ac(wordSem.clock s) (wordLang.Call None(Some start) [0]None)s 10(N.le_refl _)price eq_refl(N.le_0_l _))as(b&B&L).
specialize(L _ _ Hev). cbn[fee]in L. rewrite zero in L. unfold C in L.
assert(Bound:b<=wordSem.clock s+10)by lia.
destruct(B k 0 0 res s1 t Nil(LENGTH(bitmaps t))Nil(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck&t1&res1&bound&Ev&HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck,t1,res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res=res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];first[exact HR|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR) |exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR)) |destruct HR as(l0&l&HR0&_);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.
End Run.
End Qdmk.
Module Qdml.
Import Base.
Import words.
Import sptree.
Import stackLang.
Import Qdmb.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped(x:N*prog a) :=match snd x with Seq _ _=>true|_=>Nat.eqb(bill(fst x))O end.
Lemma map_meter(f:N*prog a ->N*prog a)ds: (forall x,shaped x=true ->meter(f x)=f(meter x)) ->forallb shaped ds=true ->map meter(map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as[|x ds IH];[reflexivity|].
cbn[map forallb];rewrite Bool.andb_true_iff;intros(X&Y);now rewrite C,IH.
Qed.
Lemma on_body(f:N*prog a ->N*prog a) : (forall i p,fst(f(i,p))=i) -> (forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks(bill i)p))) ->forall x,shaped x=true ->meter(f x)=f(meter x).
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
Lemma rename_meter f ds:forallb shaped ds=true ->map meter(stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter(stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k(p:prog a)n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->map meter(map(stack_remove.prog_comp j off k)ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next(p:prog a)n k:stack_alloc.next_lab(ticks n p)k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k(p:prog a)n:stack_alloc.comp i k(ticks n p)=let '(q,l):=stack_alloc.comp i k p in(ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->map meter(map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End Qdml.
Module Qdmm.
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
Definition YlXF(bonus:bool) (x y:prog a):bool:=match dest_case x y with|None=>true|Some(k,d)=>match lookup d sizes with|None=>false|Some l=>(l<=?k)||(bonus&&receives d)end end.
Fixpoint legal(bonus:bool) (p:prog a):bool:=match p with|Seq x y=>YlXF bonus x y&& (legal bonus x&&legal bonus y) |If _ _ _ l r=>legal bonus l&&legal bonus r|Loop b=>legal bonus b|Call(Some(q,_))_ h=>legal bonus q&&match h with Some(t,_)=>legal bonus t|None=>true end|Install _ _ _ _ _=>false|_=>true end.
Definition YlXG(d:N)(p:prog a):bool:= (match p with Seq(StackAlloc n)_=>match lookup d sizes with Some k=>n=?k|None=>false end|_=>true end) &&legal true p&& (if receives d then legal false p else true).
Context {c F:Type}.
Definition valid(s:state a c F):Prop:= (forall d p,lookup d(code s)=Some p ->YlXG d p=true) /\ (forall i,fst(snd(compile_oracle s i))=[]).
Lemma YlXH p(s:state a c F)r t:evaluate(p,s)=(r,t) ->valid s ->valid t.
Proof.
intros E(V&O);destruct(evaluate_code_bitmaps p s r t E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(V n q L)|].
apply in_map_iff in M as(x& <- &Hx);apply In_GENLIST_iff in Hx as(i&Hi& ->).
rewrite sptree.lookup_fromAList in L;apply ALOOKUP_In in L.
change(List.In(n,q) (fst(snd(compile_oracle s i))))in L;rewrite O in L;contradiction.
- intros i;rewrite Eo;apply O.
Qed.
Lemma YlXI(s:state a c F)d p:valid s ->lookup d(code s)=Some p ->legal true p=true.
Proof. intros(V&_)E;specialize(V _ _ E);unfold YlXG in V;rewrite !Bool.andb_true_iff in V;tauto. Qed.
Lemma known_call(s:state a c F)d p:valid s ->find_code d(regs s)(code s)=Some p ->legal true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(YlXI s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(YlXI s _ _ V)|discriminate].
Qed.
End Growth.
End Qdmm.
Module Qdmn.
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
Import Qdmb Qdml Qdmm.
Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb(fun t=>YlXG idx(fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a))t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t(p:prog a)n:comp t(ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->List.map meter(stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body(fun '(n,b)=>(n,comp_top(collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite<-RawCalls.rawCalls_eq;symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End Qdmn.
Module Qdmo.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.
Import List.
Import ListNotations.
Open Scope N_scope.
  Definition bill(i:N) :nat:=if i=? 151 then 25%nat else if i=? 154 then 43%nat else if i=? 661 then 8%nat else O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=match n with O=>p|S k=>Seq Tick(ticks k p)end.
Definition meter {a} (x:N*prog a) :=let '(i,p):=x in(i,match p with Seq h b=>Seq h(ticks(bill i)b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted(p:list(N*prog 64)):=filter_skip(List.map prog_to_section p).
Import misc.
Import stack_to_labProof.
Lemma tick_erases i(h p:prog 64) :emitted[(i,Seq h(Seq Tick p))] =emitted[(i,Seq h p)].
Proof.
unfold emitted;cbn[List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct(flatten false h i _[] [])as[x[b m]].
destruct(flatten false p i m[] [])as[y[d k]].
cbn[filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i(h p:prog 64)n:emitted[(i,Seq h(ticks n p))] =emitted[(i,Seq h p)].
Proof. induction n;[reflexivity|cbn[ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list(ds:list(N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as[|[i p]ds IH];[reflexivity|].
assert(Head:emitted[meter(i,p)]=emitted[(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in*;cbn[List.map filter_skip]in*.
destruct(prog_to_section(meter(i,p))), (prog_to_section(i,p)).
cbn[filter_skip]in*. rewrite IH. now inversion Head.
Qed.
Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End Qdmo.
Module Qdmp.
Import Base.
Import words.
Import sptree.
Import stackLang.
Import Qdmo.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped(x:N*prog a) :=match snd x with Seq _ _=>true|_=>Nat.eqb(bill(fst x))O end.
Lemma map_meter(f:N*prog a ->N*prog a)ds: (forall x,shaped x=true ->meter(f x)=f(meter x)) ->forallb shaped ds=true ->map meter(map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as[|x ds IH];[reflexivity|].
cbn[map forallb];rewrite Bool.andb_true_iff;intros(X&Y);now rewrite C,IH.
Qed.
Lemma on_body(f:N*prog a ->N*prog a) : (forall i p,fst(f(i,p))=i) -> (forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks(bill i)p))) ->forall x,shaped x=true ->meter(f x)=f(meter x).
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
Lemma rename_meter f ds:forallb shaped ds=true ->map meter(stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter(stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k(p:prog a)n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->map meter(map(stack_remove.prog_comp j off k)ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next(p:prog a)n k:stack_alloc.next_lab(ticks n p)k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k(p:prog a)n:stack_alloc.comp i k(ticks n p)=let '(q,l):=stack_alloc.comp i k p in(ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->map meter(map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End Qdmp.
Module Qdmq.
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
Import Qdmo Qdmp Qdmm.
Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb(fun t=>YlXG idx(fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a))t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t(p:prog a)n:comp t(ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->List.map meter(stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body(fun '(n,b)=>(n,comp_top(collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite<-RawCalls.rawCalls_eq;symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End Qdmq.
Module Qdmr.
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
Import Qa3v Qa3w.
Import Qa3x Qdmo Qdmp Qdmq Qa3q.
Definition allocated:=List.map meter StackAllocation.allocated.
Definition measured_removed:=List.map meter StackRemoval.removed.
Lemma YlXJ:List.forallb shaped RawCalls.rawCalls=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlXK:List.forallb shaped StackAllocation.allocated=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlXL:List.forallb shaped StackRemoval.removed=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile(backend.data_conf baselineBackendConfig)raw=allocated.
Proof.
unfold raw,allocated;rewrite<-StackAllocation.allocated_eq.
unfold stack_alloc.compile;rewrite List.map_app,alloc_meter by exact YlXJ;reflexivity.
Qed.
Lemma removed_eq:stack_remove.compile false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof.
unfold allocated,measured_removed;rewrite<-StackRemoval.removed_eq.
unfold stack_remove.compile;rewrite List.map_app,remove_meter by exact YlXK;reflexivity.
Qed.
Lemma renamed_eq:stack_names.compile YRG measured_removed=metered.
Proof.
unfold measured_removed,metered;rewrite<-StackNames.renamed_eq,rename_meter by exact YlXL;reflexivity.
Qed.
Lemma reachable_metered:Yajw 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F)oracle rename_oracle bm space fuel r u:let removed:=stack_namesProof.make_init YRG(fromAList measured_removed)rename_oracle s in let before:=make_init_any YJR YE4 bm space oracle false(asm.addr_offset ac)YAN(fromAList allocated)removed in discharge_these false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location oracle allocated removed ->propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->code s=fromAList metered ->compile_oracle s=(I ## (stack_names.compile YRG ## I)) ∘ rename_oracle -> ~use_alloc s -> ~use_store s -> ~use_stack s ->evaluate(Call None(inl bvl_to_bvi.InitGlobals_location)None,set_clock fuel before)=(r,u) ->r<>Some Error ->exists v,evaluate(Call None(inl 0)None,set_clock(fuel+1)s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct(YakN 6 YJR YE4 bm space YAN bvl_to_bvi.InitGlobals_location removed(asm.addr_offset ac)allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate)empty run ok)as(v&exec&trace).
rewrite<-renamed_eq in code_ok.
destruct(YakQ YRG measured_removed rename_oracle s 0(fuel+1)r v riscv_names_bijective code_ok oracle_ok alloc store stack exec)as(w&named&events).
exists w;split; [exact named|now rewrite events].
Qed.
End Qdmr.
Module Qdms.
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
Import Qa4c ExactAllocation.
Import Qa4e AllocationInit.
Import Qa4h.
  Import Qdmj.
Import Qdmo Qdmq Qdmi.
Import sptree.
Fixpoint wticks(n:nat)(p:wordLang.prog 64) :=match n with Datatypes.O=>p|Datatypes.S m=>wordLang.Seq wordLang.Tick(wticks m p)end.
Definition wmeter(x:N*(N*wordLang.prog 64)) :=let '(i,(k,p)):=x in(i,(k,wticks(bill i)p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.
Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f))Qdmq.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s:stackSem.state 64 c F) :stackSem.code s=fromAList Qdmq.raw -> (forall i,fst(snd(stackSem.compile_oracle s i))=[]) ->Yalq s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with(x:=(idx,p))in approved; [exact approved|exact L].
- intros i k p H;rewrite oracle in H;discriminate.
Qed.
Definition guest_raw_input {c F} co(s:stackSem.state 64 c F) :=stack_allocProof.make_init YXb(fromAList ds)co s.
End Qdms.
Module Qdmt.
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
  Import Qdmj.
Import Qdmb Qdmi.
Import sptree.
Definition wticks:=Qdms.wticks.
Definition wmeter(x:N*(N*wordLang.prog 64)) :=let '(i,(k,p)):=x in(i,(k,wticks(bill i)p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.
End Qdmt.
Module Qdmu.
Import Base.
Import list.
Import Qdmb Qdmt.
Open Scope N_scope.
Fixpoint lticks(k:nat)(p:loopLang.prog 64):=match k with|O=>p|S j=>loopLang.Seq loopLang.Tick(lticks j p)end.
Definition lmeter(x:N*(list N*loopLang.prog 64)) :=let '(i,(k,p)):=x in(i,(k,lticks(bill i)p)).
Definition YlXM:=List.map lmeter FrontendLoops.loops.
Definition YlXN:=List.map wmeter FrontendWords.words.
Lemma vars k p l:loopLang.acc_vars(lticks k p)l=loopLang.acc_vars p l.
Proof. induction k;auto. Qed.
Lemma comp_ticks k i args p:loop_to_word.comp_func i args(lticks k p)=Qdms.wticks k(loop_to_word.comp_func i args p).
Proof.
unfold loop_to_word.comp_func;rewrite vars.
induction k;[reflexivity|].
cbn[lticks Qdms.wticks loop_to_word.comp]. rewrite<-IHk.
destruct(loop_to_word.comp _ _ _);reflexivity.
Qed.
Lemma YlXO:loop_to_word.compile YlXM=YlXN.
Proof.
unfold YlXM,YlXN;rewrite<-FrontendWords.words_eq.
generalize FrontendLoops.loops. induction l as[|[i[args p]]l IH];[reflexivity|].
unfold loop_to_word.compile,loop_to_word.compile_prog in*.
cbn[List.map lmeter wmeter MAP];rewrite comp_ticks,IH;reflexivity.
Qed.
End Qdmu.
Module Qdmv.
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
  Import Qa3y Qa3z QdOL QdOS.
Section Entry.
Context {a:N} {B C Ffi:Type}.
Theorem weighted_aligned_entry(cost:work a->N) :forall(mc_conf:machine_config a B C) (code:list(sec a)) (coracle:N ->config*list(sec a)) (c c' :config) (asm_conf:asm_config a)bytes(ms:B)cbspace(t:asm_state a)m dm sdm i(ffi:ffi_state Ffi),mc_conf_ok mc_conf/\ (no_share_mem_inst code ->compiler_oracle_ok coracle c'.(labels) (LENGTH bytes)asm_conf mc_conf.(ffi_names)) /\ good_code(asmProps.config mc_conf.(target)) (@LN(spt N))code/\ asm_conf=asmProps.config mc_conf.(target) /\ c.(labels) =LN/\ c.(pos) =0/\ lab_to_target.compile asm_conf c code=SOME(bytes,c') /\ c'.(lab_to_target.ffi_names) =SOME mc_conf.(ffi_names) /\ good_init_state mc_conf ms bytes cbspace t m dm sdm/\ MAP(fun rec=>w2n(get_pc mc_conf.(target)ms) +entry_pc rec)c'.(shmem_extra) =DROP i(MAP w2n mc_conf.(ffi_entry_pcs)) /\ mc_conf.(mmio_info) =ZIP(GENLIST(fun index=>index+i) (LENGTH c'.(shmem_extra)),MAP(fun rec=> (nbytes rec, (Addr(addr_reg rec) (n2w(addr_off rec)), (reg rec, (n2w(exit_pc rec) +get_pc mc_conf.(target)ms)%w))))c'.(shmem_extra)) /\ no_install_or_no_share_mem code mc_conf.(ffi_names) /\ mmio_pcs_min_index mc_conf.(ffi_names) =SOME i/\ cbspace+LENGTH bytes+ffi_offset* (i+3) <dimword a/\ (forall ffis,c.(lab_to_target.ffi_names) =SOME ffis ->EVERY(fun x=> ⌜exists s,x=ExtCall s⌝)ffis) ->forall extra,filter_skip extra=filter_skip code ->forall ticks out u,let original:=make_init mc_conf ffi t m dm sdm ms extra(lab_to_target.compile asm_conf) (get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace coracle in labSem.evaluate(labSem.set_clock ticks(align_dm(align_sdm original)))=(Halt out,u) ->exists layout labs,remove_labels(init_clock c)asm_conf 0 LN(TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\ let filtered:=make_init mc_conf ffi t m dm sdm ms(filter_skip code) (compile_lab asm_conf) (get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle)in state_rel(mc_conf,(layout,(labs,get_pc mc_conf.(target)ms)))filtered t ms/\ oracle_tie mc_conf ms filtered/\ exists v,labSem.evaluate(labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u/\ YKD cost(labSem.set_clock ticks filtered)<=YKD cost(labSem.set_clock ticks(align_dm(align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre extra Erased ticks out u orig run.
destruct(YakR mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)as(layout&labs&check&machine&tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof(proj1(proj1 pre))as dim. pose proof run as whole.
change(labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u))in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct(labSem.evaluate(labSem.set_clock ticks orig))as[r v]eqn:E.
injection run as -> <-.
change(labSem.ffi(align_dm(align_sdm v)))with(labSem.ffi v).
match goal with|- exists w,labSem.evaluate(labSem.set_clock ticks ?f)=_/\ _=>assert(Rel:lab_filterProof.state_rel f orig)end.
{ split;[exists(compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro;try reflexivity. all:cbn[orig make_init labSem.pc];rewrite ?lab_filterProof.adjust_pc_0, ?Erased;try reflexivity;rewrite<-Erased;reflexivity. }
destruct(YakT _ _ _ _ _ Rel E)as(w&halt&trace). exists w. split;[exact halt|]. split;[exact trace|].
change(labSem.set_clock ticks(align_dm(align_sdm orig)))with(align_dm(align_sdm(labSem.set_clock ticks orig))).
rewrite(YkoD cost(labSem.set_clock ticks orig)dim).
exact(YkoJ cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.
End Entry.
End Qdmv.
Module Qdmw.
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
Import Qdmo.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked:labels_ok measured_sections.
Proof. split;vm_compute;reflexivity. Qed.
Lemma guest_calling_convention:EVERY(fun p=>call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute;reflexivity. Qed.
Lemma guest_entry_pc:loc_to_pc 0 0 measured_sections=Some 0.
Proof. vm_compute;reflexivity. Qed.
Lemma installed_renamed {c F} (s:labSem.state 64 c F)co save regs0:labSem.code s=measured_sections ->ptr_reg s=10 ->len_reg s=11 ->ptr2_reg s=12 ->len2_reg s=13 ->link_reg s=1 -> ~failed s -> (forall i,FST(SND(co i))=[]) ->labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in(cfg,MAP prog_to_section ps)) -> ~ (link_reg s IN save) -> (forall k i n,k IN save ->io_regs s n i k=None) -> (forall k n,k IN save ->cc_regs s n k=None) -> (forall x,x IN mem_domain s ->w2n x MOD 8=0) -> (forall x,x IN shared_mem_domain s ->w2n x MOD 8=0) ->state_rel(make_init(fromAList metered)co regs0 save s)s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H;rewrite lookup_fromAList in H. split.
+rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map,Forall_forall in A. exact(A _(ALOOKUP_In _ _ _ H)).
+rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with|- _/\ _=>split end;try assumption;try(rewrite link,len;discriminate);try(rewrite link,ptr;discriminate);try(rewrite link,len2;discriminate);try(rewrite link,ptr2;discriminate).
+intros i. destruct(co i)as[cfg[ps bs]]eqn:E. specialize(empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+rewrite cod;exact(proj1(labels_ok_imp _ guest_labels_checked)).
+unfold good_dimindex;vm_compute;auto.
Qed.
End Qdmw.
Module Qdmx.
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
  Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qa1s.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.
Import Qa40 Qa41 QmN.
Import LabPrice Qa1p Qa1r Qa43.
Local Opaque YUg Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QdOH QdOL QdOO QdOR Qdmv Qdmw Qdmo.
Definition guest_lab_start input ms:=align_dm(align_sdm(make_init(machineConfig baselineSubmission) (sourceFfi input)bootstrapEndpoint(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain ms measured_sections(lab_to_target.compile ac) (get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w 3788(fun _=>(YUg,[])))).
Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite<- Sections.sections_eq. exact erased. Qed.
  Theorem weighted_run_halts cost input ms ticks out u:Yko1 cost=true ->target_state_rel riscvTarget bootstrapEndpoint ms ->labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->Ykn2 input ms(YKD cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast&mem&ptr&dm&sdm&Hp&Hgis&Hshared&A2&A4&Ab&le&room&disj&B0&B1&B2&B3&B4&bits&names&meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok&mmio&size).
destruct YakZ as(_&F&Sh).
assert(pos:lab_to_target.pos YUg=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaNl(filter_skip Sections.sections)nativeCode YUg Yaka)as P.
change(lab_to_target.pos YaNl)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YUg,[])) (labels YUg) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YUg,[]))YaNl YUg ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];split;[intros;exact oracle|];split;[exact YakX|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact Yaka|];split;[exact F|];split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];split;[rewrite Sh;exact mmio|];split;[right;exact YakY|];split;[exact baseline_mmio_min_index|];split;[exact size|];intros ffis Eq;discriminate Eq)measured_sections filtered_same ticks out u run)as(layout&labs&check&machine&tie&v&halt&trace&light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _=>set(st:=s)in*;set(p:=pc)in*;set(aa:=a)in*end.
pose proof(Ykny cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine)) (Yko2 cost layout labs checked check))as covered.
destruct(Yko9 cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt ltac:(discriminate)mc aa ms eq_refl(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps&ms' &B&done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qdmx.
Module Qdmy.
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
Import Qa3p Qa3x.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa43.
Import HostMemory.
Import Artifacts.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qdmo Qdmw Qdmx.
Local Opaque metered measured_sections.
Definition named_start input ms:=stack_to_labProof.make_init(fromAList metered)stack_oracle(MAP(stack_names.find_name YRG) [2;3;4])Yakb(guest_lab_start input ms).
Lemma named_start_related input ms:stack_to_labProof.state_rel(named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed;try reflexivity;try discriminate.
- change(~(1 IN Yakb)). unfold Yakb;rewrite<-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
Qed.
Lemma named_entry_location input ms:loc_to_pc 0 0(labSem.code(guest_lab_start input ms))=Some(pc(guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End Qdmy.
Module Qdmz.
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
Import Qa45 Qdmx.
Theorem guest_memory_setup input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->stack_to_labProof.memory_assumption YRG bitmaps 0(guest_lab_start input ms).
Proof.
intros R. destruct bootstrap_endpoint_heap_registers as(_&H11&H12&H13).
destruct R as(_&Hpc&_). rewrite bootstrap_endpoint_pc in Hpc.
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
replace(baselineDataDomain INTER(fun w=>byte_aligned w))with(((fun w:word 64=>byte_aligned w)INTER baselineBitmapByteDomain)UNION(baselineHeapStackDomain INTER(fun w=>byte_aligned w))).
2: { exact(rearrange baselineHeapStackDomain baselineBitmapByteDomain byte_aligned). }
apply pan_to_targetProof.STAR_same_memory;[apply baseline_bitmap_installed_separation|exact Yakd|].
apply Yakc,baseline_bitmap_heap_stack_disjoint.
Qed.
End Qdmz.
Module Qdn0.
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
Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa43 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa45 Qa4h.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Local Opaque bitmaps.
Import Qdmo Qdmx Qdmy Qdmq Qdms Qdmr.
Local Opaque metered ds measured_removed allocated.
Lemma checked_guest_stack:stack_to_labProof.good_code YAN ds.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms:=stack_namesProof.make_init YRG(fromAList measured_removed)stack_oracle(named_start input ms).
Lemma named_discharge input ms:stack_removeProof.discharge_these false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location stack_oracle allocated(removed_start input ms).
Proof.
pose proof(stack_to_labProof.initialization_discharge YRG(backend.data_conf baselineBackendConfig)false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location ds stack_oracle(fromAList metered)stack_oracle Yakb(guest_lab_start input ms)checked_guest_stack)as D.
assert(saved:EVERY(fun r=>@bool_decide(stack_names.find_name YRG(r+YAN-2)IN Yakb) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as[<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize(D ltac:(intros;repeat split;reflexivity)ltac:(vm_compute;discriminate)ltac:(vm_compute;discriminate)riscv_names_bijective saved).
rewrite Qdmq.raw_eq,Qdmr.allocated_eq in D.
unfold removed_start,named_start. rewrite<-Qdmr.removed_eq. exact D.
Qed.
Import Qdmz.
Lemma removed_memory_setup input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->stack_removeProof.propagate_these(removed_start input ms)bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates; [exact riscv_names_bijective|right;reflexivity|exact(guest_memory_setup input ms R)].
Qed.
Definition allocated_start input ms:=stack_removeProof.make_init_any YJR YE4 bitmaps 0 stack_oracle false(asm.addr_offset ac)YAN(fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms:=guest_raw_input stack_oracle(allocated_start input ms).
Definition word_oracle(_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) := ((LENGTH bitmaps,YUg),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->stack_to_labProof.full_make_init(backend.stack_conf baselineBackendConfig)YXb YE4 YAN(asm.addr_offset ac)bitmaps ds(guest_lab_start input ms)Yakb 0 stack_oracle= (compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold YXb. rewrite Qdmq.raw_eq,Qdmr.allocated_eq.
change(stack_to_lab.jump(backend.stack_conf baselineBackendConfig))with false.
fold YJR.
fold YE4 YAN.
assert(cd:stack_remove.compile false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location allocated=measured_removed)by exact Qdmr.removed_eq.
rewrite cd.
fold YRG. rewrite Qdmr.renamed_eq.
change(stack_removeProof.make_init_opt YJR YE4 bitmaps 0 stack_oracle false(asm.addr_offset ac)YAN(fromAList allocated) (removed_start input ms)=Some v)in opt.
match goal with|- (stack_allocProof.make_init _ _ _(stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _(stack_namesProof.make_init _ _ ?o2(stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) =_=>change o1 with stack_oracle;change o2 with stack_oracle;change o3 with stack_oracle;assert(E:rs=MAP(stack_names.find_name YRG) [2;3;4])by(vm_compute;reflexivity);try rewrite E end.
fold(named_start input ms). fold(removed_start input ms).
refine(f_equal(fun x=> (compiled_stack_start input ms,x))_). change(stack_removeProof.make_init_opt YJR YE4 bitmaps 0 stack_oracle false(asm.addr_offset ac)YAN(fromAList allocated) (removed_start input ms)=Some(allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->comp_semantics.init_state_ok ac CompilerConfig.regs(compiled_stack_start input ms)word_oracle.
Proof.
intro R. eapply(stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps(List.tl bitmaps)word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact(concrete_full_init input ms R)].
Qed.
End Qdn0.
Module Qdn1.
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
Import Qdmx Qdn0.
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
End Qdn1.
Module Qdn2.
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
Import Qdms Qdmq.
Definition stack_result:= (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions:EVERY(fun '(n,(m,prg)) =>wordConvs.flat_exp_conventions prg&&wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)measured_words.
Proof. vm_compute;reflexivity. Qed.
End Qdn2.
Module Qdn3.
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
Import Qdmq Qdms Qdn0 Qdn2.
Definition compiled_word_start input ms:=comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList measured_words)word_oracle.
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
Local Opaque allocated_start.
Lemma raw_input_code {c F} co(s:stackSem.state 64 c F) :stackSem.code(guest_raw_input co s)=fromAList ds.
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :state_rel.state_rel ac CompilerConfig.regs 0 0(compiled_word_start input ms) (compiled_stack_start input ms) []0.
Proof.
unfold compiled_word_start. apply Yam0.
rewrite stack_result_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact(initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite(installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert(E:fst Stack.stackResult=Artifacts.bitmaps)by(vm_compute;reflexivity).
change(isPREFIX(fst Stack.stackResult)Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End Qdn3.
Module Qdn4.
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
Import Qa4j.
Import Qdmt Qdn0 Qdn3.
Definition compiled_word_start input ms:=comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList measured_words)word_oracle.
End Qdn4.
Module Qdn5.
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
Import Qa4m Qdn0 Qdn1.
Lemma installed_heap input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :let s:=allocated_start input ms in FLOOKUP(stackSem.store s)stackLang.CurrHeap=Some(Word(n2w sourceBase)) /\ stackSem.mdomain s=Yam1/\ stackSem.sh_mdomain s=stackSem.sh_mdomain(removed_start input ms) /\ (forall a,a IN Yam1 ->stackSem.memory s a=stackSem.memory(removed_start input ms)a).
Proof.
intros s. set(s2:=removed_start input ms).
pose proof(named_discharge input ms)as HD.
pose proof(removed_memory_setup input ms R)as HP.
pose proof(pan_to_targetProof.init_code_pre_from_initialization _ _ _ _ _ _ _ _ _ _ _ HD HP)as Pre.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj HD HP))as(v&opt&_).
destruct HD as(HEv&HOrc&HCo&HCd&Hsp8&HOne&HSaved&HNoStack&HNoStore&HNoAlloc&HMaxHeap).
assert(CR:stack_removeProof.code_rel false(addr_offset ac)YAN(fromAList Qdmr.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert(Err:lookup stack_remove.stack_err_lab(stackSem.code s2)=Some(stack_remove.halt_inst(n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof(stack_removeProof.init_code_thm YJR YE4 YAN bitmaps 0 s2 false(addr_offset ac) (fromAList Qdmr.allocated)stack_oracle(conj Pre(conj CR(conj HCo(conj HOrc(conj Err HMaxHeap))))))as Facts.
fold s2 in Facts,opt.
destruct(stackSem.evaluate(stack_remove.init_code YJR YE4 YAN,s2))as[[res|]t]eqn:E;[contradiction|].
destruct Facts as((w2&w3&w4&R2&A2&O2&R4&A4&L24&O4&O3&R3) &Rel&F&Init&Md&Sh&Mem).
assert(ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn[THE wordSem.theWord]in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert(bound:=O3 ltac:(repeat split;vm_compute;reflexivity||discriminate)).
set(red:=stack_removeProof.init_reduce YJR false(addr_offset ac)YAN(fromAList Qdmr.allocated)bitmaps 0 stack_oracle t).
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
End Qdn5.
Module Qdn6.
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
Import Qa4n Qdmu Qdmq Qdmx Qdn0 Qdn1 Qdn4 Qdn5.
Definition metered_initial input mem k target_mem:=let s:=YalM input mem k target_mem in @loopSem.mk_state 64 HostMemory(loopSem.locals s) (loopSem.globals s) (loopSem.memory s) (loopSem.mdomain s) (loopSem.sh_mdomain s)k(fromAList YlXM) (loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList YlXM)(fromAList YlXN).
Proof.
intros i args p L;split.
- rewrite<-YlXO;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY(fun f=>ALL_DISTINCT(fst(snd f)))YlXM)by(vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem(w:wordSem.state 64 c HostMemory)len:let s:=metered_initial input mem(wordSem.clock w) (wordSem.memory w)in wordSem.mdomain w=loopSem.mdomain s ->wordSem.sh_mdomain w=loopSem.sh_mdomain s ->wordSem.be w=loopSem.be s ->wordSem.ffi w=loopSem.ffi s ->FLOOKUP(wordSem.store w)stackLang.CurrHeap=Some(Word(loopSem.base_addr s)) ->FLOOKUP(wordSem.store w)stackLang.HeapLength=Some(Word len) ->loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->wordSem.code w=fromAList YlXN ->loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad;discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms:=wordSem.set_code(fromAList YlXN) (compiled_word_start input ms).
Lemma initial_fields {c F} co(s:stackSem.state 64 c F) :let t:=Qdms.guest_raw_input co s in stackSem.mdomain t=stackSem.mdomain s/\ stackSem.sh_mdomain t=stackSem.sh_mdomain s/\ stackSem.memory t=stackSem.memory s/\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :crep_to_loopProof.mem_rel Y7V(wordSem.memory(unoptimized_word_start input ms)) (crepSem.memaddrs(YF9 input Y7V)).
Proof.
destruct(installed_heap input ms R)as(_&_&_&M).
intros a H;rewrite<- Yam4 in H.
change(packedWordMemory installedMemory a=stackSem.memory(Qdms.guest_raw_input stack_oracle(allocated_start input ms))a).
rewrite(proj1(proj2(proj2(initial_fields stack_oracle(allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel(metered_initial input Y7V(wordSem.clock w) (wordSem.memory w))w.
Proof.
intros w;apply(guest_word_state_rel _ _ _(n2w 1944059904*bytes_in_word)%w).
all:pose proof(initial_fields stack_oracle(allocated_start input ms))as(Md&Sd&Sm&St).
- change(stackSem.mdomain(Qdms.guest_raw_input stack_oracle(allocated_start input ms))=crepSem.memaddrs(YF9 input Y7V)).
rewrite Md,(proj1(proj2(installed_heap input ms R)));apply Yam4.
- change(stackSem.sh_mdomain(Qdms.guest_raw_input stack_oracle(allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1(proj2(proj2(installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change(stackSem.be(compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof(pan_to_targetProof.full_make_init_be(backend.stack_conf baselineBackendConfig)YXb YE4 YAN(addr_offset ac)bitmaps Qdmq.ds(guest_lab_start input ms)Yakb 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(stackSem.ffi(compiled_stack_start input ms)=sourceFfi input).
pose proof(stack_to_labProof.full_make_init_ffi(backend.stack_conf baselineBackendConfig)YXb YE4 YAN(addr_offset ac)bitmaps Qdmq.ds(guest_lab_start input ms)Yakb 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(FLOOKUP(stackSem.store(Qdms.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_heap input ms R)).
- change(FLOOKUP(stackSem.store(Qdms.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_limits input ms R)).
- change((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End Qdn6.
Module Qdn7.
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
Import Qa47 Qa48.
Local Open Scope fmap_scope.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee(n:funname):nat:=if bool_decide(n=strlit "bswap64")then 3%nat else if bool_decide(n=strlit "st_le32")then 1%nat else if bool_decide(n=strlit "st_be32")then 1%nat else if bool_decide(n=strlit "u256_from_word")then 1%nat else if bool_decide(n=strlit "u256_is_zero")then 3%nat else if bool_decide(n=strlit "u256_bit")then 1%nat else if bool_decide(n=strlit "u256_add_carry")then 2%nat else if bool_decide(n=strlit "u256_add")then 3%nat else if bool_decide(n=strlit "u256_sub")then 9%nat else if bool_decide(n=strlit "mul64x64")then 5%nat else if bool_decide(n=strlit "u256_mul")then 6%nat else if bool_decide(n=strlit "u256_mul_full")then 20%nat else if bool_decide(n=strlit "u256_divmod")then 1%nat else if bool_decide(n=strlit "u256_div")then 1%nat else if bool_decide(n=strlit "u256_to_be32")then 1%nat else if bool_decide(n=strlit "sha256_block")then 326%nat else if bool_decide(n=strlit "sha256_pair")then 535%nat else if bool_decide(n=strlit "keccak_f1600")then 1210%nat else if bool_decide(n=strlit "htab_item")then 3%nat else if bool_decide(n=strlit "fp_mul")then 98%nat else if bool_decide(n=strlit "fp_sqr")then 65%nat else if bool_decide(n=strlit "mod_half")then 2%nat else if bool_decide(n=strlit "fn_mul")then 2%nat else if bool_decide(n=strlit "ec_double")then 4%nat else if bool_decide(n=strlit "ec_add_affine")then 5%nat else if bool_decide(n=strlit "lst_push")then 1%nat else if bool_decide(n=strlit "stack_pop")then 1%nat else if bool_decide(n=strlit "rmd_f")then 6%nat else if bool_decide(n=strlit "blake2_g")then 5%nat else if bool_decide(n=strlit "p256_fp_mul")then 95%nat else if bool_decide(n=strlit "p256_fp_sqr")then 51%nat else if bool_decide(n=strlit "p256_ec_double")then 4%nat else if bool_decide(n=strlit "p256_ec_add_affine")then 5%nat else if bool_decide(n=strlit "fq_mul")then 175%nat else if bool_decide(n=strlit "bls_fp_add_raw")then 3%nat else if bool_decide(n=strlit "bls_fp_sub_raw")then 4%nat else if bool_decide(n=strlit "bls_fp_add")then 2%nat else if bool_decide(n=strlit "bls_fp_sub")then 4%nat else if bool_decide(n=strlit "bls_fp_mul")then 108%nat else if bool_decide(n=strlit "bls_fp_shr1")then 2%nat else if bool_decide(n=strlit "bls_fp_half_can")then 4%nat else if bool_decide(n=strlit "bls_fp_from_be48")then 8%nat else if bool_decide(n=strlit "fp2_set_one")then 5%nat else if bool_decide(n=strlit "fp2_add")then 6%nat else if bool_decide(n=strlit "fp2_mul")then 5%nat else if bool_decide(n=strlit "fp2_mul_xi")then 3%nat else if bool_decide(n=strlit "fp2_scale")then 5%nat else if bool_decide(n=strlit "fp6_sub")then 1%nat else if bool_decide(n=strlit "g1_add")then 3%nat else if bool_decide(n=strlit "withdrawal_rlp_len")then 7%nat else O.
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
destruct(Qa48.source_block_simulation p b P(charge s)r(charge u)t ctx l(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval:forall(s:crepSem.state a F) (e:crepLang.exp a)v t ctxt tmp l p le ntmp nl,crepSem.eval s e=SOME v/\ state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\ locals_rel ctxt l(crepSem.locals s) (locals t) /\ compile_exp ctxt tmp l e= (p, (le, (ntmp,nl))) /\ vmax ctxt<tmp ->exists ck st,evaluate(nested_seq p,set_clock(clock t+ck)t) = (NONE,st) /\ eval st le=SOME(wlab_wloc v) /\ state_rel s st/\ mem_rel(crepSem.memory s) (memory st) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals st) /\ code_rel ctxt(crepSem.code s) (code st) /\ locals_rel ctxt nl(crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval(charge s)e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End Qdn7.
Module Qdn8.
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
Import Qdn7 Qdmu.
Definition YlXP:=List.map(fun '(f,(ns,p))=>(f,(ns,cticks(entry_fee f)p)))FrontendCrep.crep.
Definition YlXQ:=crep_to_loop.compile_prog(ISA riscv_config)YlXP.
Lemma YlXR:loop_to_word.compile YlXQ=YlXN.
Proof. vm_compute;reflexivity. Qed.
End Qdn8.
Module Qdn9.
Import Base.
Import sptree alist.
Import list.
Import wordLang word_depth.
Import Qdmb Qdmt.
Open Scope N_scope.
Definition table:=spt(N*prog 64).
Definition charges(u v:table):Prop:=forall i,lookup i v=option_map(fun '(n,p)=>(n,wticks(bill i)p)) (lookup i u).
Lemma loaded:charges(fromAList WordPipeline.optimized)(fromAList measured_words).
Proof.
unfold charges,measured_words;intro i;rewrite !lookup_fromAList.
generalize WordPipeline.optimized. induction l as[|[j[n p]]l IH];[reflexivity|].
cbn[List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma deleted u v d:charges u v ->charges(delete d u)(delete d v).
Proof. intros H i;rewrite !lookup_delete,H;destruct(decide _);reflexivity. Qed.
Lemma YlXS u i ns m k p:call_graph u i ns m(wticks k p)=call_graph u i ns m p.
Proof.
destruct(@call_graph_eqns 64)as(A&_&_&_&_&_&_&L).
induction k;[reflexivity|].
cbn[wticks Qdms.wticks];rewrite A,IHk. specialize(L u i ns m Tick);cbn beta iota in L;rewrite L.
unfold mk_Branch;repeat destruct(decide _);congruence.
Qed.
Lemma YlXT m(u v:table)i ns p:charges u v ->call_graph v i ns m p=call_graph u i ns m p.
Proof.
destruct(@call_graph_eqns 64)as(A&B&C&D&E&F&G&L).
remember(size u)as x;revert u v i ns p Heqx.
induction x as[x IH]using(well_founded_induction N.lt_wf_0).
intros u v i ns p X H;remember(m-LENGTH ns)as y;revert ns i p Heqy.
induction y as[y J]using(well_founded_induction N.lt_wf_0).
intros ns i p Y.
induction p using wordConvs.prog_nested_ind;try solve[rewrite !A||rewrite !B||rewrite !D||rewrite !E||rewrite !F||rewrite !G;congruence];try solve[match goal with|- call_graph _ _ _ _ ?t=_=>exact(eq_trans(L v i ns m t)(eq_sym(L u i ns m t)))end].
rewrite !C. destruct dest as[d|];[|reflexivity].
rewrite H. destruct(lookup d u)as[[w b]|]eqn:U;[|reflexivity]. cbn[option_map].
destruct ret as[[z[z1[cont[j k]]]]|].
- assert(S:call_graph(delete d v)d[d]m b=call_graph(delete d u)d[d]m b).
{ refine(IH(size(delete d u))_ _ _ _ _ _ eq_refl(deleted _ _ d H)).
rewrite X,size_delete;destruct(decide(lookup d u=None));[congruence|].
pose proof(lookup_size _ _ _ U);lia. }
destruct h as[[z2[eh[j2 k2]]]|];cbn beta iota zeta in*;rewrite ?Bool.andb_false_r,YlXS,S;repeat match goal with Eq:call_graph v _ _ _ _=_|- _=>rewrite Eq end;reflexivity.
- destruct(LENGTH ns<? m)eqn:K;[|reflexivity].
apply N.ltb_lt in K. assert(Lt:m-LENGTH(d::ns)<y). 2:{ rewrite YlXS,(J _ Lt _ d b eq_refl);reflexivity. }
unfold LENGTH in*;cbn[length];lia.
Qed.
Lemma YlXU i:full_call_graph i(fromAList measured_words)=full_call_graph i(fromAList WordPipeline.optimized).
Proof.
assert(Q:size(fromAList measured_words)=size(fromAList WordPipeline.optimized))by(vm_compute;reflexivity).
unfold full_call_graph;rewrite Q,(loaded i).
destruct(lookup i(fromAList WordPipeline.optimized))as[[k p]|];[|reflexivity].
cbn[option_map];rewrite YlXS, (YlXT _ _ _ _ _ _ loaded);reflexivity.
Qed.
End Qdn9.
Module QdnA.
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
Context {a:N} {c ffi_t:Type}.
Local Abbreviation state:= (state a c ffi_t).
Local Abbreviation compile_fun:= (c ->list(N* (N*prog a)) ->option(list word8* (list(word a) *c))).
Definition YlXV(len:N)(prog prog':wordLang.prog a) :=forall st:state,domain(locals st) =set(even_list len) ->gc_fun_const_ok(gc_fun st) ->exists perm',let '(res,rst) :=evaluate(prog,set_permute perm' st)in if bool_decide(res=SOME Error)then True else let '(res',rcst) :=evaluate(prog',st)in res=res' /\ word_state_eq_rel rst rcst/\ match res with|NONE=>True|SOME(Break _) =>True|SOME(Continue _) =>True|SOME _=>locals rst=locals rcst end.
Definition code_rel(src dst:num_map(N*prog a)) :=forall i n p,lookup i src=Some(n,p) ->exists q,lookup i dst=Some(n,q) /\ YlXV n p q/\ no_install q/\ no_alloc q.
Lemma YlXW(st:state)l o1 o' x args prog locsize:code_rel(code st)l ->find_code o1(add_ret_loc o' x) (code st) (state_stack_size st) =SOME(args, (prog,locsize)) ->exists q,YlXV(LENGTH args)prog q/\ (no_install q/\ no_alloc q) /\ find_code o1(add_ret_loc o' x)l(state_stack_size st) =SOME(args, (q,locsize)).
Proof.
intros Hc Hf. destruct o1 as[p|];unfold find_code in*.
- destruct(lookup p(code st))as[[ar e]|]eqn:E; [|discriminate].
destruct(LENGTH(add_ret_loc o' x) =? ar)eqn:El; [|discriminate]. injection Hf as<- <- <-.
destruct(Hc _ _ _ E)as(q&Hl&Sim&K). apply N.eqb_eq in El.
exists q;split;[rewrite El;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El,N.eqb_refl. reflexivity.
- destruct(bool_decide(add_ret_loc o' x= []))eqn:Eb; [discriminate|].
destruct(LAST(add_ret_loc o' x))as[w|loc n]eqn:Ela; [discriminate|].
destruct(n=? 0); [|discriminate].
destruct(lookup loc(code st))as[[ar e]|]eqn:E; [|discriminate].
destruct(LENGTH(add_ret_loc o' x) =? ar+1)eqn:El; [|discriminate]. injection Hf as<- <- <-.
destruct(Hc _ _ _ E)as(q&Hl&Sim&K). apply N.eqb_eq in El.
assert(Hne:add_ret_loc o' x<> [])by(intros H;assert(Hb:bool_decide(add_ret_loc o' x= []) =true)by(apply bool_decide_spec,H);congruence).
assert(Hfl:LENGTH(FRONT(add_ret_loc o' x)) =ar)by(pose proof(LENGTH_FRONT_succ _ Hne);lia).
exists q;split;[rewrite Hfl;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El,N.eqb_refl. reflexivity.
Qed.
Local Definition nrel(cc:compile_fun) (rst rst1:state) :Prop:=code_rel(code rst) (code rst1) /\ domain(code rst) =domain(code rst1) /\ rst1=tgo cc(code rst1) (compile_oracle rst)rst.
Lemma nrel_intro cc l(st s' :state) :code s' =code st ->compile_oracle s' =compile_oracle st ->code_rel(code st)l ->domain(code st) =domain l ->nrel cc s' (tgo cc l(compile_oracle st)s').
Proof.
intros Hc Ho Hr Hd. unfold nrel. cbn[code tgo set_compile set_compile_oracle set_code].
rewrite Hc,Ho. auto.
Qed.
Lemma nrel_tc cc(s1 s2:state)t k:nrel cc s1 s2 ->nrel cc(set_termdep t(set_clock k s1)) (set_termdep t(set_clock k s2)).
Proof. intros(H1&H2&H3). split; [exact H1|split; [exact H2|]]. rewrite H3 at 1. reflexivity. Qed.
Lemma nrel_code cc(s1 s2:state) :nrel cc s1 s2 ->s2=tgo cc(code s2) (compile_oracle s1)s1.
Proof. intros(_&_&H). exact H. Qed.
Lemma nrel_f cc(s1 s2:state) (f:state ->state) : (forall s,code(f s) =code s) -> (forall s,compile_oracle(f s) =compile_oracle s) -> (forall l' o' s,f(tgo cc l' o' s) =tgo cc l' o' (f s)) ->nrel cc s1 s2 ->nrel cc(f s1) (f s2).
Proof.
intros Hc Ho Ht(H1&H2&H3). set(L:=code s2)in*. rewrite H3,Ht. unfold nrel.
cbn[code tgo set_compile set_compile_oracle set_code]. rewrite Hc,Ho. auto.
Qed.
Lemma nrel_flush cc b(s1 s2:state) :nrel cc s1 s2 ->nrel cc(flush_state b s1) (flush_state b s2).
Proof. apply nrel_f; [destruct b;reflexivity..|intros;apply tgo_flush_state]. Qed.
Lemma nrel_set_locals cc e(s1 s2:state) :nrel cc s1 s2 ->nrel cc(set_locals e s1) (set_locals e s2).
Proof. apply nrel_f; [reflexivity..|intros;apply tgo_set_locals]. Qed.
Local Definition NI(st:state) (p:prog a) :Prop:=no_install p/\ no_alloc p/\ no_install_code(code st) /\ no_alloc_code(code st).
Local Definition ni_goal(x:prog a*state) :Prop:=forall l cc,code_rel(code(snd x))l ->domain(code(snd x)) =domain l ->compile(snd x) =cc ->gc_fun_const_ok(gc_fun(snd x)) ->NI(snd x) (fst x) ->exists perm',let '(res,rst) :=evaluate(fst x,set_permute perm' (snd x))in if bool_decide(res=SOME Error)then True else let '(res1,rst1) :=evaluate(fst x,tgo cc l(compile_oracle(snd x)) (snd x))in res1=res/\ nrel cc rst rst1.
Ltac cs_const:=unfold set_var,set_vars,unset_var,set_store,flush_state,dec_clock,set_fp_var in*;cbn[code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];first[reflexivity|match goal with|E:inst _ _=SOME _|- _=>pose proof(inst_const_full _ _ _ E) |E:mem_store _ _ _=SOME _|- _=>pose proof(mem_store_const _ _ _ _ E) |E:jump_exc _=SOME _|- _=>pose proof(jump_exc_const _ _ _ E) |E:alloc _ _ _=_|- _=>pose proof(alloc_code_gc_fun_const _ _ _ _ _ E) |E:share_inst _ _ _ _=_|- _=>pose proof(share_inst_const _ _ _ _ _ _ E)end;tauto].
Ltac bd_simp:=repeat match goal with| |- context[@bool_decide(?u= ?v) ?d] =>first[replace(@bool_decide(u=v)d)with false by(symmetry;apply Bool.not_true_iff_false;intros Hbd;apply bool_decide_spec in Hbd;discriminate) |replace(@bool_decide(u=v)d)with true by(symmetry;apply bool_decide_spec;reflexivity) ]end.
Ltac cs_loop:=repeat first[progress bd_simp;cbn beta iota zeta|match goal with| |- context[match ?x with _=>_ end] =>lazymatch x with|context[tgo] =>fail|context[evaluate] =>fail|context[match _ with _=>_ end] =>fail|_=>let E:=fresh "E" in destruct x eqn:E;cbn[PAIR_MAP OPTION_MAP I]in*;autorewrite with tgo_db wdp end end].
Ltac cs_cases:=repeat match goal with|E: ?X= ?v|- _=>lazymatch v with|true=>idtac|false=>idtac|SOME _=>idtac|NONE=>idtac end;lazymatch goal with|- context[X] =>idtac end;rewrite E;cbn beta iota zeta end.
Ltac cs_go st stt Hsrc E1 F1:=rewrite(evaluate_eqn _(set_permute _ st)), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];autorewrite with tgo_db wdp;cs_cases;autorewrite with tgo_db wdp;rewrite !fix_clock_evaluate,Hsrc;fold stt;rewrite E1, ?F1;autorewrite with tgo_db wdp;cs_cases;cbn beta iota zeta.
Ltac ni_fin:=cbn beta iota zeta;bd_simp;cbn beta iota zeta;first[exact Logic.I|match goal with|- (if ?b then True else _) =>destruct b; [exact Logic.I|]end;split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] |split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].
Ltac ni_simple st:=exists(permute st);rewrite rm_perm;rewrite(evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];autorewrite with tgo_db;repeat match goal with| |- context[match ?x with _=>_ end] =>lazymatch x with|context[tgo] =>fail|context[match _ with _=>_ end] =>fail|_=>let E:=fresh "E" in destruct x eqn:E;cbn[PAIR_MAP OPTION_MAP I]in*;autorewrite with tgo_db end end;cbn[PAIR_MAP OPTION_MAP I];first[exact Logic.I|split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].
Ltac ni_err st:=exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];autorewrite with tgo_db;bd_simp;cs_cases;autorewrite with tgo_db;ni_fin.
Ltac ni_prog:=first[assumption|match goal with H:no_install ?p/\ no_alloc ?p|- _=>first[exact(proj1 H) |exact(proj2 H)]end|match goal with H:NI _ _|- _=>let Hi:=fresh in let Ha:=fresh in destruct H as(Hi&Ha&_);unfold no_install,no_alloc in*;cbn[not_created_subprogs]in Hi,Ha;tauto end].
Ltac ni_code:=cbn[code set_var set_vars set_locals set_permute set_termdep set_clock dec_clock call_env set_stack_max set_locals_size];repeat(match goal with H:code ?X=code ?Y|- context[code ?X] =>progress rewrite H end);match goal with H:NI _ _|- _=>first[exact(proj1(proj2(proj2 H))) |exact(proj2(proj2(proj2 H))) ]end.
Ltac ni_tac:=cbn[fst snd];unfold NI;split; [ni_prog|split; [ni_prog|split;ni_code]].
Theorem ni_main:forall x,ni_goal x.
Proof.
intros x;induction x as[[p st]IH]using(well_founded_induction eval_lt_wf).
unfold ni_goal. intros l cc Hcr Hdom Hcomp Hgc Hni. cbn[fst snd]in*.
destruct p.
all:try(ni_simple st;fail).
 
- destruct(termdep st=? 0)eqn:Et.
{ exists(permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Et. cbn. exact Logic.I. }
set(st' :=set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a)st)).
assert(Hlt:eval_lt(p,st') (MustTerminate p,st))by(unfold eval_lt,st';cbn;apply N.eqb_neq in Et;left;lia).
destruct(IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
autorewrite with tgo_db. cbn[termdep set_permute]. rewrite Et.
change(set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a) (set_permute perm st)))with(set_permute perm st').
change(tgo cc l((compile_oracle st)) (set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a)st)))with(tgo cc l((compile_oracle st'))st').
destruct(evaluate(p,set_permute perm st'))as[r1 s1]eqn:E1.
destruct(bool_decide(r1=SOME Error))eqn:Eb.
{ destruct(bool_decide(r1=SOME TimeOut));cbn beta iota zeta; [exact Logic.I|]. rewrite Eb. exact Logic.I. }
destruct(evaluate(p,tgo cc l((compile_oracle st'))st'))as[r2 s2]eqn:E2. destruct H as[->Hs].
destruct(bool_decide(r1=SOME TimeOut));cbn beta iota zeta; [exact Logic.I|]. rewrite Eb.
split; [reflexivity|]. apply nrel_tc,Hs.
 
- rename o into ret,o0 into dest,l0 into args,o1 into hdl.
destruct(get_vars args st)as[xs|]eqn:Egv; [|ni_err st].
destruct(bad_dest_args dest args)eqn:Ebd; [ni_err st|].
destruct(find_code dest(add_ret_loc ret xs) (code st) (state_stack_size st))as[[args1[prog ss]]|]eqn:Efc; [|ni_err st].
destruct(YlXW st l _ _ _ _ _ _ Hcr Efc)as(prog' &Hsnd&Hnp&Efc').
destruct ret as[[rn[names[rh[l1 l2]]]]|].
2: {
destruct hdl as[hh|]; [ni_err st|].
destruct(clock st=? 0)eqn:Ec0; [ni_err st|].
set(stt:=call_env args1 ss(dec_clock st)).
assert(Hlt:eval_lt(prog',stt) (Call NONE dest args NONE,st))by(unfold eval_lt,stt,call_env,dec_clock;cbn;apply N.eqb_neq in Ec0;right;split; [reflexivity|left;lia]).
destruct(IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
change(compile_oracle stt)with(compile_oracle st)in H1.
destruct(Hsnd(set_permute perm1 stt)ltac:(apply domain_fromList2_even)Hgc)as[perm2 H2].
rewrite set_permute_set_permute in H2.
destruct(evaluate(prog,set_permute perm2 stt))as[r0 s1]eqn:E2.
destruct(bool_decide(r0=SOME Error))eqn:Eb0.
{ exists perm2. rewrite(evaluate_eqn _(set_permute perm2 st)). cbn[evaluate_body]. autorewrite with wdp.
rewrite Egv,Ebd,Efc. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm2(dec_clock st)))with(set_permute perm2 stt). rewrite E2.
apply bool_decide_spec in Eb0. subst r0. cbn. exact Logic.I. }
destruct(evaluate(prog',set_permute perm1 stt))as[r c1]eqn:E1.
destruct H2 as(<- &Hw&Hloc).
rewrite Eb0 in H1.
destruct(evaluate(prog',tgo cc l((compile_oracle st))stt))as[r1 t1]eqn:F1. destruct H1 as[->Hs].
destruct(bad_fun_return r0)eqn:Ebf.
{ exists perm2. rewrite(evaluate_eqn _(set_permute perm2 st)). cbn[evaluate_body]. autorewrite with wdp.
rewrite Egv,Ebd,Efc. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm2(dec_clock st)))with(set_permute perm2 stt). rewrite E2,Ebf.
cbn beta iota zeta. rewrite(bdt(SOME(@Error a) =SOME Error)eq_refl). exact Logic.I. }
assert(Hl1:locals s1=locals c1)by(destruct r0 as[[]|];cbn in Ebf;try discriminate;exact Hloc).
pose proof(permute_swap_lemma prog(set_permute perm2 stt) (permute c1))as Hsw. rewrite E2 in Hsw.
destruct(Hsw ltac:(intros E;rewrite E in Eb0;rewrite(bdt(SOME(@Error a) =SOME Error)eq_refl)in Eb0;discriminate))as[perm3 E3]. rewrite set_permute_set_permute, (wser_locals_perm _ _ Hw Hl1)in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
autorewrite with wdp tgo_db.
rewrite Egv,Ebd,Efc,Efc'. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm3(dec_clock st)))with(set_permute perm3 stt). rewrite E3.
change(call_env args1 ss(tgo cc l((compile_oracle st)) (dec_clock st)))with(tgo cc l((compile_oracle st))stt).
rewrite F1,Ebf. cbn beta iota zeta. rewrite Eb0. split; [reflexivity|exact Hs]. }
  pose proof(evaluate_eqn(Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl)st)as EE.
cbn[evaluate_body]in EE. rewrite Egv,Ebd,Efc in EE. cbn beta iota zeta in EE.
match type of EE with _= (if ?b then _ else _) =>destruct b eqn:Ech end; [ni_err st|]. clear EE.
destruct(cut_envs names(locals st))as[envs|]eqn:Ecut; [|ni_err st].
destruct(clock st=? 0)eqn:Ec0; [ni_err st|].
set(stt:=call_env args1 ss(push_env envs hdl(dec_clock st))).
destruct(ce_facts args1 ss envs hdl(dec_clock st))as(Hc_code&Hc_comp&Hc_or&Hc_gc&Hc_clk&Hc_td&Hc_loc).
fold stt in Hc_code,Hc_comp,Hc_or,Hc_gc,Hc_clk,Hc_td,Hc_loc.
cbn[code compile compile_oracle gc_fun clock termdep dec_clock set_clock]in Hc_code,Hc_comp,Hc_or,Hc_gc,Hc_clk,Hc_td.
assert(Hlt:eval_lt(prog',stt) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl,st))by(unfold eval_lt;cbn[fst snd];rewrite Hc_clk,Hc_td;apply N.eqb_neq in Ec0;right;split; [reflexivity|left;lia]).
destruct(IH _ Hlt l cc ltac:(cbn[snd];rewrite Hc_code;exact Hcr)ltac:(cbn[snd];rewrite Hc_code;exact Hdom)ltac:(cbn[snd];rewrite Hc_comp;exact Hcomp)ltac:(cbn[snd];rewrite Hc_gc;exact Hgc)ltac:(ni_tac))as[perm1 H1].
cbn[fst snd]in H1. rewrite Hc_or in H1.
destruct(Hsnd(set_permute perm1 stt)ltac:(cbn[locals set_permute];rewrite Hc_loc;apply domain_fromList2_even)ltac:(cbn[gc_fun set_permute];rewrite Hc_gc;exact Hgc))as[perm2 H2].
rewrite set_permute_set_permute in H2.
assert(Hsrc:forall P,call_env args1 ss(push_env envs hdl(set_permute(perm_cons(permute st 0)P) (dec_clock st))) =set_permute P stt)by(intros P;rewrite(push_env_perm_cons' envs hdl(dec_clock st)P(permute st 0)eq_refl),call_env_set_permute;reflexivity).
destruct(evaluate(prog,set_permute perm2 stt))as[r0 s1]eqn:E2.
destruct(bool_decide(r0=SOME Error))eqn:Eb0.
{ apply bool_decide_spec in Eb0. subst r0. exists(perm_cons(permute st 0)perm2).
cs_go st stt Hsrc E2 E2. ni_fin. }
destruct(evaluate(prog',set_permute perm1 stt))as[r c1]eqn:E1.
destruct H2 as(<- &Hw&Hloc).
rewrite Eb0 in H1.
destruct(evaluate(prog',tgo cc l((compile_oracle st))stt))as[r1 t1]eqn:F1. destruct H1 as[->Hs].
assert(Hr0:r0<>SOME Error)by(intros E;rewrite E in Eb0;apply Bool.not_true_iff_false in Eb0;apply Eb0,bool_decide_spec;reflexivity).
assert(Hsw:forall pp,locals s1=locals c1 ->exists perm4,evaluate(prog,set_permute perm4 stt) = (r0,set_permute pp c1)).
{ intros pp Hl. pose proof(permute_swap_lemma prog(set_permute perm2 stt)pp)as Hp. rewrite E2 in Hp.
destruct(Hp Hr0)as[perm4 E4]. exists perm4. rewrite set_permute_set_permute in E4. rewrite E4.
rewrite<- (wser_locals_perm _ _ Hw Hl). reflexivity. }
destruct(evaluate_clock _ _ _ _ E1)as[Hck1 Htd1]. cbn[clock termdep set_permute]in Hck1,Htd1.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1&_&_&_&Hcp1&_). cbn[gc_fun compile set_permute]in Hg1,Hcp1.
assert(HcC1:code c1=code st).
{ rewrite<- Hc_code. symmetry. eapply(no_install_evaluate_const_code prog' (set_permute perm1 stt)_ c1).
split; [exact E1|split; [exact(proj1 Hnp)|]]. cbn[code set_permute]. rewrite Hc_code. exact(proj1(proj2(proj2 Hni))). }
destruct r0 as[[x ys|x y|kk0|kk0| | |ff|]|].
+destruct(pop_env c1)as[q|]eqn:Ep.
2: { destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. cs_loop;ni_fin. }
assert(Hq:clock q=clock c1/\ termdep q=termdep c1/\ code q=code c1/\ gc_fun q=gc_fun c1/\ compile_oracle q=compile_oracle c1)by(pose proof(pop_env_const _ _ Ep);pose proof(pop_env_code_gc_fun_clock _ _ Ep);tauto).
destruct Hq as(Hqc&Hqt&Hqcd&Hqg&Hqo).
assert(Hcq:compile q=compile c1)by(unfold pop_env in Ep;destruct(stack c1)as[|[? ? ? [[? ?]|]] ?];try discriminate;injection Ep as<-;reflexivity).
assert(Hlt3:eval_lt(rh,set_vars rn ys q) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl,st)).
{ unfold eval_lt,set_vars;cbn[fst snd clock termdep set_locals]. rewrite Hqc,Hqt,Htd1,Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right;split; [reflexivity|left;lia]. }
destruct Hs as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt3(code t1)cc ltac:(cbn[snd code set_vars set_locals];rewrite Hqcd;exact Hr1)ltac:(cbn[snd code set_vars set_locals];rewrite Hqcd;exact Hd1)ltac:(cbn[snd compile set_vars set_locals];rewrite Hcq, <- Hcp1,Hc_comp;exact Hcomp)ltac:(cbn[snd gc_fun set_vars set_locals];rewrite Hqg, <- Hg1,Hc_gc;exact Hgc)ltac:(ni_tac))as[perm3 H3].
cbn[fst snd]in H3. change(compile_oracle(set_vars rn ys q))with(compile_oracle q)in H3. rewrite Hqo in H3.
destruct(Hsw perm3 Hloc)as[perm4 E4].
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all:try(ni_fin;fail).
all:exact H3.
+destruct hdl as[[n0[h[l3 l4]]]|].
2: { destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs]. }
assert(Hlt3:eval_lt(h,set_var n0 y c1) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args(SOME(n0, (h, (l3,l4)))),st)).
{ unfold eval_lt,set_var;cbn[fst snd clock termdep set_locals]. rewrite Htd1,Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right;split; [reflexivity|left;lia]. }
destruct Hs as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt3(code t1)cc ltac:(cbn[snd code set_var set_locals];exact Hr1)ltac:(cbn[snd code set_var set_locals];exact Hd1)ltac:(cbn[snd compile set_var set_locals];rewrite<- Hcp1,Hc_comp;exact Hcomp)ltac:(cbn[snd gc_fun set_var set_locals];rewrite<- Hg1,Hc_gc;exact Hgc)ltac:(ni_tac))as[perm3 H3].
cbn[fst snd]in H3. change(compile_oracle(set_var n0 y c1))with(compile_oracle c1)in H3.
destruct(Hsw perm3 Hloc)as[perm4 E4].
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all:try(ni_fin;fail).
all:exact H3.
+exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+exfalso;apply Hr0;reflexivity.
+exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
 
- destruct(IH(p1,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
destruct(evaluate(p1,set_permute perm1 st))as[r1 s1]eqn:E1.
destruct(bool_decide(r1=SOME Error))eqn:Eb1.
{ exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)). cbn[evaluate_body]. rewrite fix_clock_evaluate,E1.
apply bool_decide_spec in Eb1. subst r1. cbn. exact Logic.I. }
destruct(evaluate(p1,tgo cc l((compile_oracle st))st))as[r1' t1]eqn:F1. destruct H1 as[->Hs1].
destruct(bool_decide(r1=NONE))eqn:En.
+apply bool_decide_spec in En. subst r1.
destruct(evaluate_clock _ _ _ _ E1)as[Hck Htd]. cbn[clock termdep set_permute]in Hck,Htd.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1&_&_&_&Hc1&_). cbn[gc_fun compile set_permute]in Hg1,Hc1.
assert(HcS1:code s1=code st).
{ symmetry. apply(no_install_evaluate_const_code p1(set_permute perm1 st)NONE s1).
split; [exact E1|split; [|exact(proj1(proj2(proj2 Hni)))]].
destruct Hni as(Hi&_). unfold no_install in*. cbn[not_created_subprogs]in Hi. tauto. }
assert(Hlt:eval_lt(p2,s1) (Seq p1 p2,st)).
{ unfold eval_lt;cbn[fst snd psize]. right. split; [exact Htd|].
destruct(N.lt_ge_cases(clock s1) (clock st)); [left;exact H|right;split;lia]. }
destruct Hs1 as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt(code t1)cc Hr1 Hd1 ltac:(cbn[snd];rewrite<- Hc1;exact Hcomp)ltac:(cbn[snd];rewrite<- Hg1;exact Hgc)ltac:(ni_tac))as[perm2 H2]. cbn[fst snd]in H2.
pose proof(permute_swap_lemma p1(set_permute perm1 st)perm2)as Hsw. rewrite E1 in Hsw.
destruct(Hsw ltac:(discriminate))as[perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite !fix_clock_evaluate,E3,F1. rewrite(bdt(@NONE(result a) =NONE)eq_refl).
rewrite<- Ht1 in H2. exact H2.
+exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite !fix_clock_evaluate,E1,F1,En. rewrite Eb1. split; [reflexivity|exact Hs1].
 
- destruct(get_var n st)as[x|]eqn:Ex; [|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];rewrite tgo_get_var,Ex;ni_fin].
destruct(get_var_imm r st)as[y|]eqn:Ey; [|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];rewrite tgo_get_var,tgo_get_var_imm,Ex,Ey;ni_fin].
destruct(word_cmp c0 x y)as[[]|]eqn:Ew; [| |exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];rewrite tgo_get_var,tgo_get_var_imm,Ex,Ey,Ew;ni_fin].
+destruct(IH(p1,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite tgo_get_var,tgo_get_var_imm,sp_get_var,sp_get_var_imm,Ex,Ey,Ew. exact H.
+destruct(IH(p2,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite tgo_get_var,tgo_get_var_imm,sp_get_var,sp_get_var_imm,Ex,Ey,Ew. exact H.
 
- destruct(cut_state(s,LN)st)as[stt|]eqn:Ecs; [|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];rewrite tgo_cut_state,Ecs;ni_fin].
destruct(cut_state_const _ _ _ Ecs)as[env ->].
assert(Hlt1:eval_lt(p,set_locals env st) (Loop s p s0,st))by(unfold eval_lt;cbn;lia).
destruct(IH _ Hlt1 l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
change(compile_oracle(set_locals env st))with(compile_oracle st)in H1.
destruct(evaluate(p,set_permute perm1(set_locals env st)))as[r1 s1]eqn:E1.
assert(Hrun:forall perm,cut_state(s,LN) (set_permute perm st) =SOME(set_permute perm(set_locals env st)))by(intros perm;rewrite sp_cut_state,Ecs;reflexivity).
destruct(bool_decide(r1=SOME Error))eqn:Eb1.
{ apply bool_decide_spec in Eb1. subst r1. exists perm1.
rewrite(evaluate_eqn _(set_permute perm1 st)). cbn[evaluate_body]. rewrite Hrun,fix_clock_evaluate,E1.
cbn[cont_loop]. destruct(bool_decide(SOME Error=SOME(Break 0)))eqn:Ebb;cbn beta iota zeta.
- apply bool_decide_spec in Ebb. discriminate.
- cbn[exit_loop]. rewrite(bdt(@SOME(result a)Error=SOME Error)eq_refl). exact Logic.I. }
destruct(evaluate(p,tgo cc l((compile_oracle st)) (set_locals env st)))as[r1' t1]eqn:F1.
destruct H1 as[->Hs1].
assert(Htrun:cut_state(s,LN) (tgo cc l((compile_oracle st))st) =SOME(tgo cc l((compile_oracle st)) (set_locals env st)))by(rewrite tgo_cut_state,Ecs;reflexivity).
destruct(cont_loop r1)eqn:Ecl.
+destruct(clock s1=? 0)eqn:Ec0.
*exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl.
assert(Hck:clock t1=clock s1)by(rewrite(nrel_code _ _ _ Hs1);reflexivity).
rewrite Hck,Ec0. cbn beta iota zeta.
destruct(bool_decide(SOME TimeOut=SOME Error)); [exact Logic.I|].
split; [reflexivity|]. apply nrel_flush,Hs1.
*destruct(evaluate_clock _ _ _ _ E1)as[Hck Htd]. cbn[clock termdep set_permute set_locals]in Hck,Htd.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1&_&_&_&Hc1&_).
cbn[gc_fun compile set_permute set_locals]in Hg1,Hc1.
assert(HcS1:code s1=code st).
{ symmetry. apply(no_install_evaluate_const_code p(set_permute perm1(set_locals env st))r1 s1).
split; [exact E1|split; [|exact(proj1(proj2(proj2 Hni)))]].
destruct Hni as(Hi&_). unfold no_install in*. cbn[not_created_subprogs]in Hi. tauto. }
assert(Hlt2:eval_lt(Loop s p s0,dec_clock s1) (Loop s p s0,st)).
{ unfold eval_lt,dec_clock;cbn[fst snd clock termdep set_clock]. apply N.eqb_neq in Ec0. right;split; [exact Htd|left;lia]. }
destruct Hs1 as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt2(code t1)cc Hr1 Hd1 ltac:(cbn[snd dec_clock compile set_clock];rewrite<- Hc1;exact Hcomp)ltac:(cbn[snd dec_clock gc_fun set_clock];rewrite<- Hg1;exact Hgc)ltac:(ni_tac))as[perm2 H2].
cbn[fst snd]in H2.
pose proof(permute_swap_lemma p(set_permute perm1(set_locals env st))perm2)as Hsw. rewrite E1 in Hsw.
destruct(Hsw ltac:(intros ->;discriminate))as[perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E3,F1,Ecl.
assert(Hck1:clock t1=clock s1)by(rewrite Ht1;reflexivity).
change(clock(set_permute perm2 s1))with(clock s1). rewrite Hck1,Ec0. unfold STOP.
change(dec_clock(set_permute perm2 s1))with(set_permute perm2(dec_clock s1)).
rewrite Ht1,tgo_dec_clock. exact H2.
+destruct(bool_decide(r1=SOME(Break 0)))eqn:Ebr.
*exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl,Ebr.
rewrite(nrel_code _ _ _ Hs1). rewrite tgo_cut_state.
destruct(cut_state(s0,LN)s1)as[s2|]eqn:Ecs2;cbn[OPTION_MAP].
-- destruct(cut_state_const _ _ _ Ecs2)as[env2 ->]. cbn beta iota zeta.
destruct(bool_decide(@NONE(result a) =SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite<- tgo_set_locals, <- (nrel_code _ _ _ Hs1). apply nrel_set_locals,Hs1.
-- cbn beta iota zeta. destruct(bool_decide(SOME(@Error a) =SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite<- (nrel_code _ _ _ Hs1). exact Hs1.
*exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl,Ebr. cbn beta iota zeta.
destruct(bool_decide(exit_loop r1=SOME Error)); [exact Logic.I|]. split; [reflexivity|exact Hs1].
 
- exists(permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
cbn[code tgo set_compile set_compile_oracle set_code]. rewrite<- Hdom,tgo_set_var.
destruct(classical_dec _);ni_fin.
 
- exfalso. destruct Hni as(Hi&_). unfold no_install in Hi. cbn[not_created_subprogs]in Hi. exact(Hi eq_refl).
Qed.
Lemma tgo_self l(s:state) :tgo(compile s)l(compile_oracle s)s=set_code l s.
Proof. destruct s;reflexivity. Qed.
  Theorem no_install_no_alloc_compile_single_correct:forall(prog:prog a) (st:state)l,code_rel(code st)l/\ no_install prog/\ no_alloc prog/\ no_install_code(code st) /\ no_alloc_code(code st) /\ domain(code st) =domain l/\ gc_fun_const_ok(gc_fun st) ->exists perm',let '(res,rst) :=evaluate(prog,set_permute perm' st)in if bool_decide(res=SOME Error)then True else let '(res1,rst1) :=evaluate(prog,set_code l st)in res1=res/\ code_rel(code rst) (code rst1) /\ domain(code rst) =domain(code rst1) /\ rst1=set_code(code rst1)rst.
Proof.
intros prog st l(Hcr&Hi&Ha&Hic&Hac&Hd&Hg).
destruct(ni_main(prog,st)l(compile st)Hcr Hd eq_refl Hg(conj Hi(conj Ha(conj Hic Hac))))as[perm H].
exists perm. cbn[fst snd]in H. rewrite tgo_self in H.
destruct(evaluate(prog,set_permute perm st))as[res rst]eqn:E.
destruct(bool_decide(res=SOME Error)); [exact Logic.I|].
destruct(evaluate(prog,set_code l st))as[res1 rst1]. destruct H as(-> &H1&H2&H3).
split; [reflexivity|split; [exact H1|split; [exact H2|]]].
destruct(evaluate_consts _ _ _ _ E)as(_&_&_&_&Hc&_). cbn[compile set_permute]in Hc.
rewrite Hc,tgo_self in H3. exact H3.
Qed.
  Theorem panLang_compile_word_to_word_thm:forall(st:state)l start,code_rel(code st)l/\ no_install_code(code st) /\ no_alloc_code(code st) /\ no_mt_code(code st) /\ domain(code st) =domain l/\ gc_fun_const_ok(gc_fun st) ->exists perm' (clk:N),let prog:=Call NONE(SOME start) [0]NONE in let '(res,rst) :=evaluate(prog,set_permute perm' st)in if bool_decide(res=SOME Error)then True else let '(res1,rst1) :=evaluate(prog,set_code l st)in res1=res/\ clock rst1=clock rst/\ ffi rst1=ffi rst/\ stack_max rst1=stack_max rst.
Proof.
intros st l start(Hcr&Hic&Hac&_&Hd&Hg).
assert(Hi:no_install(@Call a NONE(SOME start) [0]NONE))by(unfold no_install;cbn[not_created_subprogs];repeat split;discriminate).
assert(Ha:no_alloc(@Call a NONE(SOME start) [0]NONE))by(unfold no_alloc;cbn[not_created_subprogs];repeat split;discriminate).
destruct(no_install_no_alloc_compile_single_correct(Call NONE(SOME start) [0]NONE)st l(conj Hcr(conj Hi(conj Ha(conj Hic(conj Hac(conj Hd Hg)))))))as[perm H].
exists perm,0. cbv zeta.
destruct(evaluate(Call NONE(SOME start) [0]NONE,set_permute perm st))as[res rst].
destruct(bool_decide(res=SOME Error)); [exact Logic.I|].
destruct(evaluate(Call NONE(SOME start) [0]NONE,set_code l st))as[res1 rst1].
destruct H as(-> &_&_&H3). rewrite H3. split; [reflexivity|]. repeat split.
Qed.
End Correct.
End QdnA.
Module QdnB.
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
Import Qdmb Qdmt Qdn9 QdnA.
Section Meter.
Context {c F:Type}.
Lemma YlXX n p q k: @YlXV 64 c F n p q -> @YlXV 64 c F n(Qdms.wticks k p)(Qdms.wticks k q).
Proof.
intros M;induction k;[exact M|]. intros st Local G.
destruct(clock st=? 0)eqn:Z.
- exists(permute st);rewrite rm_perm.
cbn[Qdms.wticks];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z.
cbn beta iota zeta;rewrite bool_decide_eq_false_2 by discriminate.
rewrite bool_decide_eq_false_2 by discriminate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn beta iota zeta.
repeat split;auto;try apply word_state_eq_rel_refl.
- destruct(IHk(dec_clock st)Local G)as[pr R];exists pr.
assert(Step:forall(s:wordSem.state 64 c F)b,(clock s=?0)=false ->evaluate(Seq Tick b,s)=evaluate(b,dec_clock s)).
{ intros s b E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite E;reflexivity. }
cbn[Qdms.wticks]. rewrite !Step by exact Z. exact R.
Qed.
End Meter.
Lemma YlXY(l:list(N*(N*prog 64))):charges(fromAList l)(fromAList(List.map wmeter l)).
Proof.
unfold charges;intro i;rewrite !lookup_fromAList.
induction l as[|[j[n p]]l IH];[reflexivity|].
cbn[List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma domains u v:charges u v ->domain u=domain v.
Proof.
intros M;apply set_ext;intro i;rewrite !domain_lookup,M.
destruct(lookup i u)as[[n p]|];cbn;split;intros[? E];try discriminate;eauto.
Qed.
Lemma YlXZ {c F} u v x y:charges u x ->charges v y ->word_to_wordProof.code_rel u v ->no_install_code y ->no_alloc_code y -> @QdnA.code_rel 64 c F x y.
Proof.
intros U V R I A i n p E. rewrite U in E.
destruct(lookup i u)as[[j b]|]eqn:B;try discriminate;injection E as<- <-.
destruct(R i _ B)as(col&t&k&alg&cfg&K).
set(q:=SND(SND(compile_single t k alg cfg((i,(j,b)),col)))).
change(lookup i v=Some(j,q))in K.
assert(H:lookup i y=Some(j,Qdms.wticks(bill i)q))by(rewrite V,K;reflexivity).
eexists;split;[exact H|]. split;[|split;[eapply I|eapply A];exact H].
apply YlXX. intros st L G. exact(csl_cor t k alg cfg i col b j q st eq_refl L G).
Qed.
End QdnB.
Module QdnC.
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
Lemma YlXa start:no_alloc(@wordLang.Call 64 None(Some start) [0]None) /\ no_install(@wordLang.Call 64 None(Some start) [0]None).
Proof. unfold no_alloc,no_install;cbn[not_created_subprogs];repeat split;discriminate. Qed.
Import Qa4N QdnB Qdmu Qdmt.
Theorem optimized_word_run {c F} wconf co col optimized(s:wordSem.state 64 c F)start k r u:word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->no_install_code(fromAList(List.map wmeter optimized)) ->no_alloc_code(fromAList(List.map wmeter optimized)) ->wordSem.code s=fromAList YlXN ->wordSem.stack s=[] ->gc_fun_const_ok(gc_fun s) ->let p:=@wordLang.Call 64 None(Some start) [0]None in evaluate(p,set_clock k s)=(r,u) ->r<>Some Error ->exists v,evaluate(p,set_clock k(set_code(fromAList(List.map wmeter optimized))s))=(r,v) /\ clock v=clock u/\ ffi v=ffi u/\ stack_max v=stack_max u.
Proof.
intros compiled IT AT source empty gc p run ok.
assert(Hi:no_install_code(fromAList YlXN))by(rewrite<-YlXO;apply loop_to_wordProof.loop_compile_no_install_code).
assert(Ha:no_alloc_code(fromAList YlXN))by(rewrite<-YlXO;apply loop_to_wordProof.loop_compile_no_alloc_code).
assert(Hm:no_mt_code(fromAList YlXN))by(rewrite<-YlXO;apply loop_to_wordProof.loop_compile_no_mt_code).
assert(HU:no_mt_code(fromAList FrontendWords.words))by(rewrite<-words_eq;apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof(no_mt_code_rel_ext _ _(conj HU(code_rel_ext_word_to_word _ _ _ _ _ compiled)))as U.
pose proof(@YlXZ c F _ _ _ _(YlXY FrontendWords.words) (YlXY optimized)U IT AT)as R.
assert(dom:domain(fromAList YlXN)=domain(fromAList(List.map wmeter optimized))).
{ unfold YlXN;rewrite<-(domains _ _(YlXY FrontendWords.words)),<-(domains _ _(YlXY optimized)).
exact(YalP _ _ _ _ _ compiled). }
destruct(QdnA.panLang_compile_word_to_word_thm(set_clock k s) (fromAList(List.map wmeter optimized))start)as(perm&ignored&H).
{ cbn[code set_clock gc_fun];rewrite source;repeat(split; [assumption|]);exact gc. }
cbv zeta in H;fold p in H.
pose proof(permute_swap_lemma3 p(set_clock k s)perm)as swap;rewrite run in swap.
destruct swap as(perm' &stack' &permuted&_).
{ split; [exact ok|]. cbn[code set_clock wordSem.stack];rewrite empty,source.
repeat split;try assumption;first[apply(proj1(YlXa start))|apply(proj2(YlXa start))]. }
rewrite permuted in H. destruct(bool_decide(r=Some Error))eqn:err; [apply bool_decide_spec in err;contradiction|].
change(set_clock k(set_code(fromAList(List.map wmeter optimized))s))with(set_code(fromAList(List.map wmeter optimized)) (set_clock k s)).
destruct(evaluate(p,set_code(fromAList(List.map wmeter optimized)) (set_clock k s)))as[r' v]eqn:target.
destruct H as(-> &clocks&trace&depth). exists v;auto.
Qed.
End QdnC.
Module QdnD.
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
Import Qdmt Qdmn.
Definition stack_result:= (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions:EVERY(fun '(n,(m,prg)) =>wordConvs.flat_exp_conventions prg&&wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)measured_words.
Proof. vm_compute;reflexivity. Qed.
End QdnD.
Module QdnE.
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
Import Qa4o Qdn9 QdnD Qdmt Qdn0 Qdn4 Qdn1.
Lemma YlXb:code.no_install_code(fromAList measured_words) /\ code.no_alloc_code(fromAList measured_words).
Proof.
destruct Yam5 as[I A].
split;intros i k p H;rewrite(loaded i)in H;destruct(sptree.lookup i(fromAList WordPipeline.optimized))as[[j q]|]eqn:E;try discriminate;injection H as<- <-.
- specialize(I i j q E);induction(Qdmb.bill i);[exact I|].
unfold wordConvs.no_install in*;cbn[wticks Qdms.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
- specialize(A i j q E);induction(Qdmb.bill i);[exact A|].
unfold wordConvs.no_alloc in*;cbn[wticks Qdms.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
Qed.
Lemma raw_stack_length {c F} co(s:stackSem.state 64 c F) :LENGTH(stackSem.stack(Qdms.guest_raw_input co s))=LENGTH(stackSem.stack s).
Proof. reflexivity. Qed.
Lemma installed_safe_for_space input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms)k r u:let w:=compiled_word_start input ms in let call:=wordLang.Call None(Some bvl_to_bvi.InitGlobals_location) [0]None in wordSem.evaluate(call,wordSem.set_clock k w)=(r,u) ->r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->wordSem.word_lang_safe_for_space w bvl_to_bvi.InitGlobals_location.
Proof.
intros w call E NE NT ck res t HE.
assert(good:res<>Some wordSem.Error).
{ intros ->;apply NE;eapply Yam6;[exact E|exact NT|exact HE|discriminate]. }
pose proof(word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location[0] (wordSem.set_clock ck w)res t(fromAList measured_words) (conj HE(conj good(sptree.subspt_refl(fromAList measured_words)))))as HM.
destruct YlXb as[NI NA].
pose proof(Yam7 w _ ck _ _ HE NI NA)as C.
change(is_true(backendProps.option_le(wordSem.stack_max t) (OPTION_MAP2 MAX(Some 1) (OPTION_MAP2 N.add(Some 1) (word_depth.max_depth(wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location(fromAList measured_words)))))))in HM.
assert(frames:wordSem.state_stack_size w=word_to_stack.stack_frame_size(fst(snd Stack.stackResult))).
{ unfold w,compiled_word_start;eapply pan_to_targetProof.initial_stack_frames;[exact stack_result_eq|reflexivity]. }
rewrite frames,YlXU,Maximum.maximum_eq in HM.
change(is_true(backendProps.option_le(wordSem.stack_max t) (Some 539)))in HM.
destruct(Yam8 _ HM)as(m&Em&Bm).
exists m;split;[exact Em|]. rewrite C.
change(m<=LENGTH(stackSem.stack(Qdms.guest_raw_input stack_oracle(allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2(proj2(installed_limits input ms R))).
change(m<=2097104). clear -Bm;lia.
Qed.
End QdnE.
Module QdnF.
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
  Section StackRawcall.
Context {a:N}.
Definition comp_seq(p1 p2:prog a) (i:spt N) (default:prog a) :prog a:=match dest_case p1 p2 with|Some(k,dest) =>match lookup dest i with|None=>default|Some l=>if l=? k then RawCall dest else if l<? k then Seq(StackFree(k - l)) (RawCall dest)else Seq(StackAlloc(l - k)) (RawCall dest)end|_=>default end.
  Fixpoint comp(i:spt N) (p:prog a) :prog a:=match p with|Seq p1 p2=>comp_seq p1 p2 i(Seq(comp i p1) (comp i p2)) |If c r ri p1 p2=>If c r ri(comp i p1) (comp i p2) |Loop p1=>Loop(comp i p1) |Call(Some(p1, (lr, (l1,l2))))dest None=>Call(Some(comp i p1, (lr, (l1,l2))))dest None|Call(Some(p1, (lr, (l1,l2))))dest(Some(p2, (k1,k2))) =>Call(Some(comp i p1, (lr, (l1,l2))))dest(Some(comp i p2, (k1,k2))) |_=>p end.
  Definition comp_top(i:spt N) (p:prog a) :prog a:=match p with Seq p1 p2=>Seq(comp i p1) (comp i p2) |_=>comp i p end.
  Definition compile(prog0:list(N*prog a)) :list(N*prog a) :=let i:=collect_info prog0 LN in MAP(fun '(n,b) => (n,comp_top i b))prog0.
  Ltac syn_cases IH:=match goal with b:prog _|- _=>destruct b end;cbn[comp];try match goal with|o:option(prog _*_) ,o0:option(prog _*_) |- _=>destruct o as[[p1[lr[l1 l2]]]|]; [destruct o0 as[[p2[k1 k2]]|]|]end;try match goal with| |- context[comp_seq ?b1 ?b2 ?i _] =>unfold comp_seq;let Ed:=fresh "Ed" in destruct(dest_case b1 b2)as[[k dest]|]eqn:Ed; [apply dest_case_SOME in Ed;destruct Ed as[-> ->];destruct(lookup dest i)as[l|]; [destruct(l=? k); [|destruct(l<? k)] | ] | ]end;cbn[comp].
Ltac rw_ih IH:=repeat(rewrite IH by(cbn[psz];lia)).
Ltac top_cases aux:=unfold comp_top;match goal with p:prog _|- _=>destruct p end;rewrite ?aux;try reflexivity.
Lemma get_labels_comp_aux(i:spt N) :forall e:prog a,get_labels(comp i e) =get_labels e.
Proof.
intros e;induction e as[e IH]using psz_ind.
syn_cases IH;cbn[get_labels];rw_ih IH;rewrite ?(proj1 UNION_EMPTY), ?(proj2 UNION_EMPTY);reflexivity.
Qed.
  Theorem get_labels_comp:forall i(e:prog a),get_labels(comp i e) =get_labels e/\ get_labels(comp_top i e) =get_labels e.
Proof.
intros i e;split; [apply get_labels_comp_aux|].
top_cases(get_labels_comp_aux i). cbn[get_labels];rewrite !get_labels_comp_aux;reflexivity.
Qed.
Theorem MAP_FST_compile:forall(code0:list(N*prog a)),MAP FST(compile code0) =MAP FST code0.
Proof.
intros code0;unfold compile;generalize(collect_info code0 LN)as i;intros i.
induction code0 as[|[n p]l IH];cbn; [reflexivity|]. rewrite IH;reflexivity.
Qed.
Theorem domain_fromAList_compile:forall(code0:list(N*prog a)),domain(fromAList(compile code0)) =domain(fromAList code0).
Proof.
intros code0;rewrite !sptree.domain_fromAList.
change(MAP fst(compile code0))with(MAP FST(compile code0)).
rewrite MAP_FST_compile;reflexivity.
Qed.
End StackRawcall.
Section Defs.
Context {a:N} {c ffi_t:Type}.
Definition state_rel(i:spt N) (s t:state a c ffi_t) :Prop:=exists c0,domain c0=domain(code s) /\ t=set_code c0 s/\ state_ok i(code s) /\ forall n b,lookup n(code s) =SOME b ->exists i,state_ok i(code s) /\ lookup n c0=SOME(comp_top i b).
Implicit Types s t:state a c ffi_t.
Lemma state_rel_inv i s t:state_rel i s t ->exists c0,t=set_code c0 s/\ state_rel i s(set_code c0 s).
Proof. intros H;pose proof H as(c0&_& -> &_);exists c0;split; [reflexivity|exact H]. Qed.
Lemma state_rel_same_code i s s1 c0:state_rel i s(set_code c0 s) ->code s1=code s ->state_rel i s1(set_code c0 s1).
Proof.
intros(c1&D&E&O&L)Ec.
assert(c1=c0)as ->by(apply(f_equal code)in E;exact(eq_sym E)).
exists c0;rewrite Ec;repeat split;auto.
Qed.
Lemma simple_comp i(p:prog a) :simple p=true ->comp i p=p/\ comp_top i p=p.
Proof. destruct p;intros H;try discriminate H;split;reflexivity. Qed.
Lemma state_rel_reindex i i' s t:state_rel i s t ->state_ok i' (code s) ->state_rel i' s t.
Proof. intros(c1&D&E&O&L)O';exists c1;repeat split;auto. Qed.
Lemma find_code_rel i s cd dest(regs0:fmap N(word_loc a))b:state_rel i s(set_code cd s) ->find_code dest regs0(code s) =SOME b ->exists i',state_ok i' (code s) /\ find_code dest regs0 cd=SOME(comp_top i' b).
Proof.
intros(c1&D&Ec1&O&L)H. apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct dest as[l|r];cbn[find_code]in H|- *.
- exact(L _ _ H).
- destruct(FLOOKUP regs0 r)as[[w|l n]|];try discriminate H.
destruct(n=? 0); [exact(L _ _ H)|discriminate H].
Qed.
End Defs.
End QdnF.
Module QdnG.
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
Lemma YlXc a s r(x:word_loc 64)v:agrees a s ->(forall w,v=Some w ->x=Word w) ->agrees(update a r v)(wordSem.set_var r x s).
Proof.
intros A V i w H;unfold read,update in H;rewrite lookup_insert in H.
change(lookup i(insert r x(wordSem.locals s))=Some(Word w)).
rewrite lookup_insert;destruct(decide(i=r));[rewrite(V _ H);reflexivity|exact(A i w H)].
Qed.
Fixpoint moves(a:facts)(ms:list(N*N)):facts:=match ms with nil=>a|(dst,src)::rest=>update(moves a rest)dst(read a src)end.
Lemma YlXd a s ms vs:agrees a s ->wordSem.get_vars(MAP SND ms)s=Some vs ->agrees(moves a ms)(wordSem.set_vars(MAP FST ms)vs s).
Proof.
intros A;revert vs;induction ms as[|[d r]ms IH];intros vs G.
- injection G as<-;exact A.
- cbn[MAP SND wordSem.get_vars]in G.
destruct(wordSem.get_var r s)as[x|]eqn:X;[|discriminate].
destruct(wordSem.get_vars _ s)as[ys|]eqn:Y;[|discriminate].
injection G as<-;cbn[moves];apply(YlXc _(wordSem.set_vars(MAP FST ms)ys s)d x).
+exact(IH _ eq_refl).
+intros w E;rewrite(A _ _ E)in X;congruence.
Qed.
End Count.
End QdnG.
Module QdnH.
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
Import QdnG.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma unknown s:agrees LN s.
Proof. intros r w H;unfold read in H;rewrite lookup_LN in H;discriminate. Qed.
Definition effect(a:facts) (i:asm.inst 64):facts:=match i with|asm.Const r w=>update a r(Some w) |Arith(Binop op d r(Imm w))=>update a d(match read a r with Some x=>wordLang.word_op op[x;w]|_=>None end) |Arith(Binop _ d _ _)|Arith(asm.Shift _ d _ _)|Mem asm.Load d _|Mem asm.Load8 d _=>update a d None|Mem asm.Store _ _=>a|_=>LN end.
Lemma effect_sound a i s u:agrees a s ->wordSem.inst i s=Some u ->agrees(effect a i)u.
Proof.
intros A E;destruct i as[|r w|z|op r[b w]|];try apply unknown.
- injection E as<-;apply YlXc;[assumption|congruence].
- destruct z as[op d r ri|sh d r ri| | | | | |];try apply unknown.
+destruct ri as[j|w]. all:cbn[effect];cbn[wordSem.inst]in E;unfold wordSem.assign in E;destruct(wordSem.word_exp _ _)eqn:U;[injection E as<-|discriminate];apply YlXc;try assumption;try congruence.
intros y Y;destruct(read a r)as[x|]eqn:R;[|discriminate].
cbn[wordSem.word_exp MAP]in U;rewrite(A _ _ R)in U.
cbn[wordSem.the_words]in U;rewrite Y in U;inversion U;reflexivity.
+cbn[wordSem.inst]in E;unfold wordSem.assign in E.
destruct(wordSem.word_exp _ _);[injection E as<-|discriminate].
cbn[effect];apply YlXc;[exact A|congruence].
- destruct op;try apply unknown.
all:cbn[wordSem.inst]in E;destruct(wordSem.word_exp _ _)as[[v|]|];try discriminate.
+destruct(wordSem.mem_load _ _);[injection E as<-|discriminate].
cbn[effect];apply YlXc;[exact A|congruence].
+destruct(wordSem.mem_load_byte_aux _ _ _ _);[injection E as<-|discriminate].
cbn[effect];apply YlXc;[exact A|congruence].
+destruct(wordSem.get_var _ _)as[stored|];try discriminate.
unfold wordSem.mem_store in E;destruct(classical_dec _);try discriminate.
injection E as<-;exact A.
Qed.
End Count.
End QdnH.
Module QdnI.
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
Import QdnG QdnH.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition out:=option(wordSem.result 64).
Fixpoint follow(a:facts)p:option(out*facts):=match p with|wordLang.Seq b c=>match follow a b with Some(None,m)=>follow m c|z=>z end|wordLang.Move _ l=>Some(None,moves a l) |wordLang.Inst i=>Some(None,effect a i) |wordLang.Tick=>Some(None,a) |wordLang.Get d _|wordLang.OpCurrHeap _ d _=>Some(None,update a d None) |wordLang.Continue n=>Some(Some(wordSem.Continue n),a) |wordLang.Break n=>Some(Some(wordSem.Break n),a) |wordLang.If cmp j(Reg k)b c=>match read a j,read a k with|Some v,Some w=>match wordSem.word_cmp cmp(Word v)(Word w)with|Some true=>follow a b|Some false=>follow a c|None=>None end|_,_=>None end|_=>None end.
Lemma follows p a s r m t u:follow a p=Some(r,m) ->agrees a s ->wordSem.evaluate(p,s)=(t,u) ->t<>Some wordSem.Error ->t<>Some wordSem.TimeOut ->t=r/\ agrees m u.
Proof.
revert a s r m t u;induction p using wordConvs.prog_nested_ind;intros fa st rr mm res0 uu Check A E NE NT;cbn[follow]in Check;try discriminate Check.
all:try solve[rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E;injection Check as<- <-;injection E as<- <-;auto].
all:try(injection Check as<- <-;rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E).
all:try solve[destruct(wordSem.clock st=?0);injection E as<- <-;[contradiction|split;[reflexivity|exact A]]].
all:try solve[destruct(wordSem.inst _ _)eqn:I;injection E as<- <-;[split;[reflexivity|eapply effect_sound;eassumption]|contradiction]].
all:try solve[destruct(ALL_DISTINCT _)eqn:D;[destruct(wordSem.get_vars _ _)eqn:G|];injection E as<- <-;try contradiction;split;[reflexivity|eapply YlXd;eassumption]].
all:try solve[lazymatch type of E with context[match ?o with Some _=>_|None=>_ end]=>destruct o end;injection E as<- <-;try contradiction;split;[reflexivity|apply YlXc;[assumption|congruence]]].
- rewrite wev_seq in E.
destruct(follow fa p1)as[[[v|]b]|]eqn:L;try discriminate Check;destruct(wordSem.evaluate(p1,st))as[res1 st1]eqn:B;assert(G:res1<>Some wordSem.Error/\ res1<>Some wordSem.TimeOut)by(split;intros ->;cbn in E;injection E as<- _;contradiction);destruct(IHp1 _ _ _ _ _ _ L A B(proj1 G)(proj2 G))as[->P].
+cbn in E;injection E as<- <-;injection Check as<- <-;auto.
+rewrite bool_decide_eq_true_2 in E by reflexivity;eapply IHp2;eassumption.
- destruct ri as[k|];[|discriminate Check].
lazymatch type of Check with context[match read fa ?j with _=>_ end]=>destruct(read fa j)eqn:X end;[|discriminate Check].
destruct(read fa k)eqn:Y;[|discriminate Check].
rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body wordSem.get_var_imm]in E.
rewrite(A _ _ X),(A _ _ Y)in E.
destruct(wordSem.word_cmp _ _ _)as[[]|]eqn:D;[eapply IHp1|eapply IHp2|discriminate Check];eassumption.
Qed.
End Count.
End QdnI.
Module QdnJ.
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
Import QdnG QdnH QdnI.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Variable reg:N.
Definition knows a i:=match read a reg with Some w=>w2n w=?i|_=>false end.
Definition at_round(i:N):facts:=update LN reg(Some(n2w i)).
Definition counter i s:=wordSem.get_var reg s=Some(Word(n2w i)).
Lemma counter_known a i s:agrees a s ->knows a i=true ->counter i s.
Proof.
intros A K;unfold knows in K;destruct(read a reg)as[w|]eqn:R;[|discriminate].
apply N.eqb_eq in K;subst i;unfold counter;rewrite n2w_w2n;apply A;exact R.
Qed.
Lemma known_counter i s:counter i s ->agrees(at_round i)s.
Proof.
intros C j w R;unfold at_round,update,read in R;rewrite lookup_insert in R.
destruct(decide(j=reg))as[->|N];[injection R as<-;exact C|rewrite lookup_LN in R;discriminate].
Qed.
Lemma cut_counter i s x(names:num_map unit):lookup reg names<>None ->counter i s ->wordSem.cut_state(names,LN)s=Some x ->counter i x.
Proof.
intros L H E;unfold wordSem.cut_state,wordSem.cut_env,wordSem.cut_envs,wordSem.cut_names in E.
cbn[FST SND]in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;[|discriminate]end.
injection E as<-;unfold counter,wordSem.get_var in*;change(lookup reg(union(inter(wordSem.locals s)(@LN unit))(inter(wordSem.locals s)names))=Some(Word(n2w i))).
rewrite lookup_union,!lookup_inter,H,lookup_LN;destruct(lookup reg names);congruence.
Qed.
Variables step limit:N.
Definition advances i p:bool:=match follow(at_round(step*i))p with|Some(Some(wordSem.Continue 0),m)=> (i<?limit)&&knows m(step*(i+1)) |Some(Some(wordSem.Break 0),_)=>i=?limit|_=>false end.
Definition ready names p:=match lookup reg(names:num_map unit)with|Some _=>List.forallb(fun i=>advances(N.of_nat i)p) (List.seq O(Datatypes.S(N.to_nat limit))) |None=>false end.
Lemma counted_iteration names p i s x r u:ready names p=true ->i<=limit ->counter(step*i)s ->wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->r<>Some wordSem.Error ->r<>Some wordSem.TimeOut -> (r=Some(wordSem.Continue 0) /\ i<limit/\ counter(step*(i+1))u) \/ (r=Some(wordSem.Break 0) /\ i=limit).
Proof.
intros R I C X E NE NT.
unfold ready in R;destruct(lookup reg names)eqn:L;[|discriminate].
pose proof(known_counter _ _(cut_counter(step*i)s x names ltac:(congruence)C X))as A.
rewrite List.forallb_forall in R;specialize(R(N.to_nat i)ltac:(apply List.in_seq;lia)).
rewrite N2Nat.id in R;unfold advances in R.
destruct(follow _ _)as[[[v|]m]|]eqn:T;try discriminate.
destruct(follows _ _ _ _ _ _ _ T A E NE NT)as[->U].
destruct v as[| |[|bn]|[|cn]| | | |];try discriminate.
- right;apply N.eqb_eq in R;auto.
- left;apply Bool.andb_true_iff in R as[B H];apply N.ltb_lt in B;exact(conj eq_refl(conj B(counter_known _ _ _ U H))).
Qed.
End Count.
End QdnJ.
Module QdnK.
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
Import QdnG.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma unknown s:agrees LN s.
Proof. intros r w H;unfold read in H;rewrite lookup_LN in H;discriminate. Qed.
Definition effect(a:facts) (i:asm.inst 64):facts:=match i with|asm.Const r w=>update a r(Some w) |Arith(Binop op d r(Imm w))=>update a d(match read a r with Some x=>wordLang.word_op op[x;w]|_=>None end) |Arith(Binop _ d _ _)|Arith(asm.Shift _ d _ _)|Mem asm.Load d _=>update a d None|_=>LN end.
Lemma effect_sound a i s u:agrees a s ->wordSem.inst i s=Some u ->agrees(effect a i)u.
Proof.
intros A E;destruct i as[|r w|z|op r[b w]|];try apply unknown.
- injection E as<-;apply YlXc;[assumption|congruence].
- destruct z as[op d r ri|sh d r ri| | | | | |];try apply unknown.
+destruct ri as[j|w]. all:cbn[effect];cbn[wordSem.inst]in E;unfold wordSem.assign in E;destruct(wordSem.word_exp _ _)eqn:U;[injection E as<-|discriminate];apply YlXc;try assumption;try congruence.
intros y Y;destruct(read a r)as[x|]eqn:R;[|discriminate].
cbn[wordSem.word_exp MAP]in U;rewrite(A _ _ R)in U.
cbn[wordSem.the_words]in U;rewrite Y in U;inversion U;reflexivity.
+cbn[wordSem.inst]in E;unfold wordSem.assign in E.
destruct(wordSem.word_exp _ _);[injection E as<-|discriminate].
cbn[effect];apply YlXc;[exact A|congruence].
- destruct op;try apply unknown.
cbn[wordSem.inst]in E;destruct(wordSem.word_exp _ _)as[[v|]|];try discriminate.
destruct(wordSem.mem_load _ _);[injection E as<-|discriminate].
cbn[effect];apply YlXc;[exact A|congruence].
Qed.
End Count.
End QdnK.
Module QdnL.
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
Import QdnG QdnK.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition out:=option(wordSem.result 64).
Fixpoint follow(a:facts)p:option(out*facts):=match p with|wordLang.Seq b c=>match follow a b with Some(None,m)=>follow m c|z=>z end|wordLang.Move _ l=>Some(None,moves a l) |wordLang.Inst i=>Some(None,effect a i) |wordLang.Tick=>Some(None,a) |wordLang.Get d _|wordLang.OpCurrHeap _ d _=>Some(None,update a d None) |wordLang.Continue n=>Some(Some(wordSem.Continue n),a) |wordLang.Break n=>Some(Some(wordSem.Break n),a) |wordLang.If cmp j(Reg k)b c=>match read a j,read a k with|Some v,Some w=>match wordSem.word_cmp cmp(Word v)(Word w)with|Some true=>follow a b|Some false=>follow a c|None=>None end|_,_=>None end|_=>None end.
Lemma follows p a s r m t u:follow a p=Some(r,m) ->agrees a s ->wordSem.evaluate(p,s)=(t,u) ->t<>Some wordSem.Error ->t<>Some wordSem.TimeOut ->t=r/\ agrees m u.
Proof.
revert a s r m t u;induction p using wordConvs.prog_nested_ind;intros fa st rr mm res0 uu Check A E NE NT;cbn[follow]in Check;try discriminate Check.
all:try solve[rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E;injection Check as<- <-;injection E as<- <-;auto].
all:try(injection Check as<- <-;rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E).
all:try solve[destruct(wordSem.clock st=?0);injection E as<- <-;[contradiction|split;[reflexivity|exact A]]].
all:try solve[destruct(wordSem.inst _ _)eqn:I;injection E as<- <-;[split;[reflexivity|eapply effect_sound;eassumption]|contradiction]].
all:try solve[destruct(ALL_DISTINCT _)eqn:D;[destruct(wordSem.get_vars _ _)eqn:G|];injection E as<- <-;try contradiction;split;[reflexivity|eapply YlXd;eassumption]].
all:try solve[lazymatch type of E with context[match ?o with Some _=>_|None=>_ end]=>destruct o end;injection E as<- <-;try contradiction;split;[reflexivity|apply YlXc;[assumption|congruence]]].
- rewrite wev_seq in E.
destruct(follow fa p1)as[[[v|]b]|]eqn:L;try discriminate Check;destruct(wordSem.evaluate(p1,st))as[res1 st1]eqn:B;assert(G:res1<>Some wordSem.Error/\ res1<>Some wordSem.TimeOut)by(split;intros ->;cbn in E;injection E as<- _;contradiction);destruct(IHp1 _ _ _ _ _ _ L A B(proj1 G)(proj2 G))as[->P].
+cbn in E;injection E as<- <-;injection Check as<- <-;auto.
+rewrite bool_decide_eq_true_2 in E by reflexivity;eapply IHp2;eassumption.
- destruct ri as[k|];[|discriminate Check].
lazymatch type of Check with context[match read fa ?j with _=>_ end]=>destruct(read fa j)eqn:X end;[|discriminate Check].
destruct(read fa k)eqn:Y;[|discriminate Check].
rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body wordSem.get_var_imm]in E.
rewrite(A _ _ X),(A _ _ Y)in E.
destruct(wordSem.word_cmp _ _ _)as[[]|]eqn:D;[eapply IHp1|eapply IHp2|discriminate Check];eassumption.
Qed.
End Count.
End QdnL.
Module QdnM.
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
Import QdnG QdnK QdnL.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition knows a i:=match read a 2 with Some w=>w2n w=?i|_=>false end.
Definition at_round(i:N):facts:=update LN 2(Some(n2w i)).
Definition advances i p:bool:=match follow(at_round i)p with|Some(Some(wordSem.Continue 0),m)=> (i<?24)&&knows m(i+1) |Some(Some(wordSem.Break 0),_)=>i=?24|_=>false end.
Definition ready names p:=match lookup 2(names:num_map unit)with|Some _=>List.forallb(fun i=>advances(N.of_nat i)p) (List.seq O 25) |None=>false end.
Fixpoint counted a p:bool:=match p with|wordLang.Seq b c=>match b with|wordLang.Loop names body _=>knows a 0&&ready names body|_=>match follow a b with Some(None,m)=>counted m c|_=>false end end|_=>false end.
End Count.
Definition permutation:=match List.find(fun e=>fst e=?156)WordPipeline.optimized with|Some(_,(_,p))=>p|_=>wordLang.Skip end.
Lemma rounds_checked:counted LN permutation=true.
Proof. vm_compute;reflexivity. Qed.
End QdnM.
Module QdnN.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
  Definition C:N:=192.
Definition rates3:Type:=(N*N*N)%type.
Definition charge(z:rates3) (r e:N) :=N.max(snd z) (N.max(fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Definition levy(i:N):N:=if i=?104 then 1 else if i=?117 then 1 else if i=?119 then 1 else if i=?147 then 1 else if i=?151 then 25 else if i=?154 then 41 else if i=?197 then 1 else if i=?206 then 7 else if i=?207 then 1 else if i=?211 then 1 else if i=?224 then 1 else if i=?437 then 1 else if i=?475 then 1 else if i=?601 then 1 else if i=?627 then 1 else if i=?645 then 8 else if i=?646 then 4 else if i=?661 then 14 else if i=?709 then 1 else if i=?711 then 1 else if i=?719 then 1 else if i=?725 then 1 else if i=?727 then 3 else if i=?731 then 1 else if i=?844 then 1 else if i=?845 then 2 else 0.
Definition inner a:=if(a=?68)||(a=?72)then 4 else a.
Section Segments.
Variable loop_charge:N.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee(p:wordLang.prog a)(ret raise cont br post:N):N:=match p with|wordLang.Seq l r=>fee l ret raise cont br(fee r ret raise cont br post) |wordLang.If _ _ _ l r=>N.max(fee l ret raise cont br post)(fee r ret raise cont br post) |wordLang.Loop _ b _=>loop_charge+fee b ret raise 0 post 0|wordLang.Call None d _ _=>charge(extra d)ret raise|wordLang.Call(Some(_,(_, (q,_))))d _ h=>charge(extra d) (fee q ret raise cont br post) (match h with None=>raise|Some(_, (t,_))=>fee t ret raise cont br post end) |wordLang.Tick=>post-1|wordLang.Raise _=>raise+2|wordLang.ShareInst _ _ _=>post+2|wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret|_=>post end.
Fixpoint checked(p:wordLang.prog a)(r e c b k:N):bool:=match p with|wordLang.Seq x y=>checked x r e c b(fee y r e c b k)&&checked y r e c b k|wordLang.If _ _ _ x y=>checked x r e c b k&&checked y r e c b k|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v+inner loop_charge-1 in(fee x r e l k l<=?v)&&checked x r e l k l|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>checked q r e c b k&&match h with None=>true|Some(_, (t,_))=>checked t r e c b k end|_=>true end.
Fixpoint supported(p:wordLang.prog a) :bool:=match p with|wordLang.Break n|wordLang.Continue n=>n=?0|wordLang.Call _ None _ _=>false|wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l&&supported r|wordLang.Loop _ b _=>supported b|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q&&match h with None=>true|Some(_, (t,_))=>supported t end|wordLang.Call None _ _ None=>true|_=>match Yald p with Some _=>true|None=>false end end.
End Segments.
Import Qdmt.
Definition local(i:N):=if i=?156 then 1150 else if(i=?157)||(i=?834)then(if i=?157 then 72 else 68)else if(i<? 64) || (i=? 90) || (i=? 91)then 0 else 2.
Definition pair {a} x i(p:wordLang.prog a):=let f:=fee(local i)x p in let k:=2*levy i in(f(C+k)0 0 0 0,f 0(C+k)0 0 0,k+f 0 0 0 0 0).
Definition improve(a:option N->rates3):option N->rates3:=let m:=fromAList(List.map(fun t=>(fst t,pair a(fst t) (snd(snd t))))Qdmt.measured_words)in fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Fixpoint rates(n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) |Datatypes.S k=>improve(rates k)end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a(fst t) (snd(snd t))))Qdmt.measured_words).
Definition premium(d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Import QdnG QdnH QdnI QdnJ.
Definition after(a:facts)p:=match follow a p with Some(None,m)=>m|_=>LN end.
Definition counted_ok(charge:N) (a:facts)n q r e k step bound:=let v:=fee charge premium q r e 0 k 0 in knows 14 a 0&&ready 14 step bound n q&& (4*(bound+1)<=?charge) && (fee charge premium q r e v k v<=?v) &&checked charge premium q r e v k v.
Fixpoint special(charge:N) (a:facts)(p:wordLang.prog 64)r e c b k:bool:=checked charge premium p r e c b k||match p with|wordLang.Seq x y=>special charge a x r e c b(fee charge premium y r e c b k) &&special charge(after a x)y r e c b k|wordLang.If _ _ _ x y=>special charge a x r e c b k&&special charge a y r e c b k|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>special charge LN q r e c b k&&match h with None=>true|Some(_, (t,_))=>special charge LN t r e c b k end|wordLang.Loop n q _=>counted_ok charge a n q r e k 8 17||counted_ok charge a n q r e k 1 8||counted_ok charge a n q r e k 1 16|_=>false end.
Import QdnM QdnL.
Definition YlXe(p:wordLang.prog 64):=match p with wordLang.Loop n q e=>Some(n,q,e)|_=>None end.
Fixpoint checked_path a(p:wordLang.prog 64)r e c b k:bool:=match p with|wordLang.Seq x y=>let post:=fee 1150 premium y r e c b k in match YlXe x with|Some(n,q,_)=>let v:=fee 1150 premium q r e 0 post 0 in knows a 0&&ready n q&& (fee 1150 premium q r e v post v<=?v) &&checked 1150 premium q r e v post v&&checked 1150 premium y r e c b k|None=>checked 1150 premium x r e c b post&&match follow a x with Some(None,m)=>checked_path m y r e c b k|_=>false end end|_=>false end.
Definition passes i p r e:=if i=?156 then checked_path LN p r e 0 0 0 else if(i=?157)||(i=?834)then special(local i)LN p r e 0 0 0 else checked(local i)premium p r e 0 0 0.
Definition word_ok(t:N*(N*wordLang.prog 64)):bool:=let p:=snd(snd t)in supported p&& (bool_decide(pair premium(fst t)p=premium(Some(fst t)))) &&passes(fst t)p(C+2*levy(fst t))0&&passes(fst t)p 0(C+2*levy(fst t)) &&passes(fst t)p 0 0.
Definition bad:=Eval vm_compute in List.map fst(List.filter(fun t=>negb(word_ok t))Qdmt.measured_words).
Print bad.
Lemma word_checked:List.forallb word_ok Qdmt.measured_words=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque final_table.
End QdnN.
Module QdnO.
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
Import Qa4Q Qa4S Qa4R Qa4U Qa4W.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNr.
Import code.
Import Qdmt QdnN.
Definition lcount(n:nat):=if(Nat.eqb n 36||Nat.eqb n 34)%bool then 2%nat else Nat.min 23 n.
Fixpoint mark(n:nat) (p:wordLang.prog 64):wordLang.prog 64:=match p with|wordLang.Seq x y=>wordLang.Seq(mark n x)(mark n y) |wordLang.If c r i x y=>wordLang.If c r i(mark n x)(mark n y) |wordLang.Loop a x b=>wordLang.Loop a(wticks(lcount n) (mark n x))b|wordLang.Call(Some(v,(l,(q,lab))))d a h=>wordLang.Call(Some(v,(l,(mark n q,lab))))d a(match h with None=>None|Some(j,(t,ls))=>Some(j,(mark n t,ls))end) |_=>p end.
Definition rounds(i:N):nat:=if i=?156 then 575%nat else if(i=?157)||(i=?834)then(if i=?157 then 36%nat else 34%nat)else if(i<? 64) || (i=? 90) || (i=? 91)then O else 1%nat.
Lemma YlXf i:local i=2*N.of_nat(rounds i).
Proof. unfold local,rounds;destruct(i=?156),((i=?157)||(i=?834)),(i=?157),((i<? 64) || (i=? 90) || (i=? 91));reflexivity. Qed.
Definition tag i p:=wticks(N.to_nat(levy i)) (mark(rounds i)p).
Definition stamped:=List.map(fun '(i,(k,p))=>(i,(k,tag i p)))measured_words.
Definition book:=fromAList stamped.
Lemma YlXg i k p:lookup i(fromAList measured_words)=Some(k,p) ->lookup i book=Some(k,tag i p).
Proof.
unfold book,stamped;rewrite !lookup_fromAList;generalize measured_words.
induction l as[|[j[n q]]l IH];[discriminate|].
cbn[List.map ALOOKUP];destruct(decide(j=i))as[->|N];[intros[= -> ->];reflexivity|auto].
Qed.
End QdnO.
Module QdnP.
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
Import Qa3x Qdmb Qdmn.
Import QdnF QdnN QdnO.
Fixpoint inside(n:nat) (p:stackLang.prog 64):stackLang.prog 64:=match p with|Seq x y=>Seq(inside n x)(inside n y) |If c r i x y=>If c r i(inside n x)(inside n y) |Loop x=>Loop(ticks n(inside n x)) |Call(Some(x,lab))d h=>Call(Some(inside n x,lab))d(match h with None=>None|Some(y,k)=>Some(inside n y,k)end) |_=>p end.
Definition deploy(t:N*stackLang.prog 64):=let '(i,p):=t in(i,match p with|Seq h b=>Seq h(ticks(N.to_nat(levy i)) (inside(lcount(rounds i))b)) |_=>p end).
Definition ds:=List.map deploy Qdmn.ds.
Definition raw:=QdnF.compile ds.
Definition allocated:=stack_alloc.compile(backend.data_conf baselineBackendConfig)raw.
Definition measured_removed:=stack_remove.compile false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location allocated.
Definition metered:=stack_names.compile YRG measured_removed.
Lemma raw_eq:QdnF.compile ds=raw.
Proof. reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile(backend.data_conf baselineBackendConfig)raw=allocated.
Proof. reflexivity. Qed.
Lemma removed_eq:stack_remove.compile false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof. reflexivity. Qed.
Lemma renamed_eq:stack_names.compile YRG measured_removed=metered.
Proof. reflexivity. Qed.
End QdnP.
Module QdnQ.
Import Qdmb QdnP.
Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. vm_cast_no_check(eq_refl(emitted StackNames.renamed)). Qed.
End QdnQ.
Module QdnR.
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
Import Qdmb QdnP.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked:labels_ok measured_sections.
Proof. split;vm_compute;reflexivity. Qed.
Lemma guest_calling_convention:EVERY(fun p=>call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute;reflexivity. Qed.
Lemma guest_entry_pc:loc_to_pc 0 0 measured_sections=Some 0.
Proof. vm_compute;reflexivity. Qed.
Lemma installed_renamed {c F} (s:labSem.state 64 c F)co save regs0:labSem.code s=measured_sections ->ptr_reg s=10 ->len_reg s=11 ->ptr2_reg s=12 ->len2_reg s=13 ->link_reg s=1 -> ~failed s -> (forall i,FST(SND(co i))=[]) ->labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in(cfg,MAP prog_to_section ps)) -> ~ (link_reg s IN save) -> (forall k i n,k IN save ->io_regs s n i k=None) -> (forall k n,k IN save ->cc_regs s n k=None) -> (forall x,x IN mem_domain s ->w2n x MOD 8=0) -> (forall x,x IN shared_mem_domain s ->w2n x MOD 8=0) ->state_rel(make_init(fromAList metered)co regs0 save s)s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H;rewrite lookup_fromAList in H. split.
+rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map,Forall_forall in A. exact(A _(ALOOKUP_In _ _ _ H)).
+rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with|- _/\ _=>split end;try assumption;try(rewrite link,len;discriminate);try(rewrite link,ptr;discriminate);try(rewrite link,len2;discriminate);try(rewrite link,ptr2;discriminate).
+intros i. destruct(co i)as[cfg[ps bs]]eqn:E. specialize(empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+rewrite cod;exact(proj1(labels_ok_imp _ guest_labels_checked)).
+unfold good_dimindex;vm_compute;auto.
Qed.
End QdnR.
Module QdnS.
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
  Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qa1s.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.
Import Qa40 Qa41 QmN.
Import LabPrice Qa1p Qa1r Qa43.
Local Opaque YUg Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QdOH QdOL QdOO QdOR Qdmv QdnR Qdmb QdnQ.
Definition guest_lab_start input ms:=align_dm(align_sdm(make_init(machineConfig baselineSubmission) (sourceFfi input)bootstrapEndpoint(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain ms measured_sections(lab_to_target.compile ac) (get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w 3788(fun _=>(YUg,[])))).
Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite<- Sections.sections_eq. exact erased. Qed.
  Theorem weighted_run_halts cost input ms ticks out u:Yko1 cost=true ->target_state_rel riscvTarget bootstrapEndpoint ms ->labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->Ykn2 input ms(YKD cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast&mem&ptr&dm&sdm&Hp&Hgis&Hshared&A2&A4&Ab&le&room&disj&B0&B1&B2&B3&B4&bits&names&meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok&mmio&size).
destruct YakZ as(_&F&Sh).
assert(pos:lab_to_target.pos YUg=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaNl(filter_skip Sections.sections)nativeCode YUg Yaka)as P.
change(lab_to_target.pos YaNl)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YUg,[])) (labels YUg) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YUg,[]))YaNl YUg ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];split;[intros;exact oracle|];split;[exact YakX|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact Yaka|];split;[exact F|];split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];split;[rewrite Sh;exact mmio|];split;[right;exact YakY|];split;[exact baseline_mmio_min_index|];split;[exact size|];intros ffis Eq;discriminate Eq)measured_sections filtered_same ticks out u run)as(layout&labs&check&machine&tie&v&halt&trace&light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _=>set(st:=s)in*;set(p:=pc)in*;set(aa:=a)in*end.
pose proof(Ykny cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine)) (Yko2 cost layout labs checked check))as covered.
destruct(Yko9 cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt ltac:(discriminate)mc aa ms eq_refl(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps&ms' &B&done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End QdnS.
Module QdnT.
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
Import Qa3p Qa3x.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa43.
Import HostMemory.
Import Artifacts.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qdmb QdnP QdnR QdnS.
Local Opaque metered measured_sections.
Definition named_start input ms:=stack_to_labProof.make_init(fromAList metered)stack_oracle(MAP(stack_names.find_name YRG) [2;3;4])Yakb(guest_lab_start input ms).
Lemma named_start_related input ms:stack_to_labProof.state_rel(named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed;try reflexivity;try discriminate.
- change(~(1 IN Yakb)). unfold Yakb;rewrite<-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
Qed.
Lemma named_entry_location input ms:loc_to_pc 0 0(labSem.code(guest_lab_start input ms))=Some(pc(guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End QdnT.
Module QdnU.
Import Base.
Import alist sptree.
Import ZArith.
Import QdNw QdNx QdNz QdOM QdOV QdOe QdON QdnP.
Open Scope Z_scope.
  Definition guest_wdata:table_data:=mk_data[ (0%N,body(Some(-35245)) (Some 2876) (Some 2888),None); (1%N,body None None(Some 4),None); (2%N,body None None(Some 4),None); (4%N,body(Some 8)None(Some 11),None); (5%N,body None(Some 9)None,None); (6%N,body(Some 16)None None,None); (64%N,body(Some(-35425)) (Some 2696) (Some 2708),None); (65%N,body(Some(-35618)) (Some 2503) (Some 2515),None); (66%N,body None(Some 4) (Some 12),None); (67%N,body(Some 24)None None,None); (68%N,body(Some(-10)) (Some 19) (Some 27),None); (69%N,body(Some 5)None None,None); (70%N,body(Some 7)None None,None); (71%N,body(Some(-17)) (Some 14) (Some 22),None); (72%N,body(Some 5)None None,None); (73%N,body(Some 7)None None,None); (74%N,body(Some(-18)) (Some 14) (Some 22),None); (75%N,body(Some 5)None None,None); (76%N,body(Some 7)None None,None); (77%N,body(Some(-111))None None,None); (78%N,body(Some(-112))None None,None); (79%N,body(Some(-23))None None,None); (80%N,body(Some(-41))None None,None); (81%N,body(Some 14)None None,None); (82%N,body(Some 30)None None,None); (83%N,body(Some 14)None None,None); (84%N,body(Some(-1))None None,None); (85%N,body(Some 8)None None,None); (86%N,body(Some(-1))None None,None); (87%N,body(Some 10)None(Some 17),None); (88%N,body(Some(-1))None None,None); (89%N,body(Some 3)None(Some 7),None); (90%N,body(Some(-61)) (Some 3) (Some 11),None); (91%N,body(Some(-32))None(Some(-12)),None); (92%N,body(Some(-10))None None,None); (93%N,body(Some(-10))None None,None); (94%N,body(Some(-23)) (Some 10) (Some 17),None); (95%N,body(Some(-15)) (Some 20) (Some 28),None); (96%N,body(Some(-16)) (Some 20) (Some 28),None); (97%N,body(Some(-42))None None,None); (98%N,body(Some(-11)) (Some 24) (Some 33),None); (99%N,body(Some(-9))None None,None); (100%N,body(Some 1)None None,None); (101%N,body(Some(-6))None None,None); (102%N,body(Some(-44))None None,None); (103%N,body(Some(-9))None None,None); (104%N,body(Some(-29))None(Some 7),None); (105%N,body(Some(-1))None None,Some(body(Some(-1))None None)); (106%N,body(Some(-19))None None,None); (107%N,body(Some(-18))None None,None); (108%N,body(Some(-19))None None,None); (109%N,body(Some(-18))None None,None); (110%N,body(Some(-5))None(Some 21),None); (111%N,body(Some 5)None None,None); (112%N,body(Some 5)None None,Some(body(Some 5)None None)); (113%N,body(Some 5)None None,Some(body(Some 5)None None)); (114%N,body(Some 5)None None,None); (115%N,body(Some 2)None None,None); (116%N,body(Some(-12))None None,Some(body(Some(-12))None None)); (117%N,body(Some(-99))None None,Some(body(Some(-99))None None)); (118%N,body(Some 35)None None,Some(body(Some 35)None None)); (119%N,body(Some(-17))None None,None); (120%N,body(Some(-31))None(Some 7),None); (121%N,body(Some(-79))None(Some 7),None); (122%N,body(Some(-67))None None,None); (123%N,body(Some(-41))None None,None); (124%N,body(Some 49)None None,None); (125%N,body(Some 18)None None,Some(body(Some 18)None None)); (126%N,body(Some(-39))None None,None); (127%N,body(Some(-37))None(Some 10),None); (128%N,body(Some(-32))None(Some 86),Some(body(Some(-35))None(Some 83))); (129%N,body(Some 21) (Some(-19)) (Some 111),None); (130%N,body(Some 16) (Some(-22)) (Some 109),None); (131%N,body(Some 31) (Some(-9)) (Some 122),Some(body(Some 28) (Some(-12)) (Some 119))); (132%N,body(Some 15)None None,None); (133%N,body(Some 85) (Some 34) (Some 164),None); (134%N,body(Some 99) (Some 47) (Some 178),None); (135%N,body(Some 20) (Some(-20)) (Some 125),None); (136%N,body(Some 8) (Some(-32)) (Some 104),None); (137%N,body(Some(-111))None None,Some(body(Some(-111))None None)); (138%N,body(Some(-111))None(Some 7),None); (139%N,body(Some(-102))None(Some 18),None); (140%N,body(Some(-110))None(Some 42),None); (141%N,body(Some(-1))None None,None); (142%N,body(Some(-1))None None,None); (143%N,body(Some(-6))None(Some 7),None); (144%N,body(Some 0)None(Some 11),None); (145%N,body(Some(-3))None(Some 7),None); (146%N,body(Some(-14))None(Some 7),Some(body(Some(-17))None(Some(-14)))); (147%N,body(Some(-4))None(Some 7),None); (148%N,body(Some(-130))None(Some 34),None); (149%N,body(Some 0) (Some 29) (Some 39),None); (150%N,body(Some 45)None None,None); (151%N,body(Some 18)None(Some 7),None); (152%N,body(Some(-36))None(Some 7),None); (153%N,body(Some(-199))None(Some 47),None); (154%N,body(Some(-13))None(Some 7),None); (155%N,body(Some 184) (Some 29) (Some 39),None); (156%N,body(Some(-15942))None(Some 7),None); (157%N,body(Some(-16014))None(Some 7),None); (158%N,body(Some(-16345))None(Some 24),None); (159%N,body None(Some 0)None,None); (160%N,body(Some(-89)) (Some(-20)) (Some 7),None); (161%N,body(Some(-20)) (Some 7) (Some 8),None); (162%N,body(Some(-32)) (Some 18) (Some 20),None); (163%N,body(Some(-20)) (Some 7) (Some 8),None); (164%N,body(Some(-32)) (Some(-6)) (Some 7),None); (165%N,body(Some(-6)) (Some 19) (Some 29),None); (166%N,body(Some(-31)) (Some 18) (Some 20),None); (167%N,body(Some(-35)) (Some 7) (Some 7),None); (168%N,body(Some(-2)) (Some(-59)) (Some 7),None); (169%N,body(Some(-76)) (Some 18) (Some 20),None); (170%N,body(Some(-106)) (Some 5) (Some 7),None); (171%N,body(Some(-88)) (Some(-22)) (Some 7),None); (172%N,body(Some(-44))None None,None); (173%N,body(Some(-44))None None,None); (174%N,body(Some(-2))None(Some 7),None); (175%N,body(Some(-3))None(Some 7),None); (176%N,body(Some(-12))None(Some 7),None); (177%N,body(Some(-2))None(Some 7),None); (178%N,body(Some(-11))None(Some(-2)),None); (179%N,body(Some(-31))None(Some 7),None); (180%N,body(Some(-14))None(Some(-4)),None); (181%N,body(Some(-3))None(Some 7),None); (182%N,body(Some 1) (Some 34) (Some 42),None); (183%N,body(Some(-31)) (Some 29) (Some 37),None); (184%N,body(Some(-44))None None,None); (185%N,body(Some(-41))None None,None); (186%N,body(Some(-38))None(Some 15),None); (187%N,body(Some(-39))None(Some 15),None); (188%N,body(Some 3) (Some 26) (Some 33),None); (189%N,body(Some(-61)) (Some 40) (Some 47),None); (190%N,body(Some 28) (Some 40) (Some 46),None); (191%N,body(Some(-286)) (Some 43) (Some 50),None); (192%N,body(Some(-49)) (Some 18) (Some 25),None); (193%N,body(Some(-33))None(Some 19),None); (194%N,body(Some(-34))None(Some 11),None); (195%N,body(Some 2)None None,None); (196%N,body(Some 2)None None,None); (197%N,body(Some(-55))None None,None); (198%N,body(Some(-32)) (Some 41) (Some 48),None); (199%N,body(Some(-408)) (Some 36) (Some 45),None); (200%N,body(Some(-440)) (Some 31) (Some 40),None); (201%N,body(Some 2)None None,None); (202%N,body(Some(-35))None(Some 13),None); (203%N,body(Some(-112))None(Some 21),None); (204%N,body(Some(-35))None(Some 17),None); (205%N,body(Some(-17))None(Some 26),Some(body(Some(-20))None(Some 23))); (206%N,body(Some(-40))None(Some 7),None); (207%N,body(Some 42)None(Some 58),None); (208%N,body(Some(-18))None(Some 54),None); (209%N,body(Some(-20))None(Some 52),None); (210%N,body(Some(-26))None(Some 21),None); (211%N,body(Some(-32))None(Some 7),None); (212%N,body(Some(-96))None(Some 25),None); (213%N,body(Some(-28))None(Some 19),None); (214%N,body(Some(-19))None(Some 53),None); (215%N,body(Some(-15)) (Some(-55)) (Some 81),None); (216%N,body(Some 23) (Some(-17)) (Some 128),None); (217%N,body(Some(-18)) (Some(-52)) (Some 81),None); (218%N,body(Some(-15)) (Some(-49)) (Some 84),None); (219%N,body(Some(-23))None(Some 24),None); (220%N,body(Some 28)None None,None); (221%N,body(Some 20)None None,None); (222%N,body(Some(-50))None None,None); (223%N,body(Some(-87))None(Some 7),None); (224%N,body(Some(-68))None(Some 7),None); (225%N,body(Some(-33))None(Some 92),None); (226%N,body(Some(-82))None(Some 77),None); (227%N,body(Some(-125)) (Some(-72)) (Some 103),None); (228%N,body(Some(-32))None(Some 23),None); (229%N,body(Some 53)None(Some 139),None); (230%N,body(Some 12)None(Some 38),None); (231%N,body(Some(-27)) (Some(-91)) (Some 65),None); (232%N,body(Some(-16432)) (Some 38) (Some 47),None); (233%N,body(Some(-13)) (Some 40) (Some 81),None); (234%N,body(Some 2261) (Some 10) (Some 20),None); (235%N,body(Some(-184)) (Some(-59)) (Some 18),None); (236%N,body(Some(-84))None(Some 23),None); (237%N,body(Some(-282)) (Some 38) (Some 48),None); (238%N,body(Some(-354)) (Some 52) (Some 62),None); (239%N,body(Some(-526)) (Some 63) (Some 69),None); (240%N,body(Some(-422)) (Some 54) (Some 65),None); (241%N,body(Some(-205)) (Some 37) (Some 45),None); (242%N,body(Some(-216)) (Some 40) (Some 49),None); (243%N,body(Some(-438)) (Some 62) (Some 70),None); (244%N,body(Some(-208))None(Some 18),None); (245%N,body None(Some 0)None,None); (246%N,body(Some(-2))None(Some 6),None); (247%N,body(Some 20)None(Some 23),None); (248%N,body(Some 122) (Some 69) (Some 136),None); (249%N,body(Some 61) (Some 429) (Some 435),None); (250%N,body(Some(-3)) (Some(-59)) (Some 7),None); (251%N,body(Some(-1)) (Some(-16)) (Some 7),None); (252%N,body(Some(-56)) (Some 20) (Some 29),None); (253%N,body(Some 268) (Some 110) (Some 115),None); (254%N,body(Some(-227)) (Some 5) (Some 7),None); (255%N,body(Some(-31)) (Some 2) (Some 22),None); (256%N,body(Some 6) (Some 374) (Some 380),Some(body(Some 3) (Some 371) (Some 377))); (257%N,body(Some(-987)) (Some 38) (Some 47),None); (258%N,body(Some(-257)) (Some(-46)) (Some 31),None); (259%N,body(Some(-4561)) (Some 40) (Some 49),None); (260%N,body(Some(-1099)) (Some 55) (Some 64),None); (261%N,body(Some(-791)) (Some 55) (Some 64),None); (262%N,body(Some(-798)) (Some 55) (Some 64),None); (263%N,body(Some(-896)) (Some 55) (Some 64),None); (264%N,body(Some(-588)) (Some 55) (Some 64),None); (265%N,body(Some(-365)) (Some 56) (Some 60),None); (266%N,body(Some(-2188)) (Some 73) (Some 77),None); (267%N,body(Some(-7359)) (Some 54) (Some 63),None); (268%N,body(Some(-72))None(Some 19),None); (269%N,body(Some(-70)) (Some 23) (Some 24),None); (270%N,body(Some(-127)) (Some 38) (Some 38),None); (271%N,body(Some(-98)) (Some 32) (Some 35),None); (272%N,body(Some(-53)) (Some 23) (Some 24),None); (273%N,body(Some(-30)) (Some 21) (Some 23),None); (274%N,body(Some(-1814)) (Some 27) (Some 31),None); (275%N,body(Some(-107)) (Some 48) (Some 57),None); (276%N,body(Some(-263)) (Some 32) (Some 41),None); (277%N,body(Some(-16581)) (Some 52) (Some 62),None); (278%N,body(Some(-110)) (Some 11) (Some 20),None); (279%N,body(Some(-36)) (Some(-72)) (Some 60),None); (280%N,body(Some(-24)) (Some(-58)) (Some 75),None); (281%N,body(Some 4) (Some(-46)) (Some 79),None); (282%N,body(Some(-10)) (Some 37) (Some 44),None); (283%N,body(Some(-16)) (Some 64) (Some 106),None); (284%N,body(Some 0) (Some 10) (Some 20),None); (285%N,body(Some(-33223)) (Some 26) (Some 72),None); (286%N,body None(Some 0)None,None); (287%N,body(Some(-32692)) (Some 29) (Some 39),None); (288%N,body(Some(-92))None None,None); (289%N,body(Some(-104)) (Some 25) (Some 29),None); (290%N,body(Some(-57))None None,None); (291%N,body(Some(-36))None(Some 19),None); (292%N,body(Some(-208)) (Some 36) (Some 44),None); (293%N,body(Some(-73)) (Some 7) (Some 15),None); (294%N,body(Some(-37))None(Some 26),None); (295%N,body(Some 12) (Some 33) (Some 41),None); (296%N,body(Some 27) (Some 39) (Some 44),Some(body(Some 24) (Some 36) (Some 41))); (297%N,body(Some 23) (Some 37) (Some 43),Some(body(Some 20) (Some 34) (Some 40))); (298%N,body(Some(-108)) (Some 29) (Some 39),None); (299%N,body(Some 11)None None,None); (300%N,body(Some(-12)) (Some 45) (Some 44),None); (301%N,body(Some(-32)) (Some 46) (Some 48),None); (302%N,body(Some(-24)) (Some 43) (Some 36),None); (303%N,body(Some(-17)) (Some 58) (Some 59),None); (304%N,body(Some 13) (Some 85) (Some 86),None); (305%N,body(Some(-14)) (Some 8) (Some 22),None); (306%N,body(Some(-32)) (Some(-19)) (Some 7),Some(body(Some(-35)) (Some(-22)) (Some(-23)))); (307%N,body(Some(-116)) (Some(-103)) (Some 21),None); (308%N,body(Some 7) (Some 35) (Some 42),Some(body(Some 4) (Some 32) (Some 39))); (309%N,body(Some(-10)) (Some 20) (Some 34),None); (310%N,body(Some(-106)) (Some 11) (Some 32),None); (311%N,body(Some(-97)) (Some 37) (Some 57),None); (312%N,body(Some(-38)) (Some 56) (Some 58),None); (313%N,body(Some(-6)) (Some 42) (Some 43),None); (314%N,body(Some(-72)) (Some 59) (Some 61),None); (315%N,body(Some(-28)) (Some 76) (Some 58),None); (316%N,body(Some(-51)) (Some(-39)) (Some 7),None); (317%N,body(Some(-3)) (Some(-7)) (Some 7),None); (318%N,body(Some(-68)) (Some(-17)) (Some 7),None); (319%N,body(Some(-36)) (Some 12) (Some 33),None); (320%N,body(Some(-147)) (Some 26) (Some 46),None); (321%N,body(Some(-4)) (Some 33) (Some 40),None); (322%N,body(Some(-63)) (Some(-3)) (Some 20),None); (323%N,body(Some(-7))None None,None); (324%N,body(Some(-33)) (Some 43) (Some 52),None); (325%N,body(Some(-2)) (Some 15) (Some 24),None); (326%N,body(Some(-61))None(Some(-23)),None); (327%N,body(Some(-3)) (Some(-40)) (Some 7),None); (328%N,body(Some(-3)) (Some(-10)) (Some 7),None); (329%N,body(Some(-1)) (Some(-40)) (Some 7),None); (330%N,body(Some(-3)) (Some 14) (Some 20),None); (331%N,body(Some(-107)) (Some 4) (Some 11),None); (332%N,body(Some(-113)) (Some 56) (Some 66),None); (333%N,body(Some(-385)) (Some 56) (Some 59),None); (334%N,body(Some 23)None(Some 66),None); (335%N,body(Some(-70)) (Some 23) (Some 24),None); (336%N,body(Some(-112)) (Some 33) (Some 35),None); (337%N,body(Some(-123)) (Some 41) (Some 39),None); (338%N,body(Some(-30)) (Some 21) (Some 23),None); (339%N,body(Some(-53)) (Some 23) (Some 24),None); (340%N,body(Some(-41)) (Some 21) (Some 23),None); (341%N,body(Some(-30)) (Some 21) (Some 23),None); (342%N,body(Some(-111)) (Some 29) (Some 33),None); (343%N,body(Some(-116)) (Some 29) (Some 33),None); (344%N,body(Some(-111)) (Some 29) (Some 33),None); (345%N,body(Some(-1255)) (Some 11) (Some 21),None); (346%N,body(Some(-1249)) (Some 23) (Some 32),None); (347%N,body(Some 2)None None,None); (348%N,body(Some 6)None None,None); (349%N,body(Some 2)None None,None); (350%N,body(Some 6)None None,None); (351%N,body(Some 4)None None,None); (352%N,body(Some 6)None None,None); (353%N,body(Some 6)None None,None); (354%N,body(Some(-7))None None,None); (355%N,body(Some 2)None None,None); (356%N,body(Some 3)None None,None); (357%N,body(Some(-107)) (Some 48) (Some 57),None); (358%N,body(Some(-102))None(Some 30),None); (359%N,body(Some(-6))None(Some(-24)),None); (360%N,body(Some(-35))None(Some 7),None); (361%N,body(Some(-68))None(Some 23),None); (362%N,body(Some(-33))None(Some 24),None); (363%N,body(Some(-269))None(Some 47),None); (364%N,body(Some(-35))None(Some 34),None); (365%N,body(Some(-68)) (Some(-263)) (Some 50),None); (366%N,body(Some(-43))None(Some 22),None); (367%N,body(Some(-492)) (Some 5) (Some 36),None); (368%N,body(Some(-501)) (Some(-4)) (Some 27),None); (369%N,body(Some(-16334))None(Some 39),None); (370%N,body(Some(-16804)) (Some 31) (Some 61),None); (371%N,body(Some(-16812)) (Some 23) (Some 53),None); (372%N,body(Some(-16812)) (Some 23) (Some 53),None); (373%N,body(Some(-16812)) (Some 23) (Some 53),None); (374%N,body(Some(-16812)) (Some 23) (Some 53),None); (375%N,body(Some(-16812)) (Some 23) (Some 53),None); (376%N,body(Some(-16812)) (Some 23) (Some 53),None); (377%N,body(Some(-1)) (Some(-65)) (Some 7),None); (378%N,body(Some(-273)) (Some(-23)) (Some 35),None); (379%N,body(Some(-286)) (Some 42) (Some 53),None); (380%N,body(Some(-16432)) (Some 38) (Some 47),None); (381%N,body(Some(-16694)) (Some 60) (Some 71),None); (382%N,body(Some(-16688)) (Some 66) (Some 75),None); (383%N,body(Some(-42))None None,None); (384%N,body(Some(-81))None(Some 21),None); (385%N,body(Some(-237)) (Some(-78)) (Some 33),None); (386%N,body(Some 94) (Some 119) (Some 129),None); (387%N,body(Some 82) (Some 108) (Some 117),None); (388%N,body(Some(-180)) (Some(-16)) (Some 29),None); (389%N,body(Some(-38)) (Some(-37)) (Some 28),None); (390%N,body(Some 5)None None,None); (391%N,body(Some(-35)) (Some(-1)) (Some 7),None); (392%N,body(Some(-198))None(Some 21),None); (393%N,body(Some 26) (Some 43) (Some 46),None); (394%N,body(Some 43) (Some 62) (Some 66),None); (395%N,body(Some(-106)) (Some 32) (Some 41),None); (396%N,body(Some(-35)) (Some 35) (Some 43),None); (397%N,body(Some(-16430)) (Some 37) (Some 46),None); (398%N,body(Some(-16432)) (Some 47) (Some 57),None); (399%N,body(Some(-16431)) (Some 57) (Some 68),None); (400%N,body(Some(-31)) (Some(-23)) (Some 34),None); (401%N,body(Some(-16444)) (Some 67) (Some 80),None); (402%N,body(Some(-17)) (Some(-72)) (Some 19),None); (403%N,body(Some(-16450)) (Some 66) (Some 79),None); (404%N,body(Some(-74)) (Some 36) (Some 44),None); (405%N,body(Some(-46)) (Some 45) (Some 55),None); (406%N,body(Some(-74)) (Some 36) (Some 44),None); (407%N,body(Some(-46)) (Some 45) (Some 55),None); (408%N,body(Some(-15)) (Some(-297)) (Some 21),None); (409%N,body(Some(-36))None(Some 27),None); (410%N,body(Some(-263)) (Some(-161)) (Some 34),None); (411%N,body(Some(-27)) (Some(-48)) (Some 35),None); (412%N,body(Some(-229))None(Some 32),None); (413%N,body(Some(-76)) (Some 46) (Some 55),None); (414%N,body(Some(-41)) (Some(-51)) (Some 33),None); (415%N,body(Some(-46)) (Some 56) (Some 67),None); (416%N,body(Some(-2))None(Some 7),None); (417%N,body(Some(-76)) (Some 46) (Some 55),None); (418%N,body(Some(-76)) (Some 46) (Some 55),None); (419%N,body(Some(-166)) (Some 1) (Some 47),None); (420%N,body(Some(-308)) (Some 52) (Some 61),None); (421%N,body(Some(-30)) (Some(-115)) (Some 34),None); (422%N,body(Some(-186)) (Some(-16)) (Some 46),None); (423%N,body(Some(-175)) (Some 15) (Some 60),None); (424%N,body(Some(-336)) (Some 27) (Some 46),None); (425%N,body(Some(-35)) (Some 35) (Some 43),None); (426%N,body(Some(-261)) (Some(-217)) (Some 36),None); (427%N,body(Some(-720)) (Some 64) (Some 72),None); (428%N,body(Some(-306)) (Some 59) (Some 71),None); (429%N,body(Some(-303)) (Some 59) (Some 71),None); (430%N,body(Some(-313)) (Some 55) (Some 67),None); (431%N,body(Some(-16690)) (Some 35) (Some 43),None); (432%N,body(Some(-35)) (Some(-56)) (Some 7),None); (433%N,body(Some(-175)) (Some(-40)) (Some 25),None); (434%N,body(Some(-10))None None,None); (435%N,body(Some 7) (Some 34) (Some 42),None); (436%N,body(Some(-9)) (Some 29) (Some 37),None); (437%N,body(Some(-31)) (Some 8) (Some 15),None); (438%N,body(Some 31) (Some 61) (Some 71),None); (439%N,body(Some(-34)) (Some 25) (Some 33),None); (440%N,body(Some(-25)) (Some(-22)) (Some 7),None); (441%N,body(Some(-82)) (Some 41) (Some 50),None); (442%N,body(Some(-72)) (Some 36) (Some 45),None); (443%N,body(Some(-28)) (Some 46) (Some 49),None); (444%N,body(Some(-78)) (Some 41) (Some 47),None); (445%N,body(Some(-37)) (Some 40) (Some 47),None); (446%N,body(Some(-27)) (Some 35) (Some 44),None); (447%N,body(Some(-32)) (Some(-4)) (Some 33),None); (448%N,body(Some(-24)) (Some 1) (Some 47),None); (449%N,body(Some(-122)) (Some(-134)) (Some 36),None); (450%N,body(Some(-221)) (Some(-226)) (Some 38),None); (451%N,body(Some(-34))None(Some 7),None); (452%N,body(Some(-28))None(Some 35),None); (453%N,body(Some(-31))None(Some 34),None); (454%N,body(Some(-71)) (Some(-128)) (Some 7),None); (455%N,body(Some(-240)) (Some(-102)) (Some 18),None); (456%N,body(Some(-17))None None,None); (457%N,body(Some(-3)) (Some 30) (Some 34),None); (458%N,body(Some(-19)) (Some 52) (Some 60),None); (459%N,body(Some(-859)) (Some 76) (Some 84),None); (460%N,body(Some(-199)) (Some(-30)) (Some 7),None); (461%N,body(Some(-67)) (Some(-6)) (Some 7),None); (462%N,body(Some(-5))None None,None); (463%N,body(Some(-8))None None,None); (464%N,body(Some(-4))None(Some 7),None); (465%N,body(Some 4)None(Some 18),None); (466%N,body(Some 31)None(Some 38),None); (467%N,body(Some(-5))None(Some 19),None); (468%N,body(Some(-7))None None,None); (469%N,body(Some(-17)) (Some(-5))None,None); (470%N,body(Some(-8)) (Some(-4))None,None); (471%N,body(Some 4) (Some(-36)) (Some 7),None); (472%N,body(Some 25)None(Some 20),None); (473%N,body(Some 7)None None,None); (474%N,body(Some 20)None None,None); (475%N,body(Some(-31)) (Some(-30))None,None); (476%N,body(Some(-17)) (Some(-10)) (Some 7),None); (477%N,body(Some(-7)) (Some 3) (Some 21),None); (478%N,body(Some(-27)) (Some(-6)) (Some 12),None); (479%N,body(Some(-12))None(Some 29),None); (480%N,body(Some(-23))None(Some 25),None); (481%N,body(Some(-9))None(Some 44),None); (482%N,body(Some(-3)) (Some(-10)) (Some 7),None); (483%N,body(Some(-20)) (Some(-11)) (Some 45),None); (484%N,body(Some(-123))None(Some 7),None); (485%N,body(Some(-152)) (Some 31) (Some 40),None); (486%N,body(Some(-5))None None,None); (487%N,body(Some(-110)) (Some 29) (Some 39),None); (488%N,body(Some(-118)) (Some 24) (Some 34),None); (489%N,body(Some(-236)) (Some 37) (Some 47),None); (490%N,body(Some 9)None None,None); (491%N,body(Some 6)None None,None); (492%N,body(Some(-15)) (Some(-3))None,None); (493%N,body(Some(-25))None(Some 32),None); (494%N,body(Some(-35)) (Some 35) (Some 43),None); (495%N,body(Some(-27))None(Some 43),None); (496%N,body(Some(-14)) (Some 36) (Some 45),None); (497%N,body(Some(-65)) (Some(-21)) (Some 13),None); (498%N,body(Some(-84)) (Some(-21)) (Some 13),None); (499%N,body(Some(-152)) (Some(-21)) (Some 13),None); (500%N,body(Some(-37)) (Some(-21)) (Some 67),None); (501%N,body(Some 32) (Some 32) (Some 122),None); (502%N,body(Some(-22)) (Some(-21)) (Some 80),None); (503%N,body(Some 46) (Some 46) (Some 136),None); (504%N,body(Some(-56)) (Some(-21)) (Some 60),None); (505%N,body(Some(-68)) (Some(-21)) (Some 39),None); (506%N,body(Some(-261)) (Some(-21)) (Some 13),None); (507%N,body(Some(-51)) (Some(-21)) (Some 13),None); (508%N,body(Some(-82)) (Some(-21)) (Some 13),None); (509%N,body(Some(-81)) (Some(-21)) (Some 13),None); (510%N,body(Some(-82)) (Some(-21)) (Some 13),None); (511%N,body(Some(-81)) (Some(-21)) (Some 13),None); (512%N,body(Some(-64)) (Some(-21)) (Some 13),None); (513%N,body(Some(-84)) (Some(-17)) (Some 13),None); (514%N,body(Some(-51)) (Some(-21)) (Some 13),None); (515%N,body(Some(-51)) (Some(-21)) (Some 13),None); (516%N,body(Some(-51)) (Some(-21)) (Some 13),None); (517%N,body(Some(-28)) (Some(-17)) (Some 13),None); (518%N,body(Some(-42)) (Some(-21)) (Some 13),None); (519%N,body(Some(-52)) (Some(-21)) (Some 13),None); (520%N,body(Some(-52)) (Some(-21)) (Some 13),None); (521%N,body(Some(-57)) (Some(-21)) (Some 13),None); (522%N,body(Some(-130)) (Some(-17)) (Some 13),None); (523%N,body(Some(-16393)) (Some(-21)) (Some 13),None); (524%N,body(Some 24)None(Some 21),None); (525%N,body(Some(-43)) (Some(-17)) (Some 13),None); (526%N,body(Some(-80)) (Some(-21)) (Some 13),None); (527%N,body(Some 6) (Some 9) (Some 29),None); (528%N,body(Some 6) (Some 9) (Some 29),None); (529%N,body(Some 9) (Some 6) (Some 14),None); (530%N,body(Some(-30)) (Some(-21)) (Some 18),None); (531%N,body(Some(-39)) (Some(-21)) (Some 13),None); (532%N,body(Some(-46)) (Some(-16)) (Some 38),None); (533%N,body(Some 6) (Some 9) (Some 29),None); (534%N,body(Some(-43)) (Some(-7)) (Some 13),None); (535%N,body(Some(-23)) (Some(-21)) (Some 13),None); (536%N,body(Some(-132)) (Some 9) (Some 18),None); (537%N,body(Some(-15)) (Some 9) (Some 16),None); (538%N,body(Some 31)None None,None); (539%N,body(Some 24) (Some 9) (Some 21),None); (540%N,body(Some 1)None None,None); (541%N,body(Some(-20)) (Some(-35))None,None); (542%N,body(Some(-37)) (Some 6) (Some 14),None); (543%N,body(Some 4) (Some 6) (Some 14),None); (544%N,body(Some(-49)) (Some 6) (Some 14),None); (545%N,body(Some(-17)) (Some 23) (Some 30),None); (546%N,body(Some(-356)) (Some(-20)) (Some 14),None); (547%N,body(Some(-224))None(Some 32),None); (548%N,body(Some(-234)) (Some(-164)) (Some 32),None); (549%N,body(Some(-536)) (Some(-21)) (Some 22),None); (550%N,body(Some(-1087)) (Some 6) (Some 13),None); (551%N,body(Some(-252)) (Some(-17)) (Some 20),None); (552%N,body(Some(-303)) (Some 6) (Some 13),None); (553%N,body(Some(-7)) (Some 6) (Some 28),None); (554%N,body(Some(-83)) (Some 19) (Some 57),None); (555%N,body(Some(-6)) (Some 6) (Some 29),None); (556%N,body(Some(-7)) (Some 6) (Some 28),None); (557%N,body(Some 0) (Some 6) (Some 19),None); (558%N,body(Some(-142)) (Some 11) (Some 17),None); (559%N,body(Some 7) (Some 10) (Some 30),None); (560%N,body(Some(-61)) (Some(-18)) (Some 16),None); (561%N,body(Some(-46)) (Some 0) (Some 35),None); (562%N,body(Some 6) (Some 9) (Some 29),None); (563%N,body(Some(-47)) (Some(-1)) (Some 34),None); (564%N,body(Some 1) (Some 6) (Some 20),None); (565%N,body(Some(-50)) (Some 56) (Some 67),None); (566%N,body(Some(-81)) (Some 25) (Some 57),None); (567%N,body(Some(-139)) (Some(-19)) (Some 19),None); (568%N,body(Some 6) (Some 9) (Some 29),None); (569%N,body(Some(-92)) (Some(-21)) (Some 13),None); (570%N,body(Some(-105)) (Some 19) (Some 57),None); (571%N,body(Some(-45)) (Some 52) (Some 64),None); (572%N,body(Some 7)None None,None); (573%N,body(Some 2) (Some 6) (Some 21),None); (574%N,body(Some(-43)) (Some(-17)) (Some 13),None); (575%N,body(Some(-24)) (Some 6) (Some 86),None); (576%N,body(Some(-48)) (Some(-21)) (Some 13),None); (577%N,body(Some(-5)) (Some 6) (Some 30),None); (578%N,body(Some 9) (Some 12) (Some 32),None); (579%N,body(Some 9) (Some 12) (Some 32),None); (580%N,body(Some 9) (Some 12) (Some 32),None); (581%N,body(Some 9) (Some 12) (Some 32),None); (582%N,body(Some(-13)) (Some 6) (Some 19),None); (583%N,body(Some 9) (Some 12) (Some 32),None); (584%N,body(Some(-16499)) (Some 139) (Some 148),None); (585%N,body(Some(-35)) (Some(-24)) (Some 24),None); (586%N,body(Some(-18)) (Some(-20)) (Some 14),None); (587%N,body None(Some(-20)) (Some 14),None); (588%N,body(Some(-1082)) (Some 7) (Some 34),None); (589%N,body(Some(-6))None(Some 15),None); (590%N,body(Some(-29)) (Some(-83)) (Some 7),None); (591%N,body(Some(-52)) (Some 67) (Some 80),None); (592%N,body(Some(-66)) (Some 61) (Some 70),None); (593%N,body(Some(-114)) (Some 57) (Some 66),None); (594%N,body(Some(-57)) (Some 52) (Some 64),None); (595%N,body(Some 3) (Some(-39)) (Some 7),None); (596%N,body(Some(-324)) (Some 54) (Some 66),None); (597%N,body(Some 44)None(Some 27),None); (598%N,body(Some 242) (Some 535) (Some 549),None); (599%N,body(Some 546) (Some 549) (Some 574),None); (600%N,body(Some(-10)) (Some 7) (Some 16),None); (601%N,body(Some 9) (Some 79) (Some 80),None); (602%N,body(Some(-38)) (Some 16) (Some 41),None); (603%N,body(Some 237) (Some 243) (Some 269),None); (604%N,body(Some 18)None None,None); (605%N,body(Some(-63)) (Some 65) (Some 76),None); (606%N,body(Some 177) (Some 234) (Some 259),None); (607%N,body(Some(-16814)) (Some 10) (Some 18),None); (608%N,body(Some(-155)) (Some 31) (Some 58),None); (609%N,body(Some 23)None None,None); (610%N,body(Some(-24)) (Some 54) (Some 57),None); (611%N,body(Some(-53))None(Some 27),None); (612%N,body(Some(-37)) (Some 76) (Some 69),None); (613%N,body(Some 13) (Some 8) (Some 16),None); (614%N,body(Some(-16440)) (Some 41) (Some 50),None); (615%N,body(Some(-32972)) (Some 43) (Some 52),None); (616%N,body(Some(-53)) (Some 76) (Some 84),None); (617%N,body(Some(-16615)) (Some 7) (Some 14),None); (618%N,body(Some(-33062)) (Some 19) (Some 23),None); (619%N,body(Some 298) (Some 307) (Some 334),None); (620%N,body(Some(-63))None(Some 18),None); (621%N,body(Some(-3)) (Some 31) (Some 60),None); (622%N,body(Some 107) (Some 141) (Some 170),None); (623%N,body(Some 179) (Some 202) (Some 231),None); (624%N,body(Some 174) (Some 197) (Some 226),None); (625%N,body(Some 74) (Some 123) (Some 149),None); (626%N,body(Some 156) (Some 11) (Some 21),None); (627%N,body(Some(-97))None None,None); (628%N,body(Some(-7))None None,None); (629%N,body(Some(-6))None None,None); (630%N,body(Some 5)None(Some 7),None); (631%N,body(Some(-233))None(Some 35),None); (632%N,body(Some 140) (Some 11) (Some 21),None); (633%N,body(Some(-21))None None,None); (634%N,body(Some(-279))None(Some 27),None); (635%N,body(Some(-90))None None,None); (636%N,body(Some(-44))None None,None); (637%N,body(Some(-88))None None,None); (638%N,body(Some(-34))None(Some 7),None); (639%N,body(Some(-73))None(Some 21),None); (640%N,body(Some(-38))None(Some 7),None); (641%N,body(Some(-201)) (Some 52) (Some 60),None); (642%N,body(Some(-28))None(Some 15),None); (643%N,body(Some(-108))None(Some 22),None); (644%N,body(Some(-11))None(Some 32),Some(body(Some(-14))None(Some 29))); (645%N,body(Some(-57))None(Some 55),None); (646%N,body(Some 139)None(Some 251),None); (647%N,body(Some(-23))None(Some 24),None); (648%N,body(Some 28)None None,None); (649%N,body(Some 20)None None,None); (650%N,body(Some(-86))None(Some 276),None); (651%N,body(Some(-22))None(Some 215),None); (652%N,body(Some(-154))None(Some 180),None); (653%N,body(Some(-5))None(Some 197),None); (654%N,body(Some 145)None(Some 427),None); (655%N,body(Some 135) (Some 154) (Some 378),None); (656%N,body(Some 102) (Some 143) (Some 369),None); (657%N,body(Some 717) (Some 348) (Some 357),None); (658%N,body(Some(-11))None(Some 32),None); (659%N,body(Some(-98))None(Some 22),None); (660%N,body(Some(-34))None(Some 18),None); (661%N,body(Some(-39))None(Some 7),Some(body(Some(-42))None(Some 1))); (662%N,body(Some(-26))None(Some 20),None); (663%N,body(Some(-46))None(Some 0),None); (664%N,body(Some(-21))None(Some 57),None); (665%N,body(Some(-127))None(Some 28),None); (666%N,body(Some(-79))None(Some 55),None); (667%N,body(Some(-37))None(Some 22),None); (668%N,body(Some(-167)) (Some 42) (Some 50),None); (669%N,body(Some(-169)) (Some 40) (Some 49),None); (670%N,body(Some(-22)) (Some 14) (Some 43),None); (671%N,body(Some(-33)) (Some 45) (Some 55),None); (672%N,body(Some(-35))None(Some 33),None); (673%N,body(Some(-35))None(Some 23),None); (674%N,body(Some(-36))None(Some 7),None); (675%N,body(Some(-35))None(Some 21),None); (676%N,body(Some(-49))None None,None); (677%N,body(Some(-30))None None,None); (678%N,body(Some(-101))None(Some 17),None); (679%N,body(Some(-71))None(Some 18),None); (680%N,body(Some(-217))None(Some 34),None); (681%N,body(Some(-57))None None,None); (682%N,body(Some(-710)) (Some 52) (Some 61),None); (683%N,body(Some(-139)) (Some(-68)) (Some 23),None); (684%N,body(Some(-521)) (Some 55) (Some 65),None); (685%N,body(Some(-189)) (Some 79) (Some 100),None); (686%N,body(Some(-143))None(Some 18),None); (687%N,body(Some(-72))None(Some 18),None); (688%N,body(Some(-36))None(Some 35),None); (689%N,body(Some(-37))None(Some 7),None); (690%N,body(Some(-31))None(Some 13),None); (691%N,body(Some(-595)) (Some 39) (Some 49),None); (692%N,body(Some(-96)) (Some(-41)) (Some 37),None); (693%N,body(Some(-1755)) (Some 41) (Some 51),None); (694%N,body(Some 550) (Some 633) (Some 739),None); (695%N,body(Some 10)None(Some 40),None); (696%N,body(Some 86) (Some 95) (Some 175),None); (697%N,body(Some(-135))None(Some 26),None); (698%N,body(Some 21) (Some 39) (Some 52),None); (699%N,body(Some 27) (Some 63) (Some 71),None); (700%N,body(Some 608) (Some 756) (Some 766),None); (701%N,body(Some(-93)) (Some 30) (Some 39),None); (702%N,body(Some(-86)) (Some 31) (Some 40),None); (703%N,body(Some 462) (Some 736) (Some 748),None); (704%N,body(Some 8836) (Some 13) (Some 22),None); (705%N,body(Some(-3))None None,None); (706%N,body(Some 3)None None,Some(body(Some 3)None None)); (707%N,body(Some(-19))None None,None); (708%N,body(Some 1)None None,None); (709%N,body(Some(-19))None None,None); (710%N,body(Some 5)None(Some 33),None); (711%N,body(Some(-46))None(Some 7),None); (712%N,body(Some 15)None(Some 39),None); (713%N,body(Some 0)None(Some 28),None); (714%N,body(Some(-399))None(Some 7),Some(body(Some(-402))None(Some(-374)))); (715%N,body(Some(-404))None(Some 2),None); (716%N,body(Some(-374))None(Some 32),None); (717%N,body(Some(-404))None(Some 2),None); (718%N,body(Some(-9))None None,Some(body(Some(-9))None None)); (719%N,body(Some(-24))None(Some 7),None); (720%N,body(Some 31)None(Some 60),None); (721%N,body(Some(-336))None(Some 81),None); (722%N,body(Some 12)None(Some 50),None); (723%N,body(Some(-395))None(Some 14),Some(body(Some(-398))None(Some 11))); (724%N,body(Some(-372))None(Some 14),None); (725%N,body(Some 128)None(Some 7),None); (726%N,body(Some 63)None(Some 71),None); (727%N,body(Some 66)None(Some 92),None); (728%N,body(Some(-415))None(Some 23),None); (729%N,body(Some(-102))None(Some 15),None); (730%N,body(Some(-103))None(Some 15),None); (731%N,body(Some(-21))None None,None); (732%N,body(Some 15)None None,None); (733%N,body(Some 20)None(Some 30),None); (734%N,body(Some 32)None(Some 43),None); (735%N,body(Some 8)None(Some 65),None); (736%N,body(Some 99)None(Some 106),None); (737%N,body(Some 22)None(Some 33),None); (738%N,body(Some 65)None(Some 72),None); (739%N,body(Some(-1027))None(Some 8),None); (740%N,body(Some(-668))None(Some 88),None); (741%N,body(Some 3)None(Some 14),None); (742%N,body(Some(-774))None(Some 7),None); (743%N,body(Some(-1744))None(Some 41),None); (744%N,body(Some(-228)) (Some 42) (Some 51),None); (745%N,body(Some(-374))None(Some 40),None); (746%N,body(Some(-102))None(Some 15),None); (747%N,body(Some(-103))None(Some 15),None); (748%N,body(Some(-213))None(Some 15),None); (749%N,body(Some 122)None(Some 137),None); (750%N,body(Some 37)None(Some 98),None); (751%N,body(Some 317)None(Some 328),None); (752%N,body(Some(-8900)) (Some 42) (Some 50),None); (753%N,body(Some(-263)) (Some 40) (Some 49),None); (754%N,body(Some(-12738)) (Some 40) (Some 115),None); (755%N,body(Some(-102))None(Some 15),None); (756%N,body(Some(-305))None(Some 28),None); (757%N,body(Some(-300)) (Some 38) (Some 48),None); (758%N,body(Some(-26428)) (Some 71) (Some 78),None); (759%N,body(Some(-26438)) (Some 61) (Some 68),None); (760%N,body(Some 229)None(Some 244),None); (761%N,body(Some(-48176)) (Some 64) (Some 72),None); (762%N,body(Some(-4662))None(Some 167),None); (763%N,body(Some(-518)) (Some 39) (Some 49),None); (764%N,body(Some(-278)) (Some 51) (Some 62),None); (765%N,body(Some(-336080)) (Some 101) (Some 99),None); (766%N,body(Some 100)None None,None); (767%N,body(Some(-7))None None,None); (768%N,body(Some(-102))None(Some 15),None); (769%N,body(Some 49)None(Some 61),None); (770%N,body(Some(-3828))None(Some 53),None); (771%N,body(Some(-123))None(Some 38),None); (772%N,body(Some(-111)) (Some 41) (Some 51),None); (773%N,body(Some(-1010))None(Some 109),None); (774%N,body(Some(-1122))None(Some 26),Some(body(Some(-1125))None(Some 23))); (775%N,body(Some 133)None(Some 162),None); (776%N,body(Some(-1808)) (Some 40) (Some 125),None); (777%N,body(Some(-87)) (Some 61) (Some 72),Some(body(Some(-90)) (Some 58) (Some 69))); (778%N,body(Some(-131))None(Some 15),None); (779%N,body(Some 5)None None,None); (780%N,body(Some(-102))None(Some 15),None); (781%N,body(Some 88)None(Some 99),None); (782%N,body(Some(-9518)) (Some 40) (Some 123),None); (783%N,body(Some(-90)) (Some 12) (Some 31),None); (784%N,body(Some(-242)) (Some 41) (Some 51),None); (785%N,body(Some(-86)) (Some 40) (Some 49),None); (786%N,body(Some(-2270)) (Some 39) (Some 101),Some(body(Some(-2273)) (Some 36) (Some 98))); (787%N,body(Some 223) (Some 211) (Some 273),None); (788%N,body(Some(-1702)) (Some 56) (Some 65),None); (789%N,body(Some(-206)) (Some 61) (Some 72),None); (790%N,body(Some(-7666)) (Some 40) (Some 125),None); (791%N,body(Some(-11740)) (Some 42) (Some 133),None); (792%N,body(Some(-28104)) (Some 51) (Some 61),None); (793%N,body(Some(-290)) (Some 51) (Some 61),None); (794%N,body(Some(-3)) (Some 2) (Some 84),None); (795%N,body(Some(-2273))None(Some 31),None); (796%N,body(Some(-7334))None(Some 67),None); (797%N,body(Some 17)None(Some 54),None); (798%N,body(Some(-1860)) (Some 40) (Some 275),None); (799%N,body(Some(-9256)) (Some 54) (Some 97),None); (800%N,body(Some(-4531)) (Some 41) (Some 50),None); (801%N,body(Some(-21767)) (Some 40) (Some 126),None); (802%N,body(Some(-207)) (Some 42) (Some 52),None); (803%N,body(Some(-7731)) (Some 39) (Some 49),None); (804%N,body(Some(-29707)) (Some 55) (Some 142),None); (805%N,body(Some 110) (Some 28) (Some 74),None); (806%N,body(Some 93) (Some 101) (Some 112),None); (807%N,body(Some(-19))None(Some 22),None); (808%N,body(Some(-337707)) (Some 41) (Some 51),None); (809%N,body(Some 8844) (Some 24) (Some 34),None); (810%N,body(Some 266) (Some 170) (Some 305),None); (811%N,body(Some 124) (Some 173) (Some 179),None); (812%N,body(Some 446) (Some 448) (Some 506),None); (813%N,body(Some 214) (Some 263) (Some 269),None); (814%N,body(Some(-81)) (Some 40) (Some 50),None); (815%N,body(Some 76) (Some 119) (Some 162),None); (816%N,body(Some 139) (Some 179) (Some 264),None); (817%N,body(Some(-59)) (Some 39) (Some 53),None); (818%N,body(Some 9854) (Some 8857) (Some 8866),None); (819%N,body(Some(-7))None None,None); (820%N,body(Some(-7))None None,None); (821%N,body(Some 235) (Some 236) (Some 289),None); (822%N,body(Some 37) (Some 101) (Some 107),None); (823%N,body(Some 415) (Some 432) (Some 490),None); (824%N,body(Some 127) (Some 191) (Some 197),None); (825%N,body(Some(-146)) (Some 6) (Some 15),None); (826%N,body(Some 46) (Some 104) (Some 147),None); (827%N,body(Some 109) (Some 164) (Some 249),None); (828%N,body(Some(-89)) (Some 24) (Some 38),None); (829%N,body(Some(-39))None(Some 16),None); (830%N,body(Some 29) (Some 26) (Some 38),None); (831%N,body(Some(-175)) (Some 41) (Some 64),None); (832%N,body(Some(-101)) (Some 30) (Some 40),None); (833%N,body(Some(-316)) (Some 39) (Some 49),None); (834%N,body(Some(-379)) (Some 11) (Some 18),None); (835%N,body(Some(-190))None(Some 19),None); (836%N,body(Some(-542)) (Some(-126)) (Some 32),None); (837%N,body(Some 325) (Some 602) (Some 615),None); (838%N,body(Some(-16362)) (Some 42) (Some 50),None); (839%N,body(Some(-141)) (Some(-65)) (Some 19),None); (840%N,body(Some(-109))None(Some 19),None); (841%N,body(Some(-41))None None,None); (842%N,body(Some(-138))None(Some 7),None); (843%N,body(Some(-434)) (Some(-3)) (Some 19),None); (844%N,body(Some(-10))None(Some 9),None); (845%N,body(Some(-28)) (Some 7) (Some 102),None); (846%N,body(Some(-39)) (Some 33) (Some 42),None); (847%N,body(Some(-211)) (Some 49) (Some 53),None); (848%N,body(Some(-1129)) (Some(-5)) (Some 7),None); (849%N,body(Some(-35)) (Some 12) (Some 28),None); (850%N,body(Some(-605)) (Some 53) (Some 64),None); (851%N,body(Some 23)None(Some 31),None); (852%N,body(Some 36) (Some 30) (Some 44),None); (853%N,body(Some(-331)) (Some 55) (Some 65),None); (854%N,body(Some(-33531)) (Some 36) (Some 46),None); (855%N,body(Some(-7))None None,None); (856%N,body(Some(-7))None None,None); (857%N,body(Some(-77))None(Some 26),None); (858%N,body(Some(-37)) (Some 25) (Some 36),None); (859%N,body(Some(-108)) (Some 30) (Some 40),None); (860%N,body(Some(-267)) (Some 154) (Some 167),None); (861%N,body(Some(-272)) (Some 173) (Some 187),None); (862%N,body(Some(-342)) (Some 25) (Some 40),None); (863%N,body(Some(-36593)) (Some 122) (Some 134),None); (864%N,body(Some(-5)) (Some 32) (Some 41),None); (865%N,body(Some(-192)) (Some 156) (Some 166),None); (866%N,body(Some(-79)) (Some 37) (Some 44),None); (867%N,body(Some(-1198)) (Some 129) (Some 145),None); (868%N,body(Some(-20101)) (Some 139) (Some 154),None); (869%N,body(Some(-103789)) (Some 29) (Some 38),None); (870%N,body(Some(-103781)) (Some 42) (Some 50),None); (871%N,body(Some(-103773)) (Some 55) (Some 62),None); (872%N,body(Some(-103765)) (Some 68) (Some 74),None); (873%N,body(Some(-103757)) (Some 81) (Some 86),None); (874%N,body(Some(-103749)) (Some 94) (Some 98),None); (875%N,body(Some(-103741)) (Some 107) (Some 110),None); (876%N,body(Some(-103733)) (Some 120) (Some 122),None); (877%N,body(Some 108) (Some 135) (Some 136),None) ]None.
Theorem guest_wtable_checked:YkoM Yknr(Z.of_N 13)guest_wdata QdnP.metered=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem guest_wentry_checked:Ykoy 13 guest_wdata 0 2875=true.
Proof. vm_compute;reflexivity. Qed.
End QdnU.
