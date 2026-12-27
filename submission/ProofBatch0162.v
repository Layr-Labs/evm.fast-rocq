From Candidate Require Import ProofBatch0031 ProofBatch0059 ProofBatch0061 ProofBatch0060 ProofBatch0044 ProofBatch0041 ProofBatch0000 ProofBatch0008 ProofBatch0035 ProofBatch0001 ProofBatch0027 ProofBatch0014 ProofBatch0009 ProofBatch0042 ProofBatch0055 ProofBatch0024 ProofBatch0005 ProofBatch0045 ProofBatch0013 ProofBatch0119 ProofBatch0153 ProofBatch0016 ProofBatch0003 ProofBatch0054 ProofBatch0026 ProofBatch0057 ProofBatch0028 ProofBatch0015 ProofBatch0095 ProofBatch0080 ProofBatch0066 ProofBatch0023 ProofBatch0037 ProofBatch0022 ProofBatch0067 ProofBatch0065 ProofBatch0064 ProofBatch0052 ProofBatch0019 ProofBatch0063 ProofBatch0046 ProofBatch0036 ProofBatch0004 ProofBatch0006 ProofBatch0012 ProofBatch0011 ProofBatch0029 ProofBatch0007 ProofBatch0017 ProofBatch0039 ProofBatch0020 ProofBatch0040 ProofBatch0032 ProofBatch0154 ProofBatch0010 ProofBatch0018 ProofBatch0033 ProofBatch0030 ProofBatch0025 ProofBatch0161 ProofBatch0021 ProofBatch0158 ProofBatch0068 ProofBatch0034 ProofBatch0038 ProofBatch0159 ProofBatch0155 ProofBatch0156 ProofBatch0075 ProofBatch0152 ProofBatch0149 ProofBatch0160 ProofBatch0157 ProofBatch0043 ProofBatch0071 ProofBatch0047 ProofBatch0069 ProofBatch0058 ProofBatch0051 ProofBatch0070 ProofBatch0078 ProofBatch0073 ProofBatch0151 ProofBatch0112 ProofBatch0053 ProofBatch0002 ProofBatch0049 ProofBatch0139 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0084 ProofBatch0093 ProofBatch0062 ProofBatch0136 ProofBatch0133 ProofBatch0111 ProofBatch0134 ProofBatch0126 ProofBatch0130 ProofBatch0137 ProofBatch0125 ProofBatch0138 ProofBatch0103 ProofBatch0076 ProofBatch0120 ProofBatch0129 ProofBatch0124 ProofBatch0077 ProofBatch0105 ProofBatch0094 ProofBatch0090 ProofBatch0056 ProofBatch0050 ProofBatch0074 ProofBatch0089 ProofBatch0132 ProofBatch0118 ProofBatch0081 ProofBatch0082 ProofBatch0096 ProofBatch0088 ProofBatch0102 ProofBatch0097 ProofBatch0091 ProofBatch0131 ProofBatch0127 ProofBatch0123 ProofBatch0116 ProofBatch0140 ProofBatch0106 ProofBatch0086 ProofBatch0087 ProofBatch0128 ProofBatch0142 ProofBatch0141 ProofBatch0072 ProofBatch0150 ProofBatch0147.
From InitE.InitE Require SourceAllocation SourceSemantics Challenge NatE SubmissionModel Observations Parameters BaselineCompiler SourceDeclarations MachineConfigCorrect MachineInterference SourceFacts BackendConfigFacts BaselineArtifactLayout.
From Galette Require Classical Base.
From Stdlib Require ZArith Lia List Setoid.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation HeaderInstallation BitmapSeparation ArtifactFacts NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word pan_simp pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem panProps crepSem crepProps pan_commonProps loopSem loopProps.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_to_lab lab_filter stack_alloc word_to_stack stack_rawcall stack_remove stack_names backend data_to_word bvl_to_bvi labLang lab_to_target word_to_word wordConvs word_depth word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove.
From Galette.cakeml.semantics Require ast fpSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof.
From InitE.Compilation Require StackNames WordPipeline Stack RawCalls CompilerConfig StackAllocation StackRemoval FrontendCrep FrontendLoops FrontendWords Sections Target Complete ConcreteCertificate Frontend Maximum.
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

Module QdJT.
Import Qj0 Qbx9.


Import QboI Qmc QxL.

Import Q3U Qa94 Qbfi QaUv QaVs.
Import Qbrw Qbjo.

Import Qbmf.
Import QZ4 Qoq QoB Qow QlN QDw QCY QVn Qo0 QZT QB5.
Import Q5j QaPJ Qa8c.
Import QaXK QaDL Qbjn Qu6 Qbme.
Import Qbdp Qa4b Qbmd Qa1A Qan Qa9 QT QU Qac QQ Qav Qak Qfb Qdk.
Import QQ0.
Import QSz Qu9.
Import QAz QeS QrX Qah3 Qsa QuX.
Import QbpP.
Import Qb4 Qcn QaZ.
Import QiV QahF QEE QZL.
Import Qqq Qq0 Qai QbS QaP QR3 QnN.
Import Qaa QbM QdL QbB QbN Qc2 QbI.
Import QG QN Qaq QaK QaS QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import Qagh Qoc QaUv.
Import QBz QnN QuQ.

Import Q6i QoD QyO QgQ Qb1.
Import Q3U Q5j Qu9.
Import QvK Qdm Qec.
Import QYx QaWw Qpk Qv4 QoB QbD Qxx Qai QDw Qaa QaS.

Import QT QN QaSE QQ QZ4 QCY QB5 Qak Qav Qfb Qdk Qdy Qax QbM QaOQ Qms QmP QaUo QyV Qzl QaUn QZT.
Import QavT.
Import QbS QJ.
Import QG Qow Qoq QlN QhD QmT QNw QVn Q9I Qo0 Q1n.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import Qagr QNw.
Import Qa5B.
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
Import QT QU QaI QaT QN QbQ Qa8 QoE Qng QdQ Qa0 QZ Qau.
Import Qfj Qat QgO Qax Qcs QaCE Qha QcP QQ Qeh.
Import Qash QeR QaC.
Import Qnt QhX.
Import QZk Qae QGH.
Import alist.
Import QiY QaKp QaM4 QZ Qnt Qat QaB.
Import Qxt.
Import QJ QU QdQ QaM QbQ Qa0 Qyp.
Import Qkp Qag Qcc QY Qg7.
Import Qato Qasi Qer.
Import Qyq Qaf.
Import QgJ Qi5 Qhg QcG Qli Qk2 Qje Qaw2 QQ QaF Qhm QjO.
Import Qgu Qfn QaI.
Import QaO Qhc Qa5t Qa5u Qiu Qboq.
Import QbBv Qbuu QhH Q4G Qf4 QgT.
Import Qa71 Qa2J.
Import QkQ Qhh QgF QdG QaAf Q2d QbV QyE QIO Qig.
Import QG QaTA QaRw QaB3 Qa3Z.
Import Qa9Z.
Import Qabo.
Import Qbuv QaOP QyU Qab.
Import Qbra QbJ6.
Import QrX Qsa QDl Qwv.
Import Qbt2 Qb6t QcfG Q4p Qa9y QcfH Qj0 QbKz Q0Y QM4 QrL Qav Qak Qvt.
Import panSem.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import QblG QaRw QG Qabo.
Import Qa5n Qaf.
Import Qbbz.
Import QaL.
Import Qny.

Import QciA QbPf QbPe Qj0 Qas9 QlW Qax.
Import Qab QkZ.
Import Qda Qgb Qj6.
Import QaM.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import QlJ QhA.
Import Qax.
Import QacI Qa9y Qas9 QajR Qmo QazM Qbx9 QbPf QkZ QauN Qkn Q4G Qa1A QlW QbUp QtU.
Import QcIh.
Import Qc5B QaAf Qcj QfG Qcs QYt QbiJ.

Import QO8 QW0 Qc5C QbqQ.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition walk_facts {F}(start:state 64 F):Prop:=mapped start /\(forall st,reached QG.entry_call start (function_body guestFn__node_rlp_fill) st ->guest_arenas st) /\
measured_finish_sites QG.entry_call start /\preserved_finish_links QG.entry_call start /\scratch_walk_sites QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup literal_indexed)).
intros input ctxt s0 k (D & Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0) in *.
assert(Roots:timed_driver_meter start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(seeded_executing_records input ctxt s0 k D Roots Next)as Records.
destruct(above_heads_supply_inputs input ctxt s0 k D Output Layout Records)as(Sites & Zero).
destruct(initialized_replay_ownership input ctxt s0 k D Sites Writers)as(Setters & Pools).
assert(P:state_root_disjoint_pools(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:execution_index_entries start).
{ apply(execution_entries_from_prefix input ctxt s0 k D Sites (Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(measured_walk_from_mixed_roots input ctxt s0 k D Sites (initialized_execution_index_rows input ctxt s0 k D)Entries P)as Measured.
pose proof(paired_fill_entry_arenas start M B Sites)as Fill;pose proof(measured_finish_preserves QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(installed_packed_walk start M Fill Pres)]]]].
Qed.
Local Opaque guest_table source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call (set_clock k s0) p n).
Definition tail_after:prog 64:=match fill_loop_tail with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:fill_loop_tail=Seq(While stack_guard rlp_walk)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(function_body guestFn__node_rlp_fill) with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill") then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(function_body guestFn_node_rlp) with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp") then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(function_body guestFn_node_hash) with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash") then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(function_body guestFn_mpt_root) with Some n=>n|None=>0 end.
Eval vm_compute in (tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(function_body guestFn__node_rlp_fill)=Some fill_paid /\
heap_quote rate full no_marks fill_only(function_body guestFn_node_rlp)=Some rlp_paid /\heap_quote rate full no_marks rlp_only(function_body guestFn_node_hash)=Some hash_paid /\
heap_quote rate full no_marks hash_only(function_body guestFn_mpt_root)=Some root_paid /\tail_price=1+(4+(tail_price-5)) /\0<fill_paid /\0<rlp_paid /\0<hash_paid /\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(function_body guestFn__node_rlp_fill)=[(fill_loop_tail,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn [marked_regions no_marks] in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst [[tag [key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m] l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP guest_table g=Some(args,(q,sh)) ->paid rate root start q u ->
forall f ps p sh n s,FLOOKUP guest_table f=Some(ps,(p,sh)) ->(if bool_decide(f=g) then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as <-.
rewrite D in Df;injection Df as _ -> _;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(function_body guestFn_mpt_root)root_paid.
Proof.
refine(covered_map _ _ _(covered_both _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env & Map & Arena & Sites & Protect & Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in *.
destruct quotes_checked as(Q0 & Q1 & Q2 & Q3 & Q4 & Tp & _);destruct bodies_named as(D1 & D2).
assert(None0:forall f ps p sh n s,FLOOKUP guest_table f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start fill_loop_tail tail_price).
{ intros s R M;destruct(installed_walk_tail start s Map Arena R)as(Ar & q & Packed);rewrite tail_shape in R |- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(mapped_preserved _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(function_body guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as <- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(function_body guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ decl_node_rlp_fill P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(function_body guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdJT.

Module QcIi.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import QbqQ.
Import QaAf.












Open Scope N_scope.
Local Opaque evaluate guest_table.



















Local Opaque root_lookup.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
 
Lemma work_more {F}(s:state 64 F) p a b:work_at s p a ->a<=b ->work_at s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=declared_cost (count_word "sw") (declared_cost zero
(1+((scan_cost (below (strlit "i") (var "cap")) storage_row r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(heap_credit_cap(globals s))as H;destruct(_ <? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root") then Some z else None.
Lemma root_body_pays {F} root(start:state 64 F)C z:paid C root start(function_body guestFn_mpt_root)z ->
forall f ps p sh n s,FLOOKUP guest_table f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as <-.
pose proof declmpt_root as D0;revert D0 P;generalize(function_body guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _ <- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=
bind (heap_quote c callee no_marks (paying za) slot_row) (fun r=>bind (heap_quote c callee no_marks (paying za) pass_rest) (fun t=>
bind (heap_quote c callee (mark_at "pass" (pass_cost r L t)) (paying za) storage_row) (fun r1=>
bind (region_quote no_marks no_loops callee touched_row) (fun r3=>bind (region_quote no_marks no_loops callee account_row) (fun r4=>bind (region_quote no_marks no_loops callee digest_phrase) (fun e=>
region_quote (mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c)) no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:root_counts root start L.
Hypothesis Env:reached_env root start callee.
Hypothesis Wit:reached_budget root start (function_body guestFn_mpt_from_witness) w.
Hypothesis Rootp:paid C root start (function_body guestFn_mpt_root) za.
Let Paying:=root_body_pays root start C za Rootp.
Local Opaque slot_row storage_row touched_row account_row pass_rest slot_rest digest_phrase scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start pass_row (pass_row_cost r L).
Proof.
intros Row s R M.
destruct phrases as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & E3).
rewrite E1 in R|-*;unfold pass_row_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn [zero eval] in Z;injection Z as <-.
pose proof(proj1(proj2 Counts)_ R1 M)as (tab & pos & Tab & Slot & Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(read_table_count _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _ (strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+ exact(f_equal (fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+ intros st y;exact(var_kept "icount" slot_row pos st y (f_equal (fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+ intros st H;exact H.
+ exact(f_equal (fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+ exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+ exact M.
+ apply bind_other_word;[discriminate|apply bind_same_word].
+ exact(bind_same_word _ (strlit "icount") pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(mapped_preserved _ _ _ _ Run M)(slot_rest_work u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start pass_rest t ->paid C root start pass_phrase (pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as (_ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn [zero eval] in Z;injection Z as <-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _ (strlit "pass")(panLang.Const(n2w 2))pass_row(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+ exact(f_equal (fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+ vm_compute;reflexivity.
+ intros st v _ _;reflexivity.
+ intros st _;reflexivity.
+ exact(f_equal (fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+ exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+ exact M.
+ apply bind_same_word.
+ vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(mapped_preserved _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start storage_row r1 ->reached_budget root start touched_row r3 ->
reached_budget root start account_row r4 ->reached_budget root start digest_phrase e ->
reached_budget root start cap_phrase (heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(work_at s cap_phrase (heap_cap_cost r1 r3 r4 w e L C)).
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
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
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

Local Opaque region_quote heap_quote cap_phrase pass_phrase mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:
marked_regions (mark_at "pass" a) storage_row=[(pass_phrase,a)] /\ marked_regions (mark_at "cap" b) replay=[(cap_phrase,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->reached_budget root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>region_reached root start no_marks callee p m Env (unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn [marked_regions no_marks] in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst [[tag [key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Pass:paid C root start pass_phrase (pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks (paying za) Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks (paying za) Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start storage_row r1).
{ refine(quote_marks C root start callee Env _ (paying za) Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks (pass_cost r L t) 0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1 (Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(region_reached root start _ _ replay n Env _ Q);apply listed_regions_sound;intros q m In.
rewrite(proj2(heap_root_marks 0 (heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QcIi.

Module Qc5D.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import QxF.
Local Opaque root_lookup.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qcrp Qaor QvP QanC QaoO Qamk QaIm.
Import Qc4N.
Import Qaos Qak3 Qamx Qaig QacI Qac8.
Import QcH6 Qdb.

Import QuS QFB QacH Q8a QaO.
Import finite_map.
Lemma call_specs {F} f cost P (s:state 64 F) vs body ls sh k r t:
@spec_ok F f (QFB.priced cost P) ->mapped s ->lookup_code guest_table f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls (dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work statement_steps body (set_locals ls (dec_clock s))=Some k ->
k<=cost vs /\ match r with Some(panSem.Return v)=>P vs v|_=>True end.
Proof.
intros Tp M L Run Nt K.
unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b ret]]|] eqn:D;[|discriminate L].
destruct(andb _ _) eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as [_ Sh];apply bool_decide_spec in Sh.
assert(Shapes:List.map snd ps=List.map (shape_of (a:=64)) vs).
{ clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]]. }
specialize(Tp ps b ret D (set_locals (FEMPTY |++ ZIP (map fst ps,vs)) (dec_clock s)) {|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|} vs (fun n=>n<=cost vs) (fun v _ n=>n<=cost vs /\P vs v) M (conj eq_refl (fun x=>eq_refl)) eq_refl Shapes (conj (fun _ H=>H) (fun _ _ _ H A=>conj H A)) r t k Run Nt K).
destruct r as[[]|];try solve[split;auto].
destruct Tp as(w & _ & T);exact T.
Qed.
End Qc5D.

Module QdJU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QN QQ QaF QJ Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QuS QFB QacH Q8a QaO.
Import finite_map.

Import Qc5D QU QT QN.
Import List.
Import extra.
Import ListNotations.
Lemma min_result {F} (s:state 64 F) args body ls rt v z j:
mapped s ->QJ.entry_call s (strlit "u256_to_be_min") args body ls rt ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
source_work statement_steps body (set_locals ls (dec_clock s))=Some j ->word_in 0 32 v.
Proof.
intros M(vs & _ & L & _) E W;rewrite(proj1 M)in L.
exact(proj2(call_specs _ _ _ _ _ _ _ _ _ _ _ (to_be_min_spec F) M L E ltac:(discriminate) W)).
Qed.
Lemma short_encode {F} (s:state 64 F) x y name body ls rt n:
mapped s ->has_word s name n ->w2n n<=32 ->
QJ.entry_call s (strlit "rlp_encode_bytes") [x;y;Var Local name] body ls rt ->
Qf4.work_at (set_locals ls (dec_clock s)) body 1440.
Proof.
intros M N B (vs & A & L & _) r t k E Nt W;rewrite(proj1 M)in L.
cbn [extra.OPT_MMAP eval] in A;unfold has_word in N;rewrite N in A.
assert(Shape:exists a b,vs=[a;b;ValWord n]).
{ revert A;generalize(eval s x),(eval s y);intros [a|][b|] Q;try discriminate Q;injection Q as <-;eauto. }
destruct Shape as(a & b & ->).
pose proof(proj1(call_specs _ _ _ _ _ _ _ _ _ _ _ (encode_bytes_spec F) M L E Nt W))as H.
change(k<=string_steps(w2n n))in H;unfold string_steps in H;lia.
Qed.
End QdJU.

Module QdJV.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qc5D Q8a.
Import QbqQ.
Import Qcrp QcIi QvP QanC QaoO Qamk QaIm.
Import QdJU QacH QeU.











Open Scope N_scope.
Local Opaque evaluate guest_table.

















Local Opaque root_lookup.


Local Opaque root_lookup.
 


Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma pays_post (PostV:panSem.v 64->Prop) key sh f args q (s:state 64 F) a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->work_at (set_locals ls (dec_clock s)) body a) ->takes s f args d ->
(forall body ls rt v z j, QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
source_work statement_steps body (set_locals ls (dec_clock s))=Some j ->PostV v) ->
(forall (u z:state 64 F) v,u=set_var key v (set_locals (locals s) z) ->child_run (DecCall key sh f args q) s q u ->mapped z ->PostV v ->pays C u q b) ->
mapped s ->pays C s (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;cbn [left];lia].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;cbn [left];lia].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J) as Paid.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;injection E as <- <-;cbn [left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;cbn [left];lia].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h H];rewrite H in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption) Mz (Post _ _ _ _ _ _ En B J) o2 y h Q) as P;change(room entry)with(room z)in P end.
injection E as <- <-;specialize(P good H).
match goal with |-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as <-;nia.
Qed.

End WithPost.













Open Scope N_scope.
Local Opaque evaluate guest_table.



















Local Opaque root_lookup.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).



Definition mslot n (p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min") then Some n else None|_=>None end.
Definition hot_slot:=fst(List.hd (panLang.Skip,0) (marked_regions (mslot 0) slot_row)).
Definition enc_slot:=nth_part 1 hot_slot.
Definition make_slot:=nth_part 1 enc_slot.
Definition copy_slot:=nth_part 1 make_slot.
Definition min_args:=match hot_slot with DecCall _ _ _ a _=>a|_=>[] end.
Definition enc_target:=match enc_slot with DecCall _ _ _ (a::_) _=>a|_=>panLang.Const(n2w 0) end.
Definition enc_source:=match enc_slot with DecCall _ _ _ (_::a::_) _=>a|_=>panLang.Const(n2w 0) end.
Lemma slot_shapes:hot_slot=DecCall (strlit "n") One (strlit "u256_to_be_min") min_args enc_slot /\
enc_slot=DecCall (strlit "w") One (strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")] make_slot /\
make_slot=DecCall (strlit "enc") One (strlit "alloc") [panLang.Const(n2w 40)] copy_slot.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slot_marks n:marked_regions (mslot n) slot_row=[(hot_slot,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque hot_slot enc_slot make_slot copy_slot min_args enc_target enc_source.
Definition make_fee C b:=statement_steps make_slot+(84+(b-C*40)).
Definition enc_fee C b:=statement_steps enc_slot+(1440+(make_fee C b-C*0)).
Definition slot_fee C b:=statement_steps hot_slot+(10000+(enc_fee C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:reached_env root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma slot_paid b:paid C root start copy_slot b ->paid C root start hot_slot (slot_fee C b).
Proof.
intros Copy s R M;destruct slot_shapes as(E1 & E2 & E3).
unfold slot_fee;rewrite E1 in R|-*.
refine(pays_post C (word_in 0 32) (strlit "n") One (strlit "u256_to_be_min") min_args enc_slot s 10000 (enc_fee C b) 0 _ (grows_takes s (strlit "u256_to_be_min") min_args M eq_refl) _ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min (bound_run _ _ _ _ _ _ _ _ _ En) En).
- intros body ls rt v z j;exact(min_result s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n] end.
unfold enc_fee;rewrite E2 in R1|-*.
refine(pays_bind C (strlit "w") One (strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")] make_slot u 1440 (make_fee C b) 0 _ (grows_takes u (strlit "rlp_encode_bytes") [enc_target;enc_source;Var Local(strlit "n")] Mu eq_refl) _ Mu).
+ intros body ls rt En;exact(short_encode u enc_target enc_source (strlit "n") _ _ _ n Mu ltac:(rewrite Eq;apply bind_same_word) (proj2 Post) En).
+ intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold make_fee;rewrite E3 in R2|-*.
refine(pays_bind C (strlit "enc") One (strlit "alloc") [panLang.Const(n2w 40)] copy_slot m 84 b 40 _ (args_take m (strlit "alloc") [panLang.Const(n2w 40)] Mm eq_refl) _ Mm).
* intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc (bound_run _ _ _ _ _ _ _ _ _ En) En).
* intros last t val -> Step3 Mt;exact(Copy _ (reached_child _ _ _ _ _ _ R2 Step3) Mt).
Qed.
End Cost.
End QdJV.

Module QdJW.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import QbqQ.
Import QcIi QvP QanC QaoO Qamk QaIm.
Import QdJV.











Open Scope N_scope.
Local Opaque evaluate guest_table.



















Local Opaque root_lookup.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Lemma mpt_code:code_of "mpt_from_witness" mpt_in.
Proof. unfold code_of;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n (p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness") then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd (panLang.Skip,0) (marked_regions (at_mpt 0) storage_row)).
Definition funding_tail:=nth_part 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[] end.
Lemma funding_shape:funding_site=DecCall (strlit "mpt") One (strlit "mpt_from_witness") funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions (at_mpt n) storage_row=[(funding_site,n)] /\ marked_regions (mark_at "pass" n) funding_tail=[(pass_phrase,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=statement_steps funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:root_counts root start L.
Hypothesis Env:reached_env root start callee.
Hypothesis Wit:reached_budget root start (function_body guestFn_mpt_from_witness) w.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site (fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(pays_body_bind C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run (strlit "mpt") One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(called_code _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _ (reached_child _ _ _ _ _ _ R Run) M).
- intros u z v -> Step Mz;exact(Tail _ (reached_child _ _ _ _ _ _ R Step) Mz).
Qed.
End Composition.












Open Scope N_scope.
Local Opaque evaluate guest_table.



















Local Opaque root_lookup.




Definition low_root_calc L c za callee w:=
bind (heap_quote c callee no_marks (paying za) copy_slot) (fun d=>bind (heap_quote c callee (mslot (slot_fee c d)) (paying za) slot_row) (fun r=>bind (heap_quote c callee no_marks (paying za) pass_rest) (fun t=>
bind (heap_quote c callee (mark_at "pass" (pass_cost r L t)) (paying za) funding_tail) (fun b=>
bind (heap_quote c callee (at_mpt (fee b)) (paying za) storage_row) (fun r1=>
bind (region_quote no_marks no_loops callee touched_row) (fun r3=>bind (region_quote no_marks no_loops callee account_row) (fun r4=>bind (region_quote no_marks no_loops callee digest_phrase) (fun e=>
region_quote (mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c)) no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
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
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->reached_budget root start replay n.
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
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1 (Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(region_reached root start _ _ replay n Env _ Q);apply listed_regions_sound;intros q m In.
rewrite(proj2(heap_root_marks 0 (heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdJW.

Module QdJX.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import QvP QaOF QbqQ.
Open Scope N_scope.
Lemma shifted {F} C (s:state 64 F) p b:paid_at C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le & Heap).
assert(Up:QxF.room s+depth<=room s)by(unfold QxF.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=QxF.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low & H);destruct(room_pointer low t H)as(hp & (hq & Hq & Lo & Hi) & R).
pose proof(room_at t hq Hq Hi)as Eq;unfold QxF.room,room,lift in *;destruct(N.ltb_spec(w2n heap_limit)(heap_credit(globals t)));lia. }
destruct r as[[]|];cbn [left];try lia;cbn [resumes] in *;rewrite(Low eq_refl);nia.
Qed.
End QdJX.

Module QcIj.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig.
Import QapB Qaod Qvt QyE QacI.
Import Qaos.
Import QcH6.
Import QvP QaOF Qc5C QdJT.
Import QbqQ QcIi QdJW QdJX.


















Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(function_body guestFn_compute_state_root).




Definition state_low_cost:N:=Eval vm_compute in match low_root_calc table_limit rate root_paid (over cached) capped_from_witness with Some n=>n|None=>0 end.
Lemma state_low_checked:low_root_calc table_limit rate root_paid (over cached) capped_from_witness=Some state_low_cost /\dead_cost replay<=state_low_cost.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Eval vm_compute in state_low_cost.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over capped_from_witness state_low_cost cached.
Theorem state_root_low:phase_ok StateRoot state_low_cost.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_root_counts(covered_both _ _ cached_prices_ok (covered_both _ _ from_witness_capped (covered_both _ _ (funded_mpt _ rate_covers) root_heap_paid))))).
intros input ctxt s0 k (Counts & Env & Bw & Fund & Rootp) en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)(proj2 state_low_checked)).
- refine(funded_root_paid replay en table_limit rate capped_from_witness root_paid(over cached)_(Counts en At _)_ _ _ _ _ _ _(proj1 state_low_checked)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+ vm_compute;reflexivity.
+ vm_compute;reflexivity.
+ intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+ intros s1 As;exact(Rootp s1(reached_trans _ _ _ _ _ _ At As)).
+ intros s1 As M1;exact(shifted _ _ _ _(Fund s1(reached_trans _ _ _ _ _ _ At As)M1)).
Qed.
End QcIj.

Module QbZN.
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
Import QbB Qjt QaO QaF Qhm QT QN.
Import QkT QFo QuS QFB.
Import Qa5q QbJ5 QtU Qxo QafS QbUn Qb0u QbUo Qaw2.
Import QL3 Q5g QacH Qyj QdG QcG Q8M QaKj Q9s QJ QIO QU QaM QbFs Qchh QaB2 QaPG Qhh QgT Qf4 QQ Qb6r Qawz Q8a QaPw.
Open Scope N_scope.
Import QaRk Qb6r.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition sort_by (vs:list (panSem.v 64)):N:=match vs with
| [_;panSem.Val (Word n);panSem.Val (Word e);_;_]=>(if w2n n<?half then N.min(width_price far_price)(width_price(pass_price(copy_steps(w2n e))(w2n n))) else 0)+copy_steps(w2n n*w2n e)+1000
| _=>0 end.
Lemma near_loop_price n (p src dst e:word 64) kind tmp aux mark w:w2n n<half ->0<w2n e ->
loop_price (fst QaB2.width_parts) (snd QaB2.width_parts)
[(strlit "width",ValWord (n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)] w
(N.min(width_price far_price)(width_price(pass_price(copy_steps(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s (pass_env n (width_word 0) (ValWord src) (ValWord dst) (ValWord e) kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold pass_env;cbn [assoc].
destruct(name_eqb_spec x (strlit "width")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "n")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "src")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "dst")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "esz")) as [->|];[exact(fun H=>H)|].
destruct(name_eqb_spec x (strlit "kind")) as [->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far (F:=G) s n 0 src dst e kind M En' Small ltac:(discriminate) Pos r t k E Nt K)as A.
pose proof(widths_work (F:=G) s n 0 (ValWord src) (ValWord dst) (ValWord e) kind M En' Small ltac:(discriminate) r t k E Nt K)as B.
change(moved_value(ValWord e))with(copy_steps(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with |- goes _ _ _ (_::_::_::?base) _ _ _ _ _ _=>apply(open_loop (fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]] end.
Theorem sort_sized_spec F:spec_ok F (strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced sort_by (fun _ _=>True) vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _ (function_body guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh [Pos [Hx Hr]].
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind [|tmp [|? ?]]]]]];try discriminate Sh;cbn [sort_need] in Pos.
cbn [sort_by] in Hx,Hr.
assert(Hc:copy_steps(w2n(n*e)%w)<=copy_steps(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite <-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold copy_steps;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=copy_steps(w2n n*w2n e))in *.
assert(EC:w2n n<half ->L0=N.min(width_price far_price)(width_price(pass_price(copy_steps(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases (w2n n) half) as [Small|Large].
- apply(open_priced L0 (fun l _=>exists (x:word 64) y z,l=loop_env (ValWord x) y z (panSem.Val (Word w1)) (panSem.Val (Word w0)) p n e kind tmp)).
+ rewrite(EC Small);apply near_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b (x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _ (_::?base) _ _ _ _ _ _=>apply(open_loop (fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]] end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=copy_steps(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(open_loop (fun l _ a=>l=loop_env (ValWord (n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0) p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a (-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply word_test in G;rewrite signed_negative in G by (assumption||(change (w2n (n2w 1:word 64)) with 1;unfold half;lia));discriminate G.
* walk;repeat match goal with H:_<=copy_steps(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p [|[[n]|?|? ?] [|[[e]|?|? ?] [|kd [|tm [|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn [sort_by].
unfold far_sort;assert(copy_steps(w2n n*w2n e)<=copy_steps domain_size)by(unfold copy_steps;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n /\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=copy_steps domain_size+1000).
Proof.
unfold panSem.ValWord;cbn [sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:copy_steps 40=1100)by(vm_compute;reflexivity).
assert(Cn:copy_steps(w2n n*40)<=300+800*w2n n)by(unfold copy_steps;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(copy_steps(w2n n*40)<=copy_steps domain_size)by(unfold copy_steps;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:width_price(pass_price 1100(w2n n))<=50000+240000*w2n n).
{ unfold width_price,QaPG.row_cost,pass_price,turn_price,step_price,gt_steps.
assert(S:statement_steps(QaB2.sort_loop QaB2.width_parts)<=20)by(vm_compute;discriminate).
generalize dependent(statement_steps(QaB2.sort_loop QaB2.width_parts));intros c S;lia. }
lia.
Qed.
End QbZN.

Module QbEW.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp.
Import Qaa QJ QbZN Qbxn.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=1000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=26000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(domain_top+300).
Definition account_out (d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val (Word c)=>w2n d<domain_top /\1<=w2n c /\w2n d+w2n c<=domain_top+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite <-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:copy_steps n<=300+20*n.
Proof. unfold copy_steps;lia. Qed.
Lemma string_affine n:string_steps n<=800+20*n.
Proof. unfold string_steps;lia. Qed.
Lemma string_cap n:string_steps n<=800+20*31104957928.
Proof. unfold string_steps,domain_size;lia. Qed.
Import QbJp.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=key_member_cost ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start (function_body guestFn_htab_has) s ->
evaluate(function_body guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work statement_steps (function_body guestFn_htab_has) s=Some k ->k<=key_member_cost.
Lemma member_spec_ok F root (start:state 64 F):quick_members root start ->QbcW.spec_ok root start (strlit "htab_has") member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh (X & Y) r t k E Nt K.
assert(D:option_map (fun d=>fst(snd d))(FLOOKUP guest_table (strlit "htab_has"))=Some(function_body guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(htab_has_spec F ps _ sh Eq s w vs (fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price) M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H]) r t k E Nt K)as G.
destruct r as [[]|];try exact(X k G).
destruct G as(w1 & Wt & Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=limited_keys read_limit.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) string_put);
(strlit "rlp_encode_word",priced (fun _=>380) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "rlp_put_u256",priced (fun _=>put_steps) (fun vs v=>written 1 41 (dst_arg vs) v));
(strlit "rlp_list_header_len",priced (fun _=>128) (fun _=>word_in 1 9));
(strlit "rlp_encode_list_header",priced (fun _=>390) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "memcpy",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>copy_steps (w2n n)|_=>0 end) copied);
(strlit "heap_mark",cost_only 100);(strlit "heap_release",cost_only 100);
(strlit "sorted_keys32",priced (fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced (fun _=>keys_price) (fun _=>local_rows));
(strlit "htab_get",cost_only get_price);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced from_be_steps (fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced sort_by (fun _ _=>True) vs w kx kr)].
Lemma encode_table_ok F root (start:state 64 F):
returned_at root start (function_body guestFn_htab_keys) local_rows ->quick_members root start ->
QbcW.specs_ok root start encode_table.
Proof.
intros R Quick;unfold encode_table;repeat refine(QbcW.specs_cons root start _ _ _ _ _).
all:try exact(QbcW.specs_nil root start).
all:try exact(site_keys root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:refine(QbcW.lift_spec root start _ _ _).
exact(encode_bytes_spec F). exact(encode_word_spec F). exact(put_u256_spec F). exact(list_header_len_spec F). exact(encode_list_header_spec F). exact(memcpy_spec F).
exact(mark_spec F). exact(release_spec F). exact(sorted_keys_spec F). exact(htab_get_spec F). exact(from_be_spec F). exact(sort_sized_spec F).
Qed.
 
Definition near (x:word 64):Prop:=w2n x<=domain_top+100.
Lemma small_add (x:word 64) k:w2n x<=domain_top+1000 ->k<=1000 ->w2n (x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite literal_value;unfold wrap,domain_top in *;lia. Qed.
Lemma cursor_add (x y:word 64):w2n x<=domain_top+1000 ->w2n y<=domain_top+1000 ->w2n (x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,domain_top in *;lia. Qed.
 
Lemma close_list (b c h:word 64):w2n b<domain_top ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=domain_top+1000 ->
let l:=(c-(b+n2w 9))%w in inside (b+h)%w (w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n (b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n (b+(h+l))%w<=domain_top+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9) by (unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n (b+h)%w=w2n b+w2n h) by (apply cursor_add;unfold domain_top in *;lia).
assert(Es:w2n (h+l)%w=w2n h+w2n l) by (apply cursor_add;unfold domain_top in *;lia).
assert(Et:w2n (b+(h+l))%w=w2n b+(w2n h+w2n l)) by (rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,domain_top in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as [Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape (v:panSem.v 64):shape_of v=Comb [One;One] ->exists a b:word 64,v=panSem.RStruct [panSem.Val (Word a);panSem.Val (Word b)].
Proof.
intro H;destruct v as [?|l|? ?];try discriminate H;cbn [shape_of] in H;injection H as H.
destruct l as [|x [|y [|? ?]]];try discriminate H;cbn [List.map MAP] in H;injection H as Hx Hy.
destruct x as [[a]|?|? ?];try discriminate Hx;destruct y as [[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb [One;One] |- _=>is_var v;apply pair_shape in H;destruct H as (? & ? & ->)
| H:local_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as [|?l|];try contradiction
| H:local_rows (panSem.RStruct ?l) |- _=>is_var l;destruct l as [|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change (w2n b<=read_limit) in H
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as [|?l|];try contradiction
| H:key_rows (panSem.RStruct ?l) |- _=>is_var l;destruct l as [|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change (few b) in H end.
Ltac picked:=match goal with |- context[EL 0 (?x::?l)]=>change (EL 0 (x::l)) with x;cbv beta iota| |- context[EL 1 (?x::?y::?l)]=>change (EL 1 (x::y::l)) with y;cbv beta iota end.
Ltac wstep:=first [exact I|picked|match goal with |- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,dst_arg in H;destruct H as (? & _)
| H:written _ _ _ _ |- _=>unfold written,dst_arg,word_in,panSem.ValWord in H;destruct H as (? & ? & ?)
| H:word_in _ _ _ |- _=>unfold word_in,panSem.ValWord in H;destruct H as (? & ?)
| H:string_put _ _ |- _=>unfold string_put in H;destruct H as (? & ? & ? & ? & ?)
| H:_<=string_steps ?x |- _=>pose proof(N.le_trans _ _ _ H (string_cap x));apply (fun G=>N.le_trans _ _ _ G (string_affine x)) in H
| H:_<=sort_by ?x |- _=>apply (fun G=>N.le_trans _ _ _ G (sort_by_far_cost x)) in H
| H:_<=copy_steps ?x |- _=>apply (fun G=>N.le_trans _ _ _ G (copy_affine x)) in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,put_steps,get_price,keys_price,far_sort_cost,domain_top in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:string_steps (w2n (n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:from_be_steps [x;ValWord (n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles (p:prog 64):list (prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[] end.
Definition loop_at k p:=nth k (whiles p) panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k (function_body guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta [account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account function_body panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n (?x+n2w ?k)%w]=>rewrite (small_add x k) by (sums;unfold domain_top in *;lia)
| |- context[w2n (?x+?y)%w]=>rewrite (cursor_add x y) by (sums;unfold domain_top in *;lia) end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n (?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n (c-(b+n2w 9))%w=w2n c-(w2n b+9)) by (rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with (_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_) by (sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption) ltac:(lia) ltac:(sums;lia) ltac:(sums;unfold domain_top in *;lia) In) as (L1 & L2 & L3);
try match c with (_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_) by (sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n (?x+n2w ?k)%w<_ |- _=>rewrite (small_add x k) in H by (sums;unfold domain_top in *;lia)
| H:w2n (?x+?y)%w<_ |- _=>rewrite (cursor_add x y) in H by (sums;unfold domain_top in *;lia) end.
Ltac norm_sum:=repeat match goal with H:?A<=domain_top+_ |- _=>match A with
| context[w2n (?x+n2w ?k)%w]=>rewrite (small_add x k) in H by (sums;unfold domain_top in *;lia)
| context[w2n (?x+?y)%w]=>rewrite (cursor_add x y) in H by (sums;unfold domain_top in *;lia) end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=domain_top+9 |- _=>generalize dependent x;intros end;try payload.
End QbEW.

Module QcIk.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qa6x QbcR.
Import QaTq QbZi.
Import finite_map alist.
Import Qa1j QbcR Qa6y QawZ Qae QakD.
Import QbZN.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Import QaYJ QbEW.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out (dst_arg vs) v k ->kr v w' k.
Definition account_turn:N:=26010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QaYJ.count_table.
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)] end.
Ltac opened_specs:=match goal with |- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota | |- keys_count _ _ _ _=>unfold keys_count;cbv beta iota end.
Ltac wstep::=first [exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac lwalk::=repeat first [third|match goal with |- item_spec _ _ _ _=>unfold item_spec;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t (ad m:panSem.v 64) total (va vt vr vi vc vs:panSem.v 64) w a (kx:N ->Prop) kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn ((strlit "j",ValWord j)::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs) w k) ->
goes count_table (Nat.add 20 n) (inner 0 (list_loop 2)) ((strlit "j",ValWord (n2w 0))::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::outer_env va vt vr vi vc vs) w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord (word_at w (t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs /\
inside (word_at w (t+n2w 48)%w) (w2n j*w2n (n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0 (-> & j & total' & -> & In & Co);unfold count_table,QaYJ.count_table,list_table,outer_env;reduce.
pose proof(cell_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qawz.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:row_read _ _ _ |- _=>destruct R as [R|R];[exfalso;lia|apply inside_cell in R;pose proof(next_prefix _ _ _ In R) as In'] end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem code_sizes_few n cp cnt (cl scap sc ad m:panSem.v 64) total j0 (va vt vr vi vc vs:panSem.v 64) w a (kx:N ->Prop) kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs) w' k) ->w2n j0=0 ->
goes count_table (Nat.add 20 n) (inner 1 (list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::outer_env va vt vr vi vc vs) w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::outer_env va vt vr vi vc vs /\
laid (cp+n2w 16)%w (w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0 (j & total' & -> & In & Co);unfold count_table,QaYJ.count_table,list_table,outer_env;reduce.
pose proof(laid_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qawz.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Ei:=step_word j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain (?c+(_+_))%w |- _=>rewrite field_add in R;pose proof(laid_step _ _ In ltac:(unfold rows_cap in *;lia) R) as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem sizes_few n x y total vt vr vc vs w a (kx:N ->Prop) kb kn kr h:w2n y<=account_rows ->a<=h ->
(forall k,k<=h+size_rate*(account_rows+1) ->kx k) ->
(forall i total' w' k,k<=h+10+size_rate*account_rows ->kn ((strlit "total",ValWord total')::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs) w' k) ->
goes count_table (Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord (n2w 0)) vc vs) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::outer_env (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs /\w2n i<=account_rows /\a0<=h+size_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold account_rows;split;lia].
- intros l0 w2 a0 (i & total' & -> & Ir & Co);unfold count_table,QaYJ.count_table,list_table,outer_env;reduce.
split;[apply Hx;unfold after,size_rate,account_rows,rows_cap in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qawz.signed_true i _ ltac:(unfold account_rows,rows_cap,half in *;lia) G) as [G1 G2].
assert(Ir2:w2n i+1<=account_rows) by lia.
assert(Ei:=step_word i ltac:(unfold account_rows,rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with (h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia|] end.
intros j t2 k9 Ck;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with (h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia| |reflexivity] end.
intros j3 t3 w3 k8 Ck3;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,size_rate,account_rows,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,size_rate,get_price,account_rows,rows_cap in *;split;lia].
+ apply Hn;unfold after,size_rate,account_rows,rows_cap in *;lia.
Qed.
Definition few_encode_cap:N:=account_turn*account_rows+account_rate*(domain_top+100)+2*account_cap.
Theorem encode_few n x y total buf p0 vt vr vc vs w a (kx:N ->Prop) kb kn kr h:w2n y<=account_rows ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn (encode_env p buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs) w' k) ->
goes count_table (Nat.add 60 n) (list_loop 3) (encode_env p0 buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord (n2w 0)) vc vs) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i p:word 64,l0=encode_env p buf total (panSem.RStruct [ValWord x;ValWord y]) vt vr (ValWord i) vc vs /\w2n i<=account_rows /\
(p=p0 \/w2n p0<=w2n p<=domain_top+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[unfold account_rows;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0 (i & p & -> & Ir & Pp & Co);unfold count_table,QaYJ.count_table,list_table,encode_env,outer_env;reduce.
assert(Gap:w2n p-w2n p0<=domain_top+50) by (destruct Pp as [->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*account_rows) by (apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qawz.signed_true i _ ltac:(unfold account_rows,rows_cap,half in *;lia) G) as [G1 G2].
assert(Ir2:w2n i+1<=account_rows) by lia.
assert(Ei:=step_word i ltac:(unfold account_rows,rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,dst_arg in O;first[is_var v;destruct v as [[?]|?|? ?];try contradiction|destruct O as (? & ? & ? & ?)] end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,domain_top in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,domain_top in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by (unfold domain_top in *;lia);split;[right;destruct Pp as [->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,domain_top in *;destruct Pp as [->|?];lia.
+ apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+size_rate*(account_rows+1)+2*far_sort_cost+10*keys_price.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,far_sort_cost,size_rate,account_rows,rows_cap,get_price,keys_price,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia.
Theorem tail_few ar i cap sr w (kx:N ->Prop):(forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->w2n (word_at w (t+n2w 24)%w)<=account_rows) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 list_tail [(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QaYJ.count_table,list_table;rewrite ?far_sort_literal.
cbv beta iota zeta delta [list_tail guestFn_build_block_access_list_rlp function_body panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,word_at ?v a=word_at w a,B:forall x,name_eqb x (strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v (strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(word_at v (t+n2w 24)%w)<=account_rows) by(rewrite A;apply Count;rewrite <-(B (strlit "bal_accounts") eq_refl);exact G) end.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with (h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|] end.
intros iA tA wA kA CA;unfold outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with (h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|] end.
intros iB pB wB kB CB;unfold encode_env,outer_env,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End QcIk.

Module QcIl.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QZd Qcs QfG Qa0 QXn.
Import QY Qaj Qci QJJ Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpe QaeV.
Import QNY QOe.
Import QN8 Qafu Qo2 QN7.
Import alignment.
Import Qar Qb0 Qog QXS QAy QQP Qh4 QiX Qd1 Qef QaX QAA QfX Qh7.

Import Qfu Qo2 QKd.
Import Qqs QyP Qpe Qtj Qdw Qba QVC Qafd Qadc Qbw.
Import Qe4 Qg5 Qei QcO Qj1 QkP Qi8 QcE Qe7.
Import QwD QcS QaD Qad7 Qaf Qbz QG.
Import Qf1 QhF Qt2 QRc QaeI.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbG QqN QN4 QCn Qcf.
Import QQB QmO Qb9 QmB QNY QaeW QN7 QOe QQF.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN4 QqN.

Import Qei.
Import QaeX.
Import Qko Qg2 QdS QaN QlK Qog.



Import QZJ.

Import QaF QaO QqM Qj2 Qgy QdG Qm4 Qft QfZ QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgZ Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCe QFy Qa1 QgB Q0J QadS Qsk QiU QUv Qaat.
Import QUF Qh9 Qju QTt Qae9 QtQ Qf4 QlC QeN Qab5 QR1 Qrc.
Import QT3 QBq QTL QhM QVe QCz QUY QW8 QW9 QYI.
Import QD7 QTM QjW QRB QRt Q38 QkE Qjj Qadm Qab4 QXR.
Import QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU.
Import QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H.
Import QahU QahX QKh QGo QpA QkD QJo QIQ QJv.
Import Qp5 QJB Qtm QFe Qfq Qeb QHr QJk QJG Qn0 QJy QKc.
Import QaH QJ6 QgW Qaw Qa2 QHu QKE QJP QuZ Qabt.
Import QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX.
Import Q47 Q0x QrC QMG QGj QRA QUN.
Import QM1 Qvj Qahh Qey Qjq Qain QahE Q8b QBD QEX.
Import Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI.
Import QKT QM0 QNe QM5 Qlw Qwo QNV Qbi Q1B QagZ.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgd QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qkg Qgh QiK QjN Qkh.
Import Qki QjS QcQ QkR Qll Qrb Qbx QjB Qqh Qod.
Import QiS.
Import Q1S QHK.

Import Ql2.

Import QYJ Qajs QakE QCZ.
Import QvD.

Import Base.
Import Qi4 Qhz Qor QDe QHv QLI QLW QIU QcL Qeu QalC QaY.
Import Qcp QJb QLf QKJ QMk QNJ QaiV QI0 QHe Qkc Qgt.
Import QeT QdK Qay Q9J Qan QbX QAh QGf QaZ Qbm.
Import QalF QvD Ql2 Q1S.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qama Qab Qqa QQD Qd4 Qtk QbH Qbo ProtectedGlobal.
Import Qd0 Q4W Qao Qcv Q9p.
Import QaaV QTN Q3n Q82 Qmx Qaja Q0X Qaka Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSw QSF Qbh QuB Qem QaL QaS.
Import QwJ QbL QeC Qjg QlF.
Import QlH Q6O Qh2 QdK Qid.

Import QaeJ Qej.
Import list.

Import QadH.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayr QiB QtW QfF Qcw QG Qeu Qar Qtc Qdf QaDg QaBI QaDh Qse QhU QQ QeT Qd4.

Import Qavm.
Import Q9x QawY Qapz Qawv.
Import QaSn.
Import Qdv QaB QsQ QsB QjS QcQ.
Import Qh2 Q6O.
Import QayX QaTn.
Import QaOA.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZ1 QlH Qrf QvD Qwh Qpe Qfu QyP.
Import Qht QN8 QNY QN7 QOe Ql2 QHK Qam.

Import QaYE QaXh QaZ2 Qa3D Qfx QkK QcR Qat QaM.

Import Qa47 Qa48 Qac QkD QhI QaRv Qe4 Qb9 Qef QkT Qae Qad.


Import Qa6q QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbh.

Import Qbxa Qcg QbR Qcx Qay Qgg QgU QT.


Import QbAF QaOA QbEx QGG Qah QJ Qa6p.



Import QL3 Q5g QacH QaKj Qawz QaPw Q8a QaRk QaSp Qa1j Qa6x QbcR Qa6y.
Import QakD Qxo QtU QcG QaF QaO QgT.

Local Opaque source_work.
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Import Qcw QtW Qb9 Qe4 QawZ QbiG QbeM QaYJ.
Local Definition sourceBase:N:=2701131776.
Import Qbn2 QbJp QbTM QbEW QcIk.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached list_tail s (function_body guestFn_bal_encode_account) en ->
returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows /\
quick_members (function_body guestFn_bal_encode_account) en.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
QbcW.spec_ok list_tail s (strlit "bal_encode_account") QcIk.account_spec.
Lemma count_ok (s:state 64 F):keys_at_accounts s ->QbcW.specs_ok list_tail s count_table.
Proof. intros A;refine(QbcW.specs_cons _ _ _ _ _ (Accounts s A) _).
exact(QbcW.lift_specs _ _ _ (QaYJ.count_table_ok F)).
Qed.
Lemma tail_short_work (s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\table_count s tab(layout_capacity 24)) ->
work_at s list_tail few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le);rewrite account_rows_checked in Le.
destruct(values_exist F s [strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar [|i [|cap [|sr [|? ?]]]]];try discriminate L.
refine(QbTM.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap (count_ok s Cap) (reached_root _ _) M En _);intros w (Wm & Wg);destruct Slot as(_ & Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite <-Wg,Name in G;injection G as <-.
unfold word_at;rewrite <-Wm;unfold gas_cell in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
builder_ready X en hp acc rows R out Q ->with_catalog X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
gas_cell en bs 8=Word(table_address r8) ->gas_cell en bs 24=Word(table_address r24) ->
instance_ready en hp r8 ->instance_ready en hp r24 ->table_bytes r8=20 ->table_bytes r24=52 ->
(forall b n,instance_segments r8 b n ->X b n /\Y b n) ->(forall b n,instance_segments r24 b n ->X b n /\Y b n) ->
gas_cell en (table_address r8) 24=Word c8 ->w2n c8<=scan_limit ->gas_cell en (table_address r24) 24=Word c24 ->w2n c24<=scan_limit ->
work_at en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaC5.access_list_shape in *;unfold QaC5.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply work_cast.
apply dec_work;intros sr E1.
pose proof(QaC5.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(table_address r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaC5.one_shape _ _ _ E1)))as At1.
apply dec_work;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaC5.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(gas_cell en(table_address r24)24)=ValWord c24);refine(load_cell _ (strlit "sr") 24 _ _ _ E2);unfold has_word;looks;reflexivity. }
subst cp;apply dec_work;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(cataloging_frame X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:has_word s3(strlit "sr")(table_address r24))by(unfold s3,has_word;looks;reflexivity).
assert(P3:has_word s3(strlit "cap")c24)by(unfold s3,has_word;looks;reflexivity).
assert(I3:has_word s3(strlit "i")(n2w 0))by(unfold s3,has_word;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply seq_after_work;[exact(read_loop_work s3 c24 _ (proj1 Cat3) I3 P3 L3 L24)|intros s4 Lp1].
pose proof(catalog_read_loop X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(run_keeps_key _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaC5.second_part in *;apply dec_work;intros ar E5.
pose proof(QaC5.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:gas_cell s4 bs 8=gas_cell en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as (Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(table_address r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaC5.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:gas_cell s4(table_address r8)24=Word c8).
{ rewrite<-V8;assert(Seg:instance_segments r8(table_address r8)88)by(unfold instance_segments,array_segments,table_segment;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as (Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(cataloging_frame X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:has_word s5(strlit "ar")(table_address r8))by(unfold s5,has_word;looks;reflexivity).
assert(H5:gas_cell s5(table_address r8)24=Word c8)by exact Head.
clearbody s5;apply seq_after_work;[apply assign_work|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply seq_after_work;[apply assign_work|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(assign_none _ _ _ _ A6)as(c6 & E6 & ->);destruct(assign_none _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(load_cell _ (strlit "ar") 24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(cataloging_frame X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:has_word s7(strlit "ar")(table_address r8))by(unfold s7,has_word;looks;exact L5).
assert(P7:has_word s7(strlit "cap")c8)by(unfold s7,has_word;looks;reflexivity).
assert(I7:has_word s7(strlit "i")(n2w 0))by(unfold s7,has_word;looks;reflexivity).
clearbody s7;apply seq_after_work;[exact(touched_loop_work s7 c8 _ (proj1 Cat7) I7 P7 L7 L8)|intros s8 Lp2].
pose proof(catalog_touched_loop X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite tail_same;exact(tail_short_work s8 (Keys s8 Cat8)(proj1 Cat8)(cataloged_count X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End QcIl.

Module Qc5E.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QZd Qcs QfG Qa0 QXn.
Import QY Qaj Qci QJJ Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpe QaeV.
Import QNY QOe.
Import QN8 Qafu Qo2 QN7.
Import alignment.
Import Qar Qb0 Qog QXS QAy QQP Qh4 QiX Qd1 Qef QaX QAA QfX Qh7.

Import Qfu Qo2 QKd.
Import Qqs QyP Qpe Qtj Qdw Qba QVC Qafd Qadc Qbw.
Import Qe4 Qg5 Qei QcO Qj1 QkP Qi8 QcE Qe7.
Import QwD QcS QaD Qad7 Qaf Qbz QG.
Import Qf1 QhF Qt2 QRc QaeI.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbG QqN QN4 QCn Qcf.
Import QQB QmO Qb9 QmB QNY QaeW QN7 QOe QQF.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN4 QqN.

Import Qei.
Import QaeX.
Import Qko Qg2 QdS QaN QlK Qog.



Import QZJ.

Import QaF QaO QqM Qj2 Qgy QdG Qm4 Qft QfZ QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgZ Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCe QFy Qa1 QgB Q0J QadS Qsk QiU QUv Qaat.
Import QUF Qh9 Qju QTt Qae9 QtQ Qf4 QlC QeN Qab5 QR1 Qrc.
Import QT3 QBq QTL QhM QVe QCz QUY QW8 QW9 QYI.
Import QD7 QTM QjW QRB QRt Q38 QkE Qjj Qadm Qab4 QXR.
Import QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU.
Import QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H.
Import QahU QahX QKh QGo QpA QkD QJo QIQ QJv.
Import Qp5 QJB Qtm QFe Qfq Qeb QHr QJk QJG Qn0 QJy QKc.
Import QaH QJ6 QgW Qaw Qa2 QHu QKE QJP QuZ Qabt.
Import QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX.
Import Q47 Q0x QrC QMG QGj QRA QUN.
Import QM1 Qvj Qahh Qey Qjq Qain QahE Q8b QBD QEX.
Import Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI.
Import QKT QM0 QNe QM5 Qlw Qwo QNV Qbi Q1B QagZ.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgd QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qkg Qgh QiK QjN Qkh.
Import Qki QjS QcQ QkR Qll Qrb Qbx QjB Qqh Qod.
Import QiS.
Import Q1S QHK.

Import Ql2.

Import QYJ Qajs QakE QCZ.
Import QvD.

Import Base.
Import Qi4 Qhz Qor QDe QHv QLI QLW QIU QcL Qeu QalC QaY.
Import Qcp QJb QLf QKJ QMk QNJ QaiV QI0 QHe Qkc Qgt.
Import QeT QdK Qay Q9J Qan QbX QAh QGf QaZ Qbm.
Import QalF QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qama Qab Qqa QQD Qd4 Qtk QbH Qbo ProtectedGlobal.
Import Qd0 Q4W Qao Qcv Q9p.
Import QaaV QTN Q3n Q82 Qmx Qaja Q0X Qaka Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSw QSF Qbh QuB Qem QaL QaS.
Import QwJ QbL QeC Qjg QlF.
Import QlH Q6O Qh2 QdK Qid.

Import QaeJ Qej.
Import list.

Import QadH.

Import Qbc Qay QJ Qcgj Qcgk Qbxn QbTL QbN8 QuS QbEW QfX.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayr QiB QtW QfF Qcw QG Qeu Qar Qtc Qdf QaDg QaBI QaDh Qse QhU QQ QeT Qd4.

Import Qavm.
Import Q9x QawY Qapz Qawv.
Import QaSn.
Import Qdv QaB QsQ QsB QjS QcQ.
Import Qh2 Q6O.
Import QayX QaTn.
Import QaOA.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZ1 QlH Qrf QvD Qwh Qpe Qfu QyP.
Import Qht QN8 QNY QN7 QOe Ql2 QHK Qam.

Import QaYE QaXh QaZ2 Qa3D Qfx QkK QcR Qat QaM.

Import Qa47 Qa48 Qac QkD QhI QaRv Qe4 Qb9 Qef QkT Qae Qad.


Import Qa6q QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbh.

Local Ltac member:=apply seek_in;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import QcH1 QbN9 QcH2 QbOa QbA7.
 
Definition quick_mark (p:prog 64):=match p with DecCall x _ f _ (Seq (If _ (panLang.Return (panLang.Const _)) _) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition quick_allow (f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit ["htab_keys";"sorted_keys32"]) || (keys_allow f && negb(bool_decide(f=strlit "htab_has"))))%bool.
Lemma quick_closed:List.forallb (excluded_entry quick_mark quick_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition quick_entry {F}(s:state 64 F):Prop:=forall v t k,evaluate(function_body guestFn_htab_has,s)=(Some(panSem.Return v),t) ->
source_work statement_steps (function_body guestFn_htab_has) s=Some k ->k<=key_member_cost.
Lemma quick_at_entry {F}(s0 s:state 64 F) hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->truncate_row s0 hp r ->table_bytes r=32 ->
Qar.table_address r=tab ->has_word s (strlit "t") tab ->quick_entry s.
Proof.
intros M0 M Mem Row B <- L v t k E W.
pose proof(row_quick s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M (conj Mem (fun x=>eq_refl)))as(nodes & root & live & tag & S0 & S40 & S56 & Tree).
destruct(key_member_quote root)as(p & Price & Lp);refine(N.le_trans _ _ _ _ Lp).
exact(valid_membership_work s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity) Price E W).
Qed.
Lemma quick_call {F}(s:state 64 F) hp r tab key ls b rt:mapped s ->truncate_row s hp r ->table_bytes r=32 ->
Qar.table_address r=tab ->lookup_code(code s)(strlit "htab_has")[ValWord tab;key]=Some(b,(ls,rt)) ->
forall u,reached b (set_locals ls(dec_clock s)) (function_body guestFn_htab_has) u ->quick_entry u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP guest_table(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_has,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(reach_first _ _ _ _ Path)as[(_ & <-)|(q & y & C & Tail)].
- refine(quick_at_entry s e hp r tab M Me eq_refl Row B Et _);unfold has_word,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in (function_body guestFn_htab_has) in change (function_body guestFn_htab_has) with k in C.
inversion C;subst.
+ lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _ |- _=>
pose proof(excluded_reach _ _ quick_closed _ (set_locals ls0 (dec_clock e)) _ _ (proj1 Me) (excluded_body _ _ quick_closed _ _ _ _ _ _ (proj1 Me) En ltac:(vm_compute;reflexivity)) Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+ match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach quick_mark quick_allow quick_closed a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1 (mapped_preserved _ _ _ _ B Me))end) ltac:(vm_compute;reflexivity) Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End Qc5E.

Module QdJY.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QZd Qcs QfG Qa0 QXn.
Import QY Qaj Qci QJJ Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpe QaeV.
Import QNY QOe.
Import QN8 Qafu Qo2 QN7.
Import alignment.
Import Qar Qb0 Qog QXS QAy QQP Qh4 QiX Qd1 Qef QaX QAA QfX Qh7.

Import Qfu Qo2 QKd.
Import Qqs QyP Qpe Qtj Qdw Qba QVC Qafd Qadc Qbw.
Import Qe4 Qg5 Qei QcO Qj1 QkP Qi8 QcE Qe7.
Import QwD QcS QaD Qad7 Qaf Qbz QG.
Import Qf1 QhF Qt2 QRc QaeI.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbG QqN QN4 QCn Qcf.
Import QQB QmO Qb9 QmB QNY QaeW QN7 QOe QQF.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN4 QqN.

Import Qei.
Import QaeX.
Import Qko Qg2 QdS QaN QlK Qog.



Import QZJ.

Import QaF QaO QqM Qj2 Qgy QdG Qm4 Qft QfZ QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgZ Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCe QFy Qa1 QgB Q0J QadS Qsk QiU QUv Qaat.
Import QUF Qh9 Qju QTt Qae9 QtQ Qf4 QlC QeN Qab5 QR1 Qrc.
Import QT3 QBq QTL QhM QVe QCz QUY QW8 QW9 QYI.
Import QD7 QTM QjW QRB QRt Q38 QkE Qjj Qadm Qab4 QXR.
Import QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU.
Import QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H.
Import QahU QahX QKh QGo QpA QkD QJo QIQ QJv.
Import Qp5 QJB Qtm QFe Qfq Qeb QHr QJk QJG Qn0 QJy QKc.
Import QaH QJ6 QgW Qaw Qa2 QHu QKE QJP QuZ Qabt.
Import QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX.
Import Q47 Q0x QrC QMG QGj QRA QUN.
Import QM1 Qvj Qahh Qey Qjq Qain QahE Q8b QBD QEX.
Import Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI.
Import QKT QM0 QNe QM5 Qlw Qwo QNV Qbi Q1B QagZ.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgd QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qkg Qgh QiK QjN Qkh.
Import Qki QjS QcQ QkR Qll Qrb Qbx QjB Qqh Qod.
Import QiS.
Import Q1S QHK.

Import Ql2.

Import QYJ Qajs QakE QCZ.
Import QvD.

Import Base.
Import Qi4 Qhz Qor QDe QHv QLI QLW QIU QcL Qeu QalC QaY.
Import Qcp QJb QLf QKJ QMk QNJ QaiV QI0 QHe Qkc Qgt.
Import QeT QdK Qay Q9J Qan QbX QAh QGf QaZ Qbm.
Import QalF QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qama Qab Qqa QQD Qd4 Qtk QbH Qbo ProtectedGlobal.
Import Qd0 Q4W Qao Qcv Q9p.
Import QaaV QTN Q3n Q82 Qmx Qaja Q0X Qaka Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSw QSF Qbh QuB Qem QaL QaS.
Import QwJ QbL QeC Qjg QlF.
Import QlH Q6O Qh2 QdK Qid.

Import QaeJ Qej.
Import list.

Import QadH.

Import Qc5E.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayr QiB QtW QfF Qcw QG Qeu Qar Qtc Qdf QaDg QaBI QaDh Qse QhU QQ QeT Qd4.

Import Qavm.
Import Q9x QawY Qapz Qawv.
Import QaSn.
Import Qdv QaB QsQ QsB QjS QcQ.
Import Qh2 Q6O.
Import QayX QaTn.
Import QaOA.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZ1 QlH Qrf QvD Qwh Qpe Qfu QyP.
Import Qht QN8 QNY QN7 QOe Ql2 QHK Qam.

Import QaYE QaXh QaZ2 Qa3D Qfx QkK QcR Qat QaM.

Import Qa47 Qa48 Qac QkD QhI QaRv Qe4 Qb9 Qef QkT Qae Qad.


Import Qa6q QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbh.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qay Qbc QbA7.
Import QbN9 QbOa QawZ QbEP QbEQ.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry).

Local Abbreviation keys:=(function_body guestFn_htab_has).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys quick_entry).
Lemma follow_seq a b (s t:state 64 F):
mapped s ->excludes_site quick_mark quick_allow a=true -> reached(Seq a b)s keys t ->
exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(reach_first _ _ _ _ Rch)as[(Bad & _)|(q & u & C & Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(excluded_reach _ _ quick_closed _ _ _ _ (proj1 M) A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma see_quick_close E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->
Visit((q,Hi 31)::drop q(drop hl E))rest ->
Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(reach_first _ _ _ _ Rch)as[(Bad & _)|(pp & ss & C & Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>
pose proof(excluded_body _ _ quick_closed _ _ _ _ _ _ (proj1 M) A eq_refl)as Off;
pose proof(excluded_reach _ _ quick_closed b (set_locals ls(dec_clock s)) _ _ (proj1 M) Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);rename B into Body end.
pose proof(mapped_preserved _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1 & Run1 & Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(mapped_preserved _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2 & Run2 & Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ (mapped_preserved _ _ _ _ Run2 Mx) eq_refl Rem2)as(u3 & Run3 & Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N (Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by
(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(length_quiet s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez & h & H & Ho & _);
pose proof(called_set s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as <-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(length_arg s x b ls _ M Look)as(n & ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](function_body guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(header_length u0 z n v M eq_refl Body)as(w & -> & W9)end.
refine(proj1(moved_run s1 hp rows R out Q records zones d0 E hl q c k N (Seq(write_end q hl N)panLang.Skip) _ (fun _=>True) _ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _ (or_introl eq_refl) Sub)eq_refl).
+ apply t_closed_assign;apply t_skip.
+ unfold has_word;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+ rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+ intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End QdJY.

Module QdJZ.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QZd Qcs QfG Qa0 QXn.
Import QY Qaj Qci QJJ Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpe QaeV.
Import QNY QOe.
Import QN8 Qafu Qo2 QN7.
Import alignment.
Import Qar Qb0 Qog QXS QAy QQP Qh4 QiX Qd1 Qef QaX QAA QfX Qh7.

Import Qfu Qo2 QKd.
Import Qqs QyP Qpe Qtj Qdw Qba QVC Qafd Qadc Qbw.
Import Qe4 Qg5 Qei QcO Qj1 QkP Qi8 QcE Qe7.
Import QwD QcS QaD Qad7 Qaf Qbz QG.
Import Qf1 QhF Qt2 QRc QaeI.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbG QqN QN4 QCn Qcf.
Import QQB QmO Qb9 QmB QNY QaeW QN7 QOe QQF.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN4 QqN.

Import Qei.
Import QaeX.
Import Qko Qg2 QdS QaN QlK Qog.



Import QZJ.

Import QaF QaO QqM Qj2 Qgy QdG Qm4 Qft QfZ QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgZ Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCe QFy Qa1 QgB Q0J QadS Qsk QiU QUv Qaat.
Import QUF Qh9 Qju QTt Qae9 QtQ Qf4 QlC QeN Qab5 QR1 Qrc.
Import QT3 QBq QTL QhM QVe QCz QUY QW8 QW9 QYI.
Import QD7 QTM QjW QRB QRt Q38 QkE Qjj Qadm Qab4 QXR.
Import QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU.
Import QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H.
Import QahU QahX QKh QGo QpA QkD QJo QIQ QJv.
Import Qp5 QJB Qtm QFe Qfq Qeb QHr QJk QJG Qn0 QJy QKc.
Import QaH QJ6 QgW Qaw Qa2 QHu QKE QJP QuZ Qabt.
Import QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX.
Import Q47 Q0x QrC QMG QGj QRA QUN.
Import QM1 Qvj Qahh Qey Qjq Qain QahE Q8b QBD QEX.
Import Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI.
Import QKT QM0 QNe QM5 Qlw Qwo QNV Qbi Q1B QagZ.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgd QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qkg Qgh QiK QjN Qkh.
Import Qki QjS QcQ QkR Qll Qrb Qbx QjB Qqh Qod.
Import QiS.
Import Q1S QHK.

Import Ql2.

Import QYJ Qajs QakE QCZ.
Import QvD.

Import Base.
Import Qi4 Qhz Qor QDe QHv QLI QLW QIU QcL Qeu QalC QaY.
Import Qcp QJb QLf QKJ QMk QNJ QaiV QI0 QHe Qkc Qgt.
Import QeT QdK Qay Q9J Qan QbX QAh QGf QaZ Qbm.
Import QalF QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qama Qab Qqa QQD Qd4 Qtk QbH Qbo ProtectedGlobal.
Import Qd0 Q4W Qao Qcv Q9p.
Import QaaV QTN Q3n Q82 Qmx Qaja Q0X Qaka Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSw QSF Qbh QuB Qem QaL QaS.
Import QwJ QbL QeC Qjg QlF.
Import QlH Q6O Qh2 QdK Qid.

Import QaeJ Qej.
Import list.

Import QadH.

Import Qbc Qay QJ Qcgj Qcgk Qbxn QbTL QbN8 QuS QbEW QfX.
Import Qc5E QdJY.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayr QiB QtW QfF Qcw QG Qeu Qar Qtc Qdf QaDg QaBI QaDh Qse QhU QQ QeT Qd4.

Import Qavm.
Import Q9x QawY Qapz Qawv.
Import QaSn.
Import Qdv QaB QsQ QsB QjS QcQ.
Import Qh2 Q6O.
Import QayX QaTn.
Import QaOA.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZ1 QlH Qrf QvD Qwh Qpe Qfu QyP.
Import Qht QN8 QNY QN7 QOe Ql2 QHK Qam.

Import QaYE QaXh QaZ2 Qa3D Qfx QkK QcR Qat QaM.

Import Qa47 Qa48 Qac QkD QhI QaRv Qe4 Qb9 Qef QkT Qae Qad.


Import Qa6q QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbh.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import QcH1 QbN9 QcH2 QbOa QbA7.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(t_calls s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(calls_word s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_load].
Local Ltac u256_at:=eapply(calls_u256 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(t_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|eapply(t_closed_assign s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply calls_sort_list;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);inside.
Lemma has_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry E(strlit "htab_has")[Var Local x;a].
Proof.
intros In s b ls rt S (vs & Args & Look & _) u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as <-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine(quick_call s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(truncate_row_segments s1 s hp r Row(encoding_domain s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(row_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(row_segments_below s1 hp r c k Row Seg)C).
Qed.
Lemma kept_body_visited I:List.In(strlit "sc",Stor)I ->visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry I kept_body.
Proof.
intro In;unfold kept_body.
eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|apply has_on;exact In|apply calls_has|reflexivity|].
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);inside.
Qed.
Lemma kept_last E I rest:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->List.In(strlit "sc",Stor)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->
excludes_site quick_mark quick_allow rest=true ->
visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While kept_guard kept_body)rest))).
Proof.
intros Wi Ik Is Dk Di Dh Off s S0 t Path;pose proof(sem_within s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Hit:quick_mark(function_body guestFn_htab_has)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & T1)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path;match goal with Ev:eval s _=Some _ |- _=>cbn[eval]in Ev;injection Ev as <- end.
pose proof(sem_forget s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(sem_forget s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(sem_value s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv & h & Lr & _ & (o & n & -> & _)).
assert(C0:counting s1 hp rows R out Q records zones d0 I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold has_word;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(reach_first _ _ _ _ T1)as[(Eq & _)|(q1 & u1 & C1 & T2)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C1;subst;clear C1 T1.
{ pose proof(excluded_reach _ _ quick_closed (Assign Local(strlit "i")(panLang.Const(n2w 0))) _ _ _ (proj1(proj1(proj1 S1))) eq_refl T2)as Bad;congruence. }
match goal with A:evaluate(Assign _ _ _,_)=(None,_)|-_=>destruct(assign_none _ _ _ _ A)as(v & Ev & ->);cbn[eval]in Ev;injection Ev as <-;clear A end.
set(e:=set_var(strlit "i")_ _)in *;clearbody e.
destruct(reach_first _ _ _ _ T2)as[(Eq & _)|(q2 & u2 & C2 & T3)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C2;subst;clear C2 T2.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(mapped_preserved _ _ _ _ Run(proj1(proj1(proj1 C0))))as M end.
pose proof(excluded_reach _ _ quick_closed _ _ _ _ (proj1 M) Off T3)as Bad;congruence. }
rename u2 into e;clear S S0 S1 S2 Lr s.
remember(clock e)as fuel eqn:Hf;revert e Hf C0 T3.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
assert(Sd:counting s1 hp rows R out Q records zones d0 I(dec_clock s))by(destruct S as(Sx & Rx);split;[exact(sem_same s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl Sx)|exact Rx]).
destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(kept_body_visited I Is _ (proj1 Sd) _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(byte_flow_sound kept_body eq_refl _ _ _ Run)as Fl;
destruct Alt as[->| ->];[|contradiction Fl];
refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);
match goal with G:eval s kept_guard=Some _,Nz:_<>n2w 0|-_=>exact(counting_step s1 hp rows R out Q records zones d0 I (dec_clock s) z _ Ik Dk Di Dh Sd G Nz Run) end end.
Qed.
Theorem quick_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry [(strlit "dst",Dst);(strlit "ad",Acct)](function_body guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore) ltac:(eapply(calls_bytes s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_const]).
eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore) ltac:(apply(calls_mark s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore) ltac:(eapply calls_sorted_keys;known).
vd plus_nine.
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|vt].
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed _ ((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply calls_get_storage;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply calls_be).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(see_quick_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|vt].
vd ltac:(eapply d_reads;known).
vb ltac:(vignore) ltac:(eapply calls_read_keys;known).
eapply(kept_last _((strlit "rk",Keys 32)::(strlit "sc",Stor)::base));[inside|member|member|inside|inside|inside|inside].
Qed.
End Encoding.
End QdJZ.

Module QdJ0.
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
Import QN QT QU Qcy Qfj QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QZd Qcs QfG Qa0 QXn.
Import QY Qaj Qci QJJ Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpe QaeV.
Import QNY QOe.
Import QN8 Qafu Qo2 QN7.
Import alignment.
Import Qar Qb0 Qog QXS QAy QQP Qh4 QiX Qd1 Qef QaX QAA QfX Qh7.

Import Qfu Qo2 QKd.
Import Qqs QyP Qpe Qtj Qdw Qba QVC Qafd Qadc Qbw.
Import Qe4 Qg5 Qei QcO Qj1 QkP Qi8 QcE Qe7.
Import QwD QcS QaD Qad7 Qaf Qbz QG.
Import Qf1 QhF Qt2 QRc QaeI.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbG QqN QN4 QCn Qcf.
Import QQB QmO Qb9 QmB QNY QaeW QN7 QOe QQF.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN4 QqN.

Import Qei.
Import QaeX.
Import Qko Qg2 QdS QaN QlK Qog.



Import QZJ.

Import QaF QaO QqM Qj2 Qgy QdG Qm4 Qft QfZ QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgZ Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCe QFy Qa1 QgB Q0J QadS Qsk QiU QUv Qaat.
Import QUF Qh9 Qju QTt Qae9 QtQ Qf4 QlC QeN Qab5 QR1 Qrc.
Import QT3 QBq QTL QhM QVe QCz QUY QW8 QW9 QYI.
Import QD7 QTM QjW QRB QRt Q38 QkE Qjj Qadm Qab4 QXR.
Import QB4 Q1P QWy Qafn Qagf Qahb QsL QZl QagC Qahc QagU.
Import QahT Qage Qahg QJ7 QahV Qacl QahW QZS QoY Q2H.
Import QahU QahX QKh QGo QpA QkD QJo QIQ QJv.
Import Qp5 QJB Qtm QFe Qfq Qeb QHr QJk QJG Qn0 QJy QKc.
Import QaH QJ6 QgW Qaw Qa2 QHu QKE QJP QuZ Qabt.
Import QOD Q5L QafW QagE QagF QabR Qacm Qahz QOr QahA QafX.
Import Q47 Q0x QrC QMG QGj QRA QUN.
Import QM1 Qvj Qahh Qey Qjq Qain QahE Q8b QBD QEX.
Import Q7S Q52 QIk QNO Qah8 Qagg QahD QMH QMI.
Import QKT QM0 QNe QM5 Qlw Qwo QNV Qbi Q1B QagZ.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgd QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qkg Qgh QiK QjN Qkh.
Import Qki QjS QcQ QkR Qll Qrb Qbx QjB Qqh Qod.
Import QiS.
Import Q1S QHK.

Import Ql2.

Import QYJ Qajs QakE QCZ.
Import QvD.

Import Base.
Import Qi4 Qhz Qor QDe QHv QLI QLW QIU QcL Qeu QalC QaY.
Import Qcp QJb QLf QKJ QMk QNJ QaiV QI0 QHe Qkc Qgt.
Import QeT QdK Qay Q9J Qan QbX QAh QGf QaZ Qbm.
Import QalF QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qama Qab Qqa QQD Qd4 Qtk QbH Qbo ProtectedGlobal.
Import Qd0 Q4W Qao Qcv Q9p.
Import QaaV QTN Q3n Q82 Qmx Qaja Q0X Qaka Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSw QSF Qbh QuB Qem QaL QaS.
Import QwJ QbL QeC Qjg QlF.
Import QlH Q6O Qh2 QdK Qid.

Import QaeJ Qej.
Import list.

Import QadH.

Import QbEx Qc5f QbEW QcIl QdJZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayr QiB QtW QfF Qcw QG Qeu Qar Qtc Qdf QaDg QaBI QaDh Qse QhU QQ QeT Qd4.

Import Qavm.
Import Q9x QawY Qapz Qawv.
Import QaSn.
Import Qdv QaB QsQ QsB QjS QcQ.
Import Qh2 Q6O.
Import QayX QaTn.
Import QaOA.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZ1 QlH Qrf QvD Qwh Qpe Qfu QyP.
Import Qht QN8 QNY QN7 QOe Ql2 QHK Qam.

Import QaYE QaXh QaZ2 Qa3D Qfx QkK QcR Qat QaM.

Import Qa47 Qa48 Qac QkD QhI QaRv Qe4 Qb9 Qef QkT Qae Qad.


Import Qa6q QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbh.

Import Qbxa Qcg QbR Qcx Qay Qgg QgU QT.


Import Qbc QbAF Qcgj Qcgk QbOa QbA7 QbER QbJp QbN9.
Definition sound_account {F}(en:state 64 F):=(returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows /\ quick_members (function_body guestFn_bal_encode_account) en).
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S (vs & Args & Look & _) u Reach;pose proof S as(En & h & H & Ho).
destruct(Ho p _ Ip)as(pv & Lp & (d & -> & Bd));destruct(Ho m _ Im)as(mv & Lm & (f & l & -> & Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as <-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> & Ld & La).
pose proof(enc_heap s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(encoding_frame s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as <- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(reach_first _ _ _ _ Reach)as[(_ & Eq)|(q & y & C & Tail)].
- subst u;split;[intros x z v At Run;exact(account_visited X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run)|intros x z v kq At Run Wq;exact(quick_visited X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)].
- let k:=eval hnf in(function_body guestFn_bal_encode_account)in change(function_body guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach account_mark child_allow child_closed a st _ _ ltac:(exact(proj1(proj1 En))) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(t_calls s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac word_at:=eapply(calls_word s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_load].
Local Ltac u256_at:=eapply(calls_u256 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(t_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|eapply(t_closed_assign s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply calls_sort_list;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);inside.
Local Ltac vsq T:=eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account [] access_tail.
Proof.
unfold access_tail.
vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_const|known]).
vb ltac:(vi) ltac:(eapply calls_account_keys;known).
vsq ltac:(eapply t_call;eapply calls_sort_keys;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed _ [(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply calls_item).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(t_within s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True) _ _ _);[inside|eapply t_set0|inside]
|refine(t_within s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv (fun _=>True) _ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_op|known]).
eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(last_loop s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed _ [(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
bind_with ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi) ltac:(eapply calls_get_account;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]) ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y (u:state 64 F) hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M & _ & (hp & rows & Q & parts & records & zones & _ & Rd & Wc) & _).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M (n2w 0) s _).
split;[exact(encoding_start X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_ & _ & _ & _ & _ & H & _ & _);exact H|intros x c []]].
Qed.
End QdJ0.

Module QcrP.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp QbEW.
Import QbZN.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition items_env (j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a (kx:N ->Prop) kb kn kr h:w2n r<=domain_top+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(domain_top+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=domain_top+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn (items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (inner 0 (account_loop 0)) (items_env (n2w 0) cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=domain_top+100 /\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold domain_top in *;lia|split;[change (w2n (n2w 0:word 64)) with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0 (j & cs & w1 & -> & Fc & Jc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold item_rate,domain_top in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite (add_one j) by (unfold wrap,domain_top in *;lia);lia|numerals;lia]]].
+ apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,domain_top in *;lia).
destruct(Qawz.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End QcrP.

Module QcIm.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp QbEW QcrP.
Import QbZN.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition slots_env (i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Lemma sorted_items k p n kd tm:k<=sort_by[p;ValWord n;ValWord(n2w 40);kd;tm] ->k<=60000+300000*w2n n /\(half<=w2n n ->k<=700000000000).
Proof.
intro S;destruct(sort_by_forty p n kd tm)as(A & B);split;[lia|intro Big;pose proof(B Big)as C].
assert(D:copy_steps domain_size+1000<=700000000000)by(vm_compute;discriminate);lia.
Qed.
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200)+10000000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 80 n) (account_loop 0) (slots_env (n2w 0) q0 w0 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+10000000000000000 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(sorted_items _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(0?=40)=Lt) end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _ /\_ |- _=>destruct S as(Sa & Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a0+2100000000000+k9) _ _ _ _ _) end.
* sums;unfold domain_top in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=domain_top+41) by (sums;unfold domain_top in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2 (try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcIm.

Module Qc5F.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp QbEW QcrP QcIm.
Import QbZN Qbxn.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition tail_env (kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=20000.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a (kx:N ->Prop) kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 1) (tail_env (n2w 0) (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q slots (ValWord sc) mark w1 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp /\w2n kept<=w2n i<=read_limit /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold read_limit;split;lia].
- intros l0 w2 a0 (i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word ks);panSem.Val (Word cnt)]) with (panSem.Val (Word cnt)) in G;cbv beta iota in G.
apply signed_true in G;[destruct G as [G1 G2]|unfold read_limit,half in *;lia].
assert(Ci:w2n i+1<=read_limit) by (lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,key_member_cost,get_price,read_limit in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,key_member_cost,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,read_limit in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 2) (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold domain_top in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qc5F.

Module QdJ1.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp QbEW QcrP QcIm Qc5F.
Import QbZN Qbxn.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)] end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header (d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<domain_top ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=domain_top+9 ->
inside (d+h)%w (w2n (np-(d+n2w 9))%w) ->
w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n (h+(np-(d+n2w 9)))%w<=domain_top+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
destruct(close_list d np h D (conj H1 H9) ltac:(lia) ltac:(unfold domain_top in *;lia) In) as (El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n (d+n2w 9)%w)) by (rewrite (cursor_add h (np-(d+n2w 9))%w) by (unfold domain_top in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia) ltac:(lia) In) as (E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<domain_top,Ep:w2n (?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied [panSem.Val (Word (?d+?h)%w);_;_] _,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:is_loop p=false ->goes T (Datatypes.S n) p e0 w a kx kb kn kr ->QuS.vc T (goes T n) p e0 w a kx kb kn kr.
Proof. destruct p;cbn [is_loop];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=domain_top+9) by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9)) by (numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with (h:=a0) end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops (n:nat) (p:prog 64):prog 64:=match p with
| Seq (While _ _) q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 5 (function_body guestFn_bal_encode_account)) in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 2 (function_body guestFn_bal_encode_account)) in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 1 (function_body guestFn_bal_encode_account)) in exact p).
Ltac joins_with G:=cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=25000000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 60 n) codes_rest ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n (np-(d+n2w 9))%w=w2n np-w2n st9) by (apply sub_value;change (w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=10100000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 170 n) kept_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
stage 15000000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 20000000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 25000000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof (codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdJ1.

Module QdJ2.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp QbEW QcrP QcIm Qc5F.
Import QdJ1.
Import QbZN Qbxn.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->
a<=5200000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 180 n) reads_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof (kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w (kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200 (function_body guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w) in *.
match goal with P:string_put _ _ |- goes _ _ _ ((_,_)::(_,panSem.Val (Word (?p+_)%w))::(_,panSem.RStruct [panSem.Val (Word ?ks);panSem.Val (Word ?cnt)])::(_,panSem.Val (Word ?sc))::(_,panSem.Val (Word ?mark))::(_,panSem.Val (Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<domain_top /\w2n st9+1<=w2n p<=domain_top+31) by
(plain;split;[assumption|rewrite cursor_add by (unfold domain_top in *;lia);lia]);
assert(Ha:a<=5000000000000000+list_rate*(w2n p-w2n st9)) by (plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0 (Dt & Pt) Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 5100000000000000 pA aA PA HA1.
match goal with K:local_rows (panSem.RStruct [panSem.Val (Word ?x);panSem.Val (Word ?y)]) |- _=>assert(Few:w2n y<=read_limit) by exact K;clear K end.
eapply reads_goes with (h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=5200000000000000+list_rate*(w2n pA-w2n st9)) by (clear Few;unfold read_rate,read_limit in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof (reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr) as G;cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdJ2.

Module QdJ3.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QaKj QyE Qawz QaPw Q8a QaRk QaSp Qa1j Qa6x QbcR.
Import QaTq QbZi.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Import Qa6y QbEW QdJ2 QcIk QbJp QbTM QcIl QbeM.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QbcW.spec_ok list_tail s (strlit "bal_encode_account") account_spec.
Proof.
intros Cap;eapply(QbTM.body_ok list_tail s encode_table 200 _ _ _ (function_body guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u (proj1 (Cap u R)) (proj2 (Cap u R)))|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdJ3.

Module QcIn.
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
Import Qf4 QbB Qjt QU Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv Qak3 Qali QawZ QbiG.
Import QaF QaO QJ QgT QaJ QakD Qef Qjd Qa2 QaD Qar QaH QIr QaE Qg2 Qat QY.
Import Qapz Qavm Qaqr Qa6y QbeM.
Import QbZ Qawv QbiC QbW QRs Qad Qav Qa3.


Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qf4.work_at).
Import Qbn2.
 
Import QdJ0 QdJ3 QcIl.
Lemma nameless_few {F}(s:state 64 F) n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->work_at s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _ ((1+_)+0) _ (dec_work _ _ _ _ s 0 _ r t k E Nt W) _).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few (start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
prior_withdrawal_catalog caller bo arr pl rows n bs cell ->access_list_ready_band caller bs low arr ->
work_at (set_locals ls(dec_clock caller)) listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in *.
destruct(block_row_counts caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold heap_ptr_at in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[account_index_table]) ->exists r,represents_block_row caller bs row r /\instance_ready caller hq r /\forall b m,instance_segments r b m ->X b m /\Y b m).
{ intros row In;destruct(block_item caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(fresh_instance_is_reusable caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[account_index_table]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[account_index_table]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.table_address r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.table_address r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24 (catalog_keys X Y en hq acc R out) Ms Bs At _ _ Gb ltac:(lia) Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(builder_ready_frame X caller en hq acc grows R out Q eq_refl Rd).
- exact(with_catalog_frame X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=273688802917797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal /\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val & Dead).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts(covered_both _ _ covered_archives covered_histories)))).
intros input ctxt s0 k (D & (_ & Sites & _) & Arch & Meter & Runs & _) en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs & Gb)|No].
2:{ refine(nameless_few en _ (fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(list_caller start en(proj1 M)At)as(caller & args & ls & rt & Enter & En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QbI3.access_list_from_history input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+journal_bytes):word 64).
assert(Lw:w2n low=w2n lg+journal_bytes)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(declaration_base _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QcIn.

Module QbeR.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Definition tree_prereq f:=if bool_decide(f=strlit "ceil_log2") then Some(segment_price (function_body guestFn_ceil_log2) 64) else normal_lookup (add_with_ticks entry_prices (strlit "max")) f.
Definition tree_loops(g:exp 64)(b:prog 64):option N:=Some(34000000000000).


Definition tree_price:N:=82068190993137.
Lemma tree_checked:normal_quote_using tree_loops tree_prereq merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma tree_env {F}:@normal_env F tree_prereq.
Proof.
intros f args p sh n L;unfold tree_prereq;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros [= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP guest_table(strlit "ceil_log2"))=Some(function_body guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as <-.
refine(tick_callee_work _ _ _ _ _ L _ _).
+ vm_compute in L;injection L as <- _ <-;reflexivity.
+ intros vs body ls rt E;apply terminating_of_mapped;exact(lift_unconditional _ _ ceil_log_callee vs _ _ _ E).
- exact(add_with_ticks_sound _ _ entry_prices_sound _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations tree_loops F merkle.
Proof.
repeat split;intros extra [= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _ (tick_work merkle_loop rows_price ltac:(vm_compute;reflexivity) (terminating_of_mapped _ _ rows_capped) s r t k M E G W) _);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _ (tick_work extend_loop (window_budget 32*2) ltac:(vm_compute;reflexivity) (terminating_of_mapped _ _ extend_cost) s r t k M E G W) _);vm_compute;discriminate.
Qed.

Theorem tree_work {F}:@fine_budget F statement_steps merkle tree_price.
Proof. exact(normal_quote_using_sound tree_loops tree_prereq tree_env merkle tree_price priced_rows tree_checked). Qed.
End QbeR.

Module Qblx.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Definition chunk_env(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some QbeR.tree_price else None.
Lemma chunk_sound {F}:@normal_env F chunk_env.
Proof.
intros f ps p sh n D;unfold chunk_env;destruct(bool_decide _) eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros [= <-].
rewrite merkle_decl in D;injection D as <- <- <-;exact tree_work.
Qed.
Definition chunk_fee:=Eval vm_compute in match normal_quote chunk_env build_body with Some n=>n|None=>0 end.
Print chunk_fee.
Lemma chunk_bound {F}:@fine_budget F statement_steps build_body chunk_fee.
Proof. refine(normal_quote_sound _ chunk_sound _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w (s:state 64 F) j:=exists m,m+j=16 /\mapped s /\tree_state m s /\has_word s nkey w /\(m=16 ->w2n w<=offset 16).
Lemma build_fine {F} w (s:state 64 F):walk_inv w s 16 ->Qf4.work_at s build_loop (statement_steps build_loop+(statement_steps build_loop+chunk_fee)*16).
Proof.
intros Inv r t k E Good W;refine(ranked_fine_work statement_steps outer_guard build_body (walk_inv w) chunk_fee _ 16 s r t Inv E Good k W).
intros x j v o u (m & Sum & M & St & N & End) G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia) St N)in G.
destruct(N.ltb_spec (offset m)(w2n w))as[More|Done];[|injection G as <-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(chunk_bound (dec_clock x) _ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(byte_flow_sound build_body ltac:(vm_compute;reflexivity) _ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w (dec_clock x) u M L St N More Step)as(T & H & B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(mapped_preserved _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End Qblx.

Module QbqR.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Definition build_fee:=statement_steps build_loop+(statement_steps build_loop+chunk_fee)*16.
Definition fold_fee:=segment_base finish_tree+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work progressive_tail (1+(build_fee+fold_fee)).
Lemma tree_tail_work {F}:@fine_budget F statement_steps progressive_tail tail_fee.
Proof.
intros s r t k M E G W;refine(declaration_work_sound progressive_tail s (1+(build_fee+fold_fee)) _ r t k E G W).
rewrite(proj2 progressive_shape).
intros a [= <-] b [= <-] c [= <-].
set(u:=set_var szname (ValWord(n2w 1))(set_var off (ValWord(n2w 0))(set_var kname (ValWord(n2w 0))s))).
change(Qf4.work_at u (Seq build_loop finish_tree) (1+(build_fee+fold_fee))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,has_word,u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey) as[[[w]|?|? ?]|] eqn:N.
{ apply seq_work_after.
- apply(build_fine w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(tree_rounds w 16%nat 0 u eq_refl Mu St N ltac:(discriminate)) z Run)as(i & Le & Ki).
pose proof(mapped_preserved _ _ _ _ Run Mu)as Mz.
pose proof(finish_known z i Mz Ki Le)as Bound.
pose proof(source_segment_bound finish_tree z j ltac:(vm_compute;reflexivity) (proj1 Mz) Work)as Cost.
unfold fold_fee;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn [eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply seq_work_after;change build_loop with(While outer_guard build_body).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite source_work_unfold in Work;cbn [work_layer]in Work;unfold QbB.enters_loop in Work;rewrite Bad in Work;injection Work as <-;unfold build_fee;apply N.le_add_r.
Qed.
End QbqR.

Module Qbud.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Fixpoint prefix_fee (p:prog 64):N:=match p with
| DecCall _ _ f _ q=>statement_steps p+(match normal_lookup entry_prices f with Some n=>n|None=>0 end+prefix_fee q)
| _=>tail_fee end.
Lemma prefix_node {F} key sh f args q n:normal_lookup entry_prices f=Some n ->
@fine_budget F statement_steps q (prefix_fee q) ->
@fine_budget F statement_steps (DecCall key sh f args q) (prefix_fee (DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn [prefix_fee];rewrite P.
refine(entry_binding_work _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt (vs & A & L & Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [p sr]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros x y j;apply(entry_prices_sound _ _ _ _ _ D P);exact M.
Qed.
Definition progressive_fee:=Eval vm_compute in prefix_fee progressive.
Print progressive_fee.
Lemma progressive_fine {F}:@fine_budget F statement_steps progressive progressive_fee.
Proof.
assert(Q:prefix_fee progressive=progressive_fee)by(vm_compute;reflexivity);rewrite <- Q.
do 3 (eapply prefix_node;[vm_compute;reflexivity|]).
exact tree_tail_work.
Qed.
End Qbud.

Module QbqS.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Definition roots:=entry_prices |+ (strlit "merkleize",QbeR.tree_price) |+ (strlit "merkleize_progressive",progressive_fee).
Lemma roots_ok {F}:@normal_env F (normal_lookup roots).
Proof.
exact(put_body_bound _ _ _ _ _ _ (put_body_bound _ _ _ _ _ _ entry_prices_sound merkle_decl tree_work) progressive_decl progressive_fine).
Qed.
Definition before_lists:=map strlit ["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left add_with_ticks before_lists roots.
Definition leaf_sound {F}:@normal_env F (normal_lookup leaves):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) before_lists
(fun a b H _=>add_with_ticks_sound a b H) before_lists roots (fun b H=>H) roots_ok.
Eval vm_compute in List.map (normal_lookup leaves) before_lists.
End QbqS.

Module Qbxp.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Definition scan_address:=slot (Var Local roots_key) i_key 32.
Definition moving_fee g b n:=statement_steps (While g b)+(statement_steps (While g b)+n)*window_budget 32.
Lemma moving_work {F} g b n (K:state 64 F->Prop):
(forall s,K s->K(dec_clock s)) -> no_loop_control b=true ->
(forall s,mapped s->K s->Qf4.work_at s b n) ->moves scan_address 32 K b ->
forall s,mapped s->K s->Qf4.work_at s (While g b) (moving_fee g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold moving_fee;refine(N.le_trans _ _ _ (ranked_fine_work statement_steps g b (fun x j=>mapped x /\K x /\ j=1+rank_at scan_address 32 x) n _ _ s r t (conj M(conj Inv eq_refl)) E Good k W) _).
- intros x j w z y (Mx & J & ->) G V L Step NT;split.
+ intros i A;exact(Cost (dec_clock x) Mx (Tick _ J) z y i Step NT A).
+ destruct z as[z|].
* destruct z;try lia;exfalso;exact(no_continue b Plain _ _ Step).
* destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy & a & A & In & A').
change(address_word scan_address x=Some a)in A.
exists(1+rank_at scan_address 32 y);split.
-- unfold rank_at;rewrite A,A';apply N.add_lt_mono_l;apply far_rank_decreases;[lia|exact In].
-- exact(conj(mapped_preserved _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,rank_window;lia.
Qed.
End Qbxp.

Module QdJ4.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Definition rb:=dispatch request_args request_functions.
Definition rg:=loop_guard request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,has_word s kind_key w->List.forallb(differs w) request_functions=true.
Lemma skipped {F}(s:state 64 F) i:unlisted s ->has_word s i_key i ->
evaluate(rb,s)=(None,set_var i_key (ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue /\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)kind_key)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(dispatch_rest request_args w _ s H (U w H));unfold step_i;rewrite evaluate_eqn;cbn [evaluate_body];rewrite(increment_eval _ _ _ (n2w 1) I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn [request_functions dispatch];rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn [evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F) j:=mapped s /\unlisted s /\j<=dimword 64 /\
(forall i,has_word s i_key i ->dimword 64-signed_index i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qf4.work_at s request_loop (statement_steps request_loop+(statement_steps request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(ranked_fine_work statement_steps rg rb no_kind_inv 1000 _ (dimword 64) s r t _ E Good k W).
- intros a j v z y (Ma & A & Cap & Rank) G Nz Tick Step NT.
destruct(signed_guard_taken a i_key (Var Local (strlit "n")) v G Nz)as(i & I & Low).
change(signed_index i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x & u & No & NC & Same)].
+ rewrite Yes in Step;injection Step as <- <-;split.
* intros h P;pose proof(source_segment_bound rb (dec_clock a) h ltac:(vm_compute;reflexivity) (proj1 Ma) P)as B;rewrite Yes in B;cbn [snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
* exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold has_word in Hw;cbn [set_var set_locals locals] in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold has_word in Hw;cbn [set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as <-.
rewrite(signed_index_step i 1 (dimword 64-1) Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+ rewrite No in Step;injection Step as <- <-;split.
* intros h P;pose proof(source_segment_bound rb (dec_clock a) h ltac:(vm_compute;reflexivity) (proj1 Ma) P)as B;rewrite No in B;cbn [snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
* destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdJ4.

Module Qc5G.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Definition rb:=dispatch request_args request_functions.
Definition rg:=loop_guard request_loop.
Definition dispatch_fee:N:=Eval vm_compute in match normal_quote (normal_lookup leaves) rb with Some n=>n|None=>0 end.
Print dispatch_fee.
End Qc5G.

Module QdJ5.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Definition leaf_loop_fee (g:exp 64)(b:prog 64):option N:=option_map (moving_fee g b)(normal_quote (normal_lookup leaves) b).
Lemma root_loop {F} g f args j price:List.In (f,j) hash_touches ->List.nth_error args j=Some scan_address ->
leaf_loop_fee g (counted_call f args i_key)=Some price ->
@fine_budget F statement_steps (While g (counted_call f args i_key)) (statement_steps (While g (counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(normal_quote _ _)as[n|]eqn:Q;[|discriminate].
intros [= <-] s r t k M E G W;refine(N.le_trans _ _ _ (moving_work g (counted_call f args i_key) n (fun _:state 64 F=>True) (fun _ _=>Logic.I) eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(normal_quote_sound _ leaf_sound _ _ Q a x y i Ma).
- apply(counted_call_moves hash_touches f args i_key (Var Local roots_key) 32 j);[exact hash_touches_sound|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(local_base_kept _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee (normal_lookup leaves) payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdJ5.

Module QdJ6.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Import QdJ5.
Definition outer_prices r:=leaves |+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match normal_quote (normal_lookup (outer_prices r)) (function_body guestFn_htr_new_payload_request) with Some n=>n|None=>0 end.
Definition request_fee:=segment_price requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End QdJ6.

Module QdJ7.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Import QgT Qc5G.
Definition extra_tests(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma skip_test {F} args w c g fs (s:state 64 F) j :
has_word s kind_key w ->bool_decide(w=n2w c)=false ->
source_work statement_steps(dispatch args fs)s=Some j ->
exists k,source_work statement_steps(dispatch args ((c,g)::fs))s=Some k /\ k<=10+j.
Proof.
intros K D W;cbn [dispatch];rewrite source_work_unfold;cbn [work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn [ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite <-source_work_unfold,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma no_test {F} args w fs (s:state 64 F):
has_word s kind_key w -> List.forallb(differs w)fs=true ->
exists k,source_work statement_steps(dispatch args fs)s=Some k /\ k<=extra_tests fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite source_work_unfold;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(skip_test args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold extra_tests in *;cbn[List.length];lia].
Qed.

Lemma picked_test {F} args w f fs (s:state 64 F) j :
has_word s kind_key w -> pick w fs=Some f ->
source_work statement_steps(Call (Some(None,None)) f args)s=Some j ->
exists k,source_work statement_steps(dispatch args fs)s=Some k /\ k<=extra_tests fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(skip_test args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold extra_tests in *;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite source_work_unfold;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=extra_tests((c,f)::fs)+10+j);lia].
- assert(Kt:has_word t kind_key w)by(unfold has_word;rewrite(framed_sound kind_key (Call (Some(None,None)) f args) eq_refl _ _ _ E Logic.I);exact K).
destruct(no_test args w fs t Kt R)as(k&T&L);rewrite <-source_work_unfold,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=extra_tests((c,f)::fs)+10+j);unfold extra_tests in *;cbn[List.length];lia].
Qed.

Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call (Some(None,None)) f request_args.
Definition selected_price f:=normal_quote (normal_lookup leaves)(selected_call f).
Lemma picked_fine {F} w f (s:state 64 F) r t k:
pick w request_functions=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->has_word s kind_key w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work statement_steps rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(normal_quote _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(source_work_total statement_steps(selected_call f)s)as(j&J).
destruct(picked_test request_args w f request_functions s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(dispatch_picks request_args w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(normal_quote_sound _ leaf_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End QdJ7.

Module QdJ8.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Import QadD QaiS QaHJ QaM0 Qa1k Qa2z QaV9 QaSq Qa3K.
Import QatG QaVa Qa7S.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QbqO Qblw.

Import QbA8.

Import QbOb QbOc QbOd.
Import QbTN QbA9.


Import QbZJ QbTO QbZK QbZL Q8a.

Local Transparent guest_table guestAst.
Lemma pack_decl:decl_of (strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (function_body guestFn_pack_bytes) (Comb [One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition packed (vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=
last_word vs<=96 /\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct [ValWord p;ValWord c]) w k.
Definition pack_table:specs:=[(strlit "alloc",cost_only 100);(strlit "memcpy",bounded_move);(strlit "memzero",bounded_move)].
Lemma pack_good F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(alloc_spec F).
- exact(move_spec F _ 38 96 _ (N.le_refl _) (N.le_refl _) (memcpy_source F)).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply specs_nil.
Qed.
Lemma packed_count (n:word 64) (c:word 64): w2n n<=96 ->
wordLang.word_sh ast.Lsr (n+n2w 31)%w (w2n (n2w 5:word 64))=Some c ->
w2n c<=3 /\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr (n+n2w 31)%w 5)=Some c)in E;injection E as <-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma packed_ok F:@spec_ok F (strlit "pack_bytes") packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _ (pack_good F) pack_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,bounded_move;cbn [function_body body].
lwalk;try solve[apply X;unfold after in *;lia].
- change(w2n n<=4096);lia.
- exact(proj2(packed_count n w0 Few Sh)).
- apply R;[unfold after in *;lia|exact(proj1(packed_count n w0 Few Sh))].
Qed.
End QdJ8.

Module Qc5H.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Import QadD QaiS QaHJ QaM0 Qa1k Qa2z QaV9 QaSq Qa3K.
Import QatG QaVa Qa7S.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import Qblw QbA9.

Import QcrF Qcgm.
Import QM4 QbED Qa6w.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma log_fine F:row_fine F log_row.
Proof.
refine(row_from_spec F (strlit "ceil_log2") [(0,8)] 200 (0,3) _).
apply(body_ok F [] 12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside (0,8)(w2n n))in B;apply inside_flat in B;[|lia].
unfold guestFn_ceil_log2;cbn [function_body body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_state l (strlit "d") 3 30 180)) end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k (i & Le & -> & Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with |- match ?x with Some _=>_ |None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I] end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as [->|];[|lia].
apply word_test in G;cbn[word_cmp]in G;rewrite lower_iff in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as <-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
- lwalk;spend X;apply R;[unfold after in *;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End Qc5H.

Module QdJ9.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU.
Import QdG QgF Qa5m QM4 QaV5 Q5H Qb6v QbED.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work modexp_table normal_lookup length_state.

Import QbqS.
Import Qc5H.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left (take []) compact_tree (leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F [] (List.Forall_nil _)).
split;[apply leaf_sound|constructor;[apply log_fine|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F (strlit "merkleize") (row_spec small_args small_price (0,0)).
Proof.
apply spec_from_row.
pose proof(compact_good F)as [G T].
exact(known_ok F _ _ G T (strlit "merkleize") small_args (small_price,(0,0)) ltac:(vm_compute;reflexivity)).
Qed.
End QdJ9.

Module Qcgq.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Import QadD QaiS QaHJ QaM0 Qa1k Qa2z QaV9 QaSq Qa3K.
Import QatG QaVa Qa7S.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QbqO Qblw.

Import QbA8.

Import QbOb QbOc QbOd.
Import QbTN QbA9.


Import QbZJ QbTO QbZK QbZL Q8a.

Import QbED QM4 QdJ8 QdJ9.
Local Transparent guest_table guestAst.
Lemma vector_decl:decl_of (strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (function_body guestFn_htr_bytes_vector) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",cost_only 100);(strlit "heap_release",cost_only 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price (0,0));(strlit "memcpy",bounded_move);(strlit "memzero",bounded_move)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(mark_spec F).
- exact(release_spec F).
- exact(packed_ok F).
- exact(small_good F).
- exact(move_spec F _ 38 96 _ (N.le_refl _) (N.le_refl _) (memcpy_source F)).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(row_from_spec F (strlit "htr_bytes_vector") [top;(0,96);top] 2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _ (tiny_good F) vector_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside (0,96)(w2n n))in B;apply inside_flat in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,bounded_move;cbn [function_body body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in *;lia|apply R;[unfold small_price,after in *;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QdG QgF QbqS Q5H Qc5H.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst (List.fold_left (take []) cuts (leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@normal_env F (normal_lookup fast_leaves).
Proof.
unfold fast_leaves;refine (proj1(plan_good F [] (List.Forall_nil _) cuts (leaves,vector_row::snd tree_state) _)).
split;[apply leaf_sound|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map (normal_lookup fast_leaves) before_lists.
End Qcgq.

Module QbZO.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Import QdJ4 Qc5G QdJ6 QdJ7.
Import Qcgq.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call (Some(None,None)) f request_args.
Definition selected_price f:=normal_quote (normal_lookup fast_leaves)(selected_call f).
Lemma picked_fine {F} w f (s:state 64 F) r t k:
pick w request_functions=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->has_word s kind_key w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work statement_steps rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(normal_quote _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(source_work_total statement_steps(selected_call f)s)as(j&J).
destruct(picked_test request_args w f request_functions s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(dispatch_picks request_args w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(normal_quote_sound _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w request_functions=Some f ->List.In(f,1%nat)hash_touches ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->has_word s kind_key w->Qf4.work_at s request_loop (moving_fee rg rb single_fee).
Proof.
intros P In Bound;refine(moving_work rg rb single_fee (fun u:state 64 F=>has_word u kind_key w) (fun _ H=>H) eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(dispatch_picks request_args w f _ a Ka P) in E.
refine(counted_call_moves hash_touches f request_args i_key (Var Local roots_key) 32 1 (fun u=>has_word u kind_key w) hash_touches_sound In (proj2 Qa9D.request_shape) eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold has_word;rewrite(framed_sound kind_key (counted_call f request_args i_key) ltac:(vm_compute;reflexivity) _ _ _ G Logic.I);exact Kb|].
refine(local_base_kept _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=moving_fee rg rb single_fee.
Lemma request_loop_work {F}:@fine_budget F statement_steps request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic (unlisted s))as[U|U].
- refine(N.le_trans _ _ _ (no_kind_work s M U r t k E G W) _);vm_compute;discriminate.
- apply not_all_ex_not in U as(w & Not).
assert(K:has_word s kind_key w)by(apply NNPP;intro No;apply Not;contradiction).
unfold request_functions in Not;cbn [List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind (n2w 0) (strlit "htr_deposit") eq_refl deposit_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind (n2w 1) (strlit "htr_wdreq") eq_refl wdreq_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind (n2w 2) (strlit "htr_cons") eq_refl cons_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind (n2w 3) (strlit "htr_bdep") eq_refl bdep_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind (n2w 4) (strlit "htr_bexit") eq_refl bexit_touch _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn [fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using (fun _ _=>Some dispatch_loop_cost) (normal_lookup leaves) request_list with Some n=>n|None=>0 end.
Lemma list_work {F}:@fine_budget F statement_steps request_list list_fee.
Proof.
refine(normal_quote_using_sound (fun _ _=>Some dispatch_loop_cost) _ leaf_sound _ _ _ _).
- repeat split;intros price [= <-] s r t k M E G W;exact(N.le_trans _ _ _ (request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves |+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match normal_quote (normal_lookup request_prices) requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@fine_budget F statement_steps requests total_requests.
Proof. refine(normal_quote_sound _ (put_body_bound _ _ _ _ _ _ leaf_sound request_decl list_work) _ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QbZO.

Module QbZP.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Import Qcgq.
Definition leaf_loop_fee (g:exp 64)(b:prog 64):option N:=option_map (moving_fee g b)(normal_quote (normal_lookup fast_leaves) b).
Lemma root_loop {F} g f args j price:List.In (f,j) hash_touches ->List.nth_error args j=Some scan_address ->
leaf_loop_fee g (counted_call f args i_key)=Some price ->
@fine_budget F statement_steps (While g (counted_call f args i_key)) (statement_steps (While g (counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(normal_quote _ _)as[n|]eqn:Q;[|discriminate].
intros [= <-] s r t k M E G W;refine(N.le_trans _ _ _ (moving_work g (counted_call f args i_key) n (fun _:state 64 F=>True) (fun _ _=>Logic.I) eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(normal_quote_sound _ fast_sound _ _ Q a x y i Ma).
- apply(counted_call_moves hash_touches f args i_key (Var Local roots_key) 32 j);[exact hash_touches_sound|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(local_base_kept _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee (normal_lookup fast_leaves) payload with Some n=>n|None=>0 end.
Print payload_fee.
End QbZP.

Module Qcgr.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import Qlx Qhg Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.
Import QbZP.
Import QbZO.
Definition outer_prices r:=leaves |+ (strlit "htr_payload",QbZP.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match normal_quote (normal_lookup (outer_prices r)) (function_body guestFn_htr_new_payload_request) with Some n=>n|None=>0 end.
Definition payload_merkle:=Eval vm_compute in merkle_cost total_requests.





Print payload_merkle.
End Qcgr.

Module QcIo.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qlx Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.

Import QbZO.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.

Import QaMZ QJ Qaa Qax Qae QeU QxF QvP Qa3J QbJl Qdy Qcgr QbZP.

Import QM4.
 
Definition heaped (G:list (panSem.v 64) ->Prop) (n:N) (P:list (panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs /\heap_word w /\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held (G:list (panSem.v 64) ->Prop) (n:N) (P:list (panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs /\heap_word w /\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->heap_word w' ->space w'<=space w ->kr v w' k.
Lemma held_ok F f ps body sh G n P:FLOOKUP guest_table f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f (heaped G n P) ->@spec_ok F f (held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh (Gv & Hw & Hx & Hr) r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs (fun k=>k<=n) (fun v _ k=>k<=n /\P vs v) M W L Sh (conj Gv (conj Hw (conj (fun _ h=>h) (fun v _ k a b=>conj a b)))) r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' & W' & Le & Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as <- <- <-.
destruct(floor_room body s t _ Fl M (proj2(heap_is s w W)Hw) E eq_refl)as(Rm & Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(heap_is t _ W')Ht)|rewrite <-(space_is t _ W'),<-(space_is s w W);exact Rm].
Qed.
 
Definition taken_paid:spec:=fun vs w kx kr=>match vs with [panSem.Val(Word n)]=>
(forall k,k<=100 ->kx k) /\heap_word w /\forall v w' k,k<=100 ->heap_word w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma taken_paid_ok F:@spec_ok F (strlit "alloc") taken_paid.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn [taken_paid] in H;try contradiction;destruct H as(Hx & Hw & Hr).
pose proof(alloc_spec F ps body sh D s w _ (fun k=>k<=100)(fun _ _ k=>k<=100) M W L Sh (conj (fun _ h=>h)(fun _ _ _ h _=>h)) r t k E Nt K)as C.
pose proof(taken_heap_ok F ps body sh D s w [ValWord n] (fun _=>True)(fun _ w' _=>heap_word w' /\space w'+w2n n<=space w) M W L Sh
(conj (fun _=>Logic.I)(conj Hw (fun _ _ _ a b=>conj a b))) r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1 & _ & C),T as(w' & W' & T1 & T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma space_cap w:space w<=2952790018.
Proof.
assert(Lim:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
 
Lemma ceil_lookup:FLOOKUP guest_table (strlit "ceil_log2")=Some([(strlit "n",One)],(function_body guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma max_lookup:FLOOKUP guest_table (strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition top_bits:N:=28.
Definition modest (vs:list (panSem.v 64)):Prop:=match vs with [panSem.Val(Word n)]=>w2n n<=2^top_bits|_=>False end.
Definition log_of (vs:list (panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with [panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=top_bits /\w2n n<=2^w2n d|_,_=>False end.
Lemma one_shifted (d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl (n2w 1) d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb (negb _) _);[discriminate H|];injection H as <-.
rewrite lsl_value by exact Ld;change(w2n (n2w 1:word 64)) with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem ceil_heaped F:@spec_ok F (strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F [] 10 _ _ _ _ _ (specs_nil) ceil_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,top_bits in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(open_loop (fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28 /\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n (n2w 0:word 64)) with 0;unfold after;lia].
- intros l w1 a (d & -> & Ld & La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(one_shifted (w2n d) r ltac:(lia) R)as V1;split;intro G1.
+ apply word_test in G1;cbn [word_cmp] in G1;rewrite lower_iff in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec (w2n d) 28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite add_small by(unfold wrap;lia);unfold after;lia].
+ apply word_test_not in G1;cbn [word_cmp] in G1;rewrite lower_iff in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,top_bits;split;assumption].
Qed.
Definition one_of (vs:list (panSem.v 64)) (v:panSem.v 64):Prop:=match vs with [a;b]=>v=a \/v=b|_=>False end.
Theorem max_heaped F:@spec_ok F (strlit "max") (heaped (fun _=>True) 100 one_of).
Proof.
apply(body_ok F [] 10 _ _ _ _ _ (specs_nil) max_lookup eq_refl);intros vs w kx kr Sh (_ & Hw & Hx & Hr).
destruct vs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma mark_heaped F:@spec_ok F (strlit "heap_mark") (heaped (fun _=>True) 100 (fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh (_ & _ & Hx & Hr);exact(mark_spec F ps body sh D s w vs kx kr M W L Sh (conj Hx (fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP guest_table (strlit "heap_mark")=Some(ps,(function_body guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem ceil_held F:@spec_ok F (strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(held_ok F _ _ _ _ _ _ _ ceil_lookup ltac:(vm_compute;reflexivity) (ceil_heaped F)). Qed.
Theorem max_held F:@spec_ok F (strlit "max") (held (fun _=>True) 100 one_of).
Proof. exact(held_ok F _ _ _ _ _ _ _ max_lookup ltac:(vm_compute;reflexivity) (max_heaped F)). Qed.
Theorem mark_held F:@spec_ok F (strlit "heap_mark") (held (fun _=>True) 100 (fun _ _=>True)).
Proof. destruct mark_lookup as(ps & sh & D);exact(held_ok F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (mark_heaped F)). Qed.
End QcIo.

Module Qc5I.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qlx Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.

Import QbZO.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.

Import QaMZ QJ Qaa Qax Qae QeU QxF QvP Qa3J QbJl Qdy Qcgr QbZP.
Import QM4 QcIo.

 
Definition pair_cost:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->normal_lookup Qcgq.fast_leaves f=Some n ->@spec_ok F f (cost_only n).
Proof. intros D Q;exact(cost_only_ok F _ _ _ _ _ D (Qcgq.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition tree_table:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held (fun _=>True) 100 one_of);(strlit "heap_mark",held (fun _=>True) 100 (fun _ _=>True));
(strlit "alloc",taken_paid);(strlit "memcpy",guarded Q3Q.fits copy_price source_in);(strlit "memzero",guarded Q3Q.fits clear_steps (fun _ _=>True));(strlit "sha256_pair",cost_only pair_cost);(strlit "heap_release",cost_only 5)].
Lemma pair_flat F:@spec_ok F (strlit "sha256_pair") (cost_only pair_cost).
Proof. flat. Qed.
Lemma release_flat F:@spec_ok F (strlit "heap_release") (cost_only 5).
Proof. flat. Qed.
Lemma tree_table_ok F:@specs_ok F tree_table.
Proof.
unfold tree_table;repeat(apply specs_cons;[|]);[exact(ceil_held F)|exact(max_held F)|exact(mark_held F)|exact(taken_paid_ok F)|exact(memcpy_source F)|exact(memzero_spec F)|exact(pair_flat F)|exact(release_flat F)|exact specs_nil].
Qed.
Lemma tree_lookup:FLOOKUP guest_table (strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(function_body guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition row_leaves (vs:list (panSem.v 64)):Prop:=match vs with [_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28 /\w2n l<=2^28|_=>False end.
Definition tree_fee:N:=1360000000000.
 
Lemma times_32 (a:word 64):w2n a<=2^28 ->w2n (a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n (n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma half_value (c:word 64) r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb (negb (bool_decide(1=0))) false)with false in H;injection H as <-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small (a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in *;rewrite <-(n2w_w2n a),<-(n2w_w2n b) at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma scan_most b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with |- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t |- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition small_copy:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma short_price a b:copy_price [a;b;panSem.Val (Word (n2w 32))]=small_copy.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with |- Q3Q.fits [_;_;panSem.Val (Word (n2w 32))]=>vm_compute;reflexivity end;
rewrite ?short_price in *;unfold small_copy in *.
 
Lemma tree_sizes (n d s:word 64) a b:log_of [panSem.Val (Word n)] (panSem.Val (Word d)) ->wordLang.word_sh ast.Lsl (n2w 1) (w2n d)=Some s ->
space a+w2n (s*n2w 32)%w<=space b ->w2n d<=28 /\w2n n<=w2n s /\1<=w2n s<=92274688 /\w2n (n*n2w 32)%w=32*w2n n /\w2n ((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld & Ln) Sh Sp;unfold top_bits in Ld;pose proof(one_shifted (w2n d) s ltac:(lia) Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite times_32 in Sp by exact Up;pose proof(space_cap b);pose proof(space_cap a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2 (w2n d) ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite <-V in Ln;change(2^28)with 268435456 in *.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply times_32;change(2^28)with 268435456;lia.
- rewrite times_32;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of [panSem.Val (Word ?n)] (panSem.Val (Word ?d)),S:wordLang.word_sh ast.Lsl (n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n (?s*n2w 32)%w<=space ?b |- _=>
destruct(tree_sizes n d s a b L S T)as(?Ld & ?Ln & (?Sl & ?Sh) & ?Vn & ?Vr) end.
Lemma copy_most a b (x:word 64):w2n x<=2952790016 ->copy_price [a;b;panSem.Val (Word x)]<=35433480902.
Proof. intro H;exact(scan_most 38 96 (w2n x) 2952790016 H). Qed.
Lemma clear_most a (x:word 64):w2n x<=2952790016 ->clear_steps [a;panSem.Val (Word x)]<=23991419371.
Proof. intro H;exact(scan_most 36 65 (w2n x) 2952790016 H). Qed.
Ltac bulk:=repeat match goal with
| H:?k<=copy_price [?a;?b;panSem.Val (Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H (copy_most a b x ltac:(lia)));clear H
| H:?k<=clear_steps [?a;panSem.Val (Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H (clear_most a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,taken_paid,guarded,priced,cost_only.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem tree_heaped F:@spec_ok F (strlit "merkleize") (heaped row_leaves tree_fee (fun _ _=>True)).
Proof.
apply(body_ok F tree_table 40 _ _ _ _ _ (tree_table_ok F) tree_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn & Gl).
unfold guestFn_merkleize;open_step;unfold tree_table;twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,tree_fee in *;lia].
all:try solve[apply Hr;[unfold after,tree_fee in *;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold Q3Q.fits,last_word;cbn [List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,tree_fee in *;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with |- goes _ _ _ (_::?base) _ _ _ _ _ _=>apply(open_loop (fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base /\1<=w2n cur<=w2n w4 /\a+14000*w2n cur<=59426000000+14000*w2n w4)) end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a (cur & -> & Cu & Ac);reduce;split;[apply Hx;unfold after,tree_fee;lia|split;intro Gc].
- apply word_test in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h |- _=>pose proof(half_value _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf /\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod (w2n cur) 2 ltac:(discriminate));pose proof(N.mod_lt (w2n cur) 2 ltac:(discriminate));lia).
match goal with |- goes _ _ _ (_::?base) _ ?a0 _ _ _ _=>set(st:=a0);apply(open_loop (fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base /\w2n j<=w2n hf /\a<=st+13700*w2n j)) end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2 (j & -> & Lj & Aj);reduce;split;[apply Hx;unfold after,tree_fee;lia|split;intro Gj].
+ apply word_test in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold pair_cost in *;try solve[apply Hx;unfold after,tree_fee in *;lia].
eexists;split;[reflexivity|rewrite add_small by(unfold wrap;lia);unfold after;lia].
+ apply word_test_not in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
match goal with |- goes _ _ _ (_::?base) _ _ _ _ _ _=>apply(open_loop (fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base /\w2n d<=28 /\a<=1351272000100+13800*w2n d)) end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2 (d & -> & Lj & Aj);reduce;split;[apply Hx;unfold after,tree_fee;lia|split;intro Gj].
+ apply word_test in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold pair_cost in *;try solve[apply Hx;unfold after,tree_fee in *;lia].
eexists;split;[reflexivity|rewrite add_small by(unfold wrap;lia);unfold after;lia].
+ twalk;short;try solve[apply Hx;unfold after,tree_fee in *;lia].
all:apply Hr;[unfold after,tree_fee in *;lia|exact Logic.I].
Qed.
Theorem tree_held F:@spec_ok F (strlit "merkleize") (held row_leaves tree_fee (fun _ _=>True)).
Proof. exact(held_ok F _ _ _ _ _ _ _ tree_lookup ltac:(vm_compute;reflexivity) (tree_heaped F)). Qed.
End Qc5I.

Module QdKa.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qlx Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.

Import QbZO.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.

Import QaMZ QJ Qaa Qax Qae QeU QxF QvP Qa3J QbJl Qdy Qcgr QbZP.
Import QM4 QcIo Qc5I.

 
Definition few:N:=92274688.
Definition few_chunks (vs:list (panSem.v 64)):Prop:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n<=few|_=>False end.
Definition progress_table:specs:=[(strlit "heap_mark",held (fun _=>True) 100 (fun _ _=>True));(strlit "alloc",taken_paid);(strlit "merkleize",held row_leaves tree_fee (fun _ _=>True));
(strlit "memcpy",guarded Q3Q.fits copy_price source_in);(strlit "memzero",guarded Q3Q.fits clear_steps (fun _ _=>True));(strlit "sha256_pair",cost_only pair_cost);(strlit "heap_release",cost_only 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(mark_held F)|exact(taken_paid_ok F)|exact(tree_held F)|exact(memcpy_source F)|exact(memzero_spec F)|exact(pair_flat F)|exact(release_flat F)|exact specs_nil].
Qed.
Lemma progress_lookup:FLOOKUP guest_table (strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_merkleize_progressive,One)).
Proof. vm_compute;reflexivity. Qed.
Definition progress_fee:N:=20410000000000.
Lemma four_shift (c:word 64) r:w2n c<=2^28 ->wordLang.word_sh ast.Lsl c 2=Some r ->w2n r=4*w2n c.
Proof.
intros L H;change(2^28)with 268435456 in L;unfold wordLang.word_sh in H;destruct(andb (negb _) _);[discriminate H|];injection H as <-.
rewrite lsl_value by lia;change(2^2)with 4;rewrite N.mod_small by(unfold wrap;lia);lia.
Qed.
Lemma short_clear a:clear_steps [a;panSem.Val (Word (n2w 32))]=296.
Proof. vm_compute;reflexivity. Qed.
Ltac brief:=short;rewrite ?short_clear in *;try match goal with |- Q3Q.fits [_;panSem.Val (Word (n2w 32))]=>vm_compute;reflexivity end.
 
Definition rounds_at (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists (k:N) (off size kw:word 64),
l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base /\k<=15 /\w2n kw=k /\w2n size=4^k /\3*w2n off+1=4^k /\heap_word w /\a<=h+(tree_fee+300)*k.
Theorem progress_heaped F:@spec_ok F (strlit "merkleize_progressive") (heaped few_chunks progress_fee (fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _ (progress_table_ok F) progress_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold few_chunks,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in *;lia].
match goal with |- goes _ _ _ (_::_::_::?base) _ _ _ _ _ _=>apply(open_loop (rounds_at base 1000)) end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after,tree_fee;lia]. }
intros l' u a (r0 & off & size & kw & -> & Lk & Vk & Vs & Vo & Hu & Ak);reduce;split;[apply Hx;unfold after,tree_fee,progress_fee in *;lia|split;intro Gc].
- apply word_test in Gc;cbn [word_cmp] in Gc;rewrite lower_iff in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n (n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
twalk;try assumption;unfold row_leaves,tree_fee in *;try solve[apply Hx;unfold after,progress_fee in *;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r |- _=>pose proof(four_shift _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite add_small by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after,tree_fee;lia|shown;fail].
- clear Gc;assert(Ak':a<=20400000006000)by(unfold tree_fee in Ak;lia);clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in *;lia].
match goal with |- goes _ _ _ ((_,_)::(_,_)::(_,_)::?base) _ _ _ _ _ _=>apply(open_loop (fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base /\w2n c<=15 /\a2+13700*w2n c<=20400000007000+13700*15)) end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2 (c & -> & Lc & Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+ apply word_test in Gj;cbn [word_cmp] in Gj;
assert(Pc:1<=w2n c)by(destruct(N.eq_dec (w2n c) 0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite <-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold pair_cost in *;try solve[apply Hx;unfold after,progress_fee in *;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+ twalk;brief;try solve[apply Hx;unfold after,progress_fee in *;lia].
all:apply Hr;[unfold after,progress_fee in *;lia|exact Logic.I].
Qed.
 
Lemma mix_flat F:@spec_ok F (strlit "mix_in_length") (cost_only 2590459791455).
Proof. flat. Qed.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped few_chunks progress_fee (fun _ _=>True));(strlit "mix_in_length",cost_only 2590459791455)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(mix_flat F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP guest_table (strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=23000459792000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F (strlit "htr_plist_chunks") (heaped few_chunks list_fee (fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _ (list_table_ok F) list_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold few_chunks in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in *;try solve[apply Hx;unfold after,list_fee in *;lia].
all:apply Hr;[unfold after,list_fee in *;lia|exact Logic.I].
Qed.
 
Definition packed_few (_:list (panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct [panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few|_=>False end.
Lemma copy_flat F:@spec_ok F (strlit "memcpy") (cost_only 3825909825638).
Proof. flat. Qed.
Lemma clear_flat F:@spec_ok F (strlit "memzero") (cost_only 2590459777786).
Proof. flat. Qed.
Definition pack_table:specs:=[(strlit "alloc",taken_paid);(strlit "memcpy",cost_only 3825909825638);(strlit "memzero",cost_only 2590459777786)].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(taken_paid_ok F)|exact(copy_flat F)|exact(clear_flat F)|exact specs_nil]. Qed.
Lemma pack_lookup:FLOOKUP guest_table (strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_pack_bytes,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition pack_fee:N:=6416369604000.
Lemma chunk_count (c:word 64) r a b:wordLang.word_sh ast.Lsr c 5=Some r ->space a+w2n (r*n2w 32)%w<=space b ->w2n r<=few.
Proof.
intros H Sp;unfold wordLang.word_sh in H;destruct(andb (negb _) _);[discriminate H|];injection H as <-.
pose proof(space_cap b);pose proof(space_cap a);unfold few.
set(r:=word_lsr c 5) in *;assert(V:w2n r=w2n c/32)by(unfold r;rewrite w2n_lsr;reflexivity).
pose proof(below_wrap c)as Bc;change wrap with 18446744073709551616 in Bc.
pose proof(N.div_mod (w2n c) 32 ltac:(discriminate))as Dm.
assert(E:w2n (r*n2w 32)%w=32*w2n r).
{ unfold word_mul;rewrite w2n_n2w;change(w2n (n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
lia.
Qed.
Theorem pack_heaped F:@spec_ok F (strlit "pack_bytes") (heaped (fun _=>True) pack_fee packed_few).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _ (pack_table_ok F) pack_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try solve[apply Hx;unfold after,pack_fee in *;lia].
all:apply Hr;[unfold after,pack_fee in *;lia|unfold packed_few,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F (strlit "pack_bytes") (held (fun _=>True) pack_fee packed_few).
Proof. exact(held_ok F _ _ _ _ _ _ _ pack_lookup ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
 
Definition bytes_table:specs:=[(strlit "heap_mark",held (fun _=>True) 100 (fun _ _=>True));(strlit "pack_bytes",held (fun _=>True) pack_fee packed_few);
(strlit "htr_plist_chunks",heaped few_chunks list_fee (fun _ _=>True));(strlit "heap_release",cost_only 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(mark_held F)|exact(pack_held F)|exact(list_heaped F)|exact(release_flat F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP guest_table (strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=29416829397000.
Theorem bytes_heaped F:@spec_ok F (strlit "htr_pbytes") (heaped (fun _=>True) bytes_fee (fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _ (bytes_table_ok F) bytes_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in *;try solve[apply Hx;unfold after,bytes_fee in *;lia].
all:first[apply Hr;[unfold after,bytes_fee in *;lia|exact Logic.I]|idtac].
all:match goal with H:packed_few _ (panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
End QdKa.

Module QdKb.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qlx Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import QbqS Qbxp.

Import QbZO.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.

Import QaMZ QJ Qaa Qax Qae QeU QxF QvP Qa3J QbJl Qdy Qcgr QbZP.
Import QM4 QcIo Qc5I QdKa.

 
 
Definition soft (n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->(heap_word w ->heap_word w') ->kr v w' k.
Lemma soft_ok F f ps body sh n:FLOOKUP guest_table f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f (cost_only n) ->@spec_ok F f (soft n).
Proof.
intros D Fl C ps' body' sh' D' s w vs kx kr M W L Sh (Hx & Hr) r t k E Nt K.
pose proof(C ps' body' sh' D' s w vs (fun k=>k<=n)(fun _ _ k=>k<=n) M W L Sh (conj (fun _ h=>h)(fun _ _ _ h _=>h)) r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' & W' & Le);exists w';split;[exact W'|apply Hr;[exact Le|]].
rewrite D in D';injection D' as <- <- <-;intro Hw.
exact(proj1(heap_is t _ W')(proj2(floor_room body s t _ Fl M (proj2(heap_is s w W)Hw) E eq_refl))).
Qed.
Ltac soften:=eapply soft_ok;[vm_compute;reflexivity|vm_compute;reflexivity|flat].




















 
Definition tx_hashes:prog 64:=site tx_path payload.
Definition wd_hashes:prog 64:=site wd_path payload.
Definition loop_part (p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition round_fee:N:=29416829397100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped (fun _=>True) bytes_fee (fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F (s:state 64 F):mapped s ->has_heap s ->Qf4.work_at s (loop_part tx_hashes) round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s [] _ (round_table_ok F) M (env_nil s) _).
intros w W;pose proof(proj1(heap_is s w W)H)as Hw.
let v:=eval vm_compute in (loop_part tx_hashes) in change(loop_part tx_hashes)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in *;unfold after in *;try lia.
Qed.
Definition tx_fee:N:=Eval vm_compute in moving_fee (loop_guard tx_hashes) (loop_part tx_hashes) round_fee.
Lemma tx_hashes_priced F (s:state 64 F):mapped s ->has_heap s ->Qf4.work_at s tx_hashes tx_fee.
Proof.
intros M H;destruct payload_loops as(L1 & A1 & _).
assert(Sh:tx_hashes=While (loop_guard tx_hashes) (loop_part tx_hashes))by(vm_compute;reflexivity).
assert(Bd:loop_part tx_hashes=counted_call (strlit "htr_pbytes") (loop_args tx_hashes) i_key)by(vm_compute;reflexivity).
change tx_fee with (moving_fee (loop_guard tx_hashes) (loop_part tx_hashes) round_fee).
rewrite Sh at 1;refine(moving_work _ _ round_fee has_heap (fun _ h=>h) _ (fun u Mu Hu=>round_priced F u Mu Hu) _ s M H).
- vm_compute;reflexivity.
- rewrite Bd;apply(counted_call_moves hash_touches (strlit "htr_pbytes") _ i_key (Var Local roots_key) 32 2);[exact hash_touches_sound|exact pbytes_touch|exact A1|reflexivity|].
intros a z Ma Ha Run;split.
+ rewrite <-Bd in Run;exact(proj2(floor_room (loop_part tx_hashes) a z None ltac:(vm_compute;reflexivity) Ma Ha Run eq_refl)).
+ refine(local_base_kept _ _ _ _ _ _ _ Run);vm_compute;reflexivity.
Qed.
Definition wd_extra:N:=Eval vm_compute in match leaf_loop_fee (loop_guard wd_hashes) (loop_part wd_hashes) with Some n=>n|None=>0 end.
Definition wd_fee:N:=Eval vm_compute in statement_steps wd_hashes+wd_extra.


Print tx_fee. Print wd_fee.
End QdKb.

Module QdKc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qay QJ QN QT QQ Qax QbV Qaf.
Import Qbc Q2v Qa5 QJU.
Import Parameters SourceSemantics.
Import Qav Qcs0 QcJL QaTu Qmh Qlk Qit Qp1 QG.
Local Opaque guest_table evaluate function_body.
Import QcH Qf4 QaO QxF QvP Qae.
Import panProps.
Import Qaa Qab QgB QaZ5 Qa6w Qa9D.
Open Scope N_scope.
 
Local Transparent function_body.
Definition tx_loop_body:=site tx_path payload.
Definition hash_mark (p:prog 64):bool:=match p with While _ (Seq (panLang.Call _ f _) _)=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition outside_hash f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit ["main";"htr_new_payload_request";"htr_payload"])).
Example tx_loop_body_marked:hash_mark tx_loop_body=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Example hash_exclusions:forallb(excluded_entry hash_mark outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma request_lookup:FLOOKUP guest_table (strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(function_body guestFn_htr_new_payload_request,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma payload_lookup:FLOOKUP guest_table (strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(function_body guestFn_htr_payload,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table tx_loop_body.
Definition hash_safe {F} (p:prog 64) (s:state 64 F):=forall u,reached p s tx_loop_body u ->guest_arenas u.
Definition hash_path {F} p:=forall s:state 64 F,mapped s ->guest_arenas s ->hash_safe p s.
Definition no_hash:=excludes_site hash_mark outside_hash.
Lemma no_hash_safe {F} p (s:state 64 F):code s=guest_table ->no_hash p=true ->hash_safe p s.
Proof.
intros C E u R;pose proof(excluded_reach _ _ hash_exclusions _ _ _ _ C E R) as Off;rewrite tx_loop_body_marked in Off;discriminate Off.
Qed.
Lemma hash_children {F} p (s:state 64 F):hash_mark p=false ->
(forall q u,child_run p s q u ->hash_safe q u) ->hash_safe p s.
Proof.
intros Off Step u R;destruct(reach_first _ _ _ _ R) as [(-> & ->)|(a & b & A & B)].
- rewrite tx_loop_body_marked in Off;discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma hash_path_skip {F} p:no_hash p=true ->@hash_path F p.
Proof. intros Q s M _;apply no_hash_safe;[exact(proj1 M)|exact Q]. Qed.
Lemma hash_path_decl {F} k sh e p:@hash_path F p ->@hash_path F (Dec k sh e p).
Proof.
intros Path s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma hash_path_seq {F} a b:@hash_path F a -> @hash_path F b ->
(forall s t:state 64 F,mapped s ->guest_arenas s ->evaluate(a,s)=(None,t) ->guest_arenas t) ->
@hash_path F (Seq a b).
Proof.
intros L R Keep s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply mapped_preserved;eassumption|eapply Keep;eassumption].
Qed.
Lemma hash_path_last {F} a b:@hash_path F a ->no_hash b=true ->@hash_path F (Seq a b).
Proof.
intros Left Right s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply no_hash_safe;[exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step))|exact Right].
Qed.
Lemma hash_path_bind {F} k sh f args p:hash_mark(DecCall k sh f args p)=false ->outside_hash f=true ->
@arena_call_effect F f -> @hash_path F p ->@hash_path F (DecCall k sh f args p).
Proof.
intros Mk Off Keep Path s M A;apply hash_children;[exact Mk|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>apply no_hash_safe;[exact(proj1 M)|exact(excluded_body _ _ hash_exclusions _ _ _ _ _ _ (proj1 M) E Off)] end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & Cl);rewrite(proj1 M) in L end.
apply Path.
+ match goal with E:evaluate(_,?entry)=_ |- _=>exact(mapped_preserved _ entry _ _ E M) end.
+ match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L (dec_clock s) z v M A E) end.
Qed.
Local Transparent tx_loop_body.
Lemma loop_open:exists g b,tx_loop_body=While g b /\no_hash b=true /\arena_check checkpoint_env b=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
 
Lemma hash_itself {F}:@hash_path F tx_loop_body.
Proof.
intros s M A u R;destruct loop_open as(g & b & Eq & Off & Chk);rewrite Eq in R.
assert(I:forall q v,reached (While g b) s q v ->(q=While g b /\guest_arenas v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> & Ax)|Ex];[|right;exact(exclusion_step _ _ hash_exclusions _ _ _ _ (proj1 Mx) Step Ex)].
inversion Step;subst;[right;exact Off|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_ |- _=>refine(arena_check_sound checkpoint_env checkpoint_env_sound _ Chk (dec_clock x) v r Mx Ax E _);destruct K as[->| ->];exact Logic.I end. }
destruct(I _ _ R)as[(_ & Q)|Q];[exact Q|].
exfalso;rewrite <-Eq in Q;revert Q;vm_compute;discriminate.
Qed.
Local Opaque tx_loop_body.
Lemma hash_route {F} f args ps body rt:FLOOKUP guest_table f=Some(ps,(body,rt)) ->@hash_path F body ->@hash_path F (panLang.Call (Some(None,None)) f args).
Proof.
intros Decl Body s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
Qed.
Lemma routine_effect {F} f ps body rt:FLOOKUP guest_table f=Some(ps,(body,rt)) ->arena_check checkpoint_env body=true ->@arena_call_effect F f.
Proof.
intros D C vs p ls sh L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(arena_check_sound checkpoint_env checkpoint_env_sound _ C (set_locals ls s) t (Some(panSem.Return v)) M A E Logic.I).
Qed.
Lemma mark_lookup:FLOOKUP guest_table (strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac route_step:=first [apply hash_path_decl
|eapply hash_path_bind;[reflexivity|vm_compute;reflexivity|first[apply alloc_arena_call|exact(routine_effect _ _ _ _ mark_lookup ltac:(vm_compute;reflexivity))]|]
|eapply hash_path_seq;[apply hash_path_skip;vm_compute;reflexivity| |intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]].
Lemma payload_path {F}:@hash_path F (function_body guestFn_htr_payload).
Proof.
unfold function_body;cbn [guestFn_htr_payload body];repeat route_step.
eapply hash_path_last;[exact(@hash_itself F)|vm_compute;reflexivity].
Qed.
Lemma request_path {F}:@hash_path F (function_body guestFn_htr_new_payload_request).
Proof.
unfold function_body at 1;cbn [guestFn_htr_new_payload_request body];do 2 route_step.
eapply hash_path_last;[eapply hash_route;[exact payload_lookup|exact(@payload_path F)]|vm_compute;reflexivity].
Qed.
Ltac main_step:=first [apply hash_path_decl
|eapply hash_path_last;[eapply hash_route;[exact request_lookup|exact(@request_path _)]|vm_compute;reflexivity]
|eapply hash_path_bind;[reflexivity|vm_compute;reflexivity|apply alloc_arena_call|]
|eapply hash_path_seq;[apply hash_path_skip;vm_compute;reflexivity| |first [apply decoded_arenas|intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Lemma main_hash_path {F}:@hash_path F after_mem_init.
Proof. unfold after_mem_init,main_body;cbn [guestFn_main body];repeat main_step. Qed.
Lemma main_hash_safe {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->hash_safe main_body s.
Proof.
intros M Base;change main_body with (Seq first_initializer after_mem_init);apply hash_children;[reflexivity|].
intros q u St;inversion St;subst.
- apply no_hash_safe;[exact(proj1 M)|vm_compute;reflexivity].
- apply main_hash_path;[eapply mapped_preserved;eassumption|eapply first_initializer_arenas;eassumption].
Qed.
Theorem tx_arenas {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s tx_loop_body u ->guest_arenas u.
Proof.
intros M Base;revert u;change(hash_safe QG.entry_call s);apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
exact(main_hash_safe (set_locals ls(dec_clock s)) M Base).
Qed.
Theorem tx_heap {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s tx_loop_body u ->has_heap u.
Proof.
intros M Base R;destruct(tx_arenas s u M Base R) as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
End QdKc.

Module Qc5J.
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
Import Qjt QU QdQ QT QN Qlk Qa1 Qhm QQ QkT Qng QaM Qgb Qau QgB Qa0 QaT Qaa QaW Qa5e Qsp QcR Qa6v QaZ5 QJ Qab QaL QaVi Qalz Qa1n QsE Qa6w Qbbm Qa9D.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import Qhx QbeL Qa9C.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qlx Qah4.
Import QbcY QrO.
Import QbeR.
Import Qblx Q4G.
Import QbqR QaOK.
Import QagA Qbud QrL.
Import Qbxp.


Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.

Import QaMZ QJ Qaa Qax Qae QeU QxF QvP Qa3J QbJl Qdy Qcgr QbZP.
Import QdKb QdKc QbqS Qcgq QbZO Qwv Qav Qak.
 
Definition is_tx (b:prog 64):bool:=match b with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee (g:exp 64)(b:prog 64):option N:=if is_tx b then Some tx_fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee (normal_lookup fast_leaves) payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root (start:state 64 F):reached_env root start (normal_lookup fast_leaves).
Proof. intros f ps p sh n D Q;apply everywhere_reached;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Lemma tx_loop_reached:reached_budget QG.entry_call start tx_hashes tx_fee.
Proof. intros s r t k R M;exact(tx_hashes_priced F s M (tx_heap start s Ms Base R) r t k). Qed.
Lemma payload_reached:reached_budget QG.entry_call start payload thin_payload_fee.
Proof.
refine(reached_quote_with_loops _ start thin_loop_fee _ (leaves_reached _ start) _ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=tx_fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _ (tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply everywhere_reached;change(leaf_loop_fee (loop_guard wd_hashes) (loop_part wd_hashes)=Some price)in P.
exact(root_loop (loop_guard (site wd_path payload)) _ (loop_args (site wd_path payload)) _ price withdrawal_touch (proj2(proj2(proj2 payload_loops))) P).
Qed.
Definition thin_prices:=outer_prices total_requests |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:reached_env QG.entry_call start (normal_lookup thin_prices).
Proof.
intros f ps p sh n D Q;unfold normal_lookup,thin_prices,outer_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as <-;destruct payload_decl as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as <-;destruct requests_decl as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;apply everywhere_reached,requests_work. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N3];[congruence|].
apply everywhere_reached;exact(leaf_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match normal_quote (normal_lookup thin_prices) (function_body guestFn_htr_new_payload_request) with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:phase_ok Merkle thin_merkle.
Proof.
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome.
assert(Ms:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qav.declaration_base _ _ _ D)as B.
refine(reached_quote_sound _ _ (fun _ _=>None) _ (thin_env (set_clock k s0) Ms B) _ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.


Print thin_payload_fee. Print thin_merkle.
End Qc5J.

Module QbcX.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QaMm.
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
destruct (Qbn8.source_block_simulation p b P (charge s) r (charge u) t ctx l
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
End QbcX.

Module Qc5K.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QaMm.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import QbcX.
Lemma expression_clock_witness {a F} ps price (s : crepSem.state a F) t ctxt l ck st :
line_delta ps=Some price -> rels s t ctxt l ->
evaluate (nested_seq ps,set_clock (clock t+ck) t)=(None,st) ->
crepSem.clock s=clock st -> ck=price.
Proof. exact(QaC6.expression_clock_witness ps price (charge s) t ctxt l ck st). Qed.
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
End Qc5K.

Module Qc5L.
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

Import QaC6.

Import QaEe.
Import Qbn8.
Local Open Scope fmap_scope.
Import Qblz QbcX.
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
End Qc5L.

Module QbiL.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QbcX Qc5K Qc5L.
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
End QbiL.

Module QcIp.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QbcX QbiL.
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
End QcIp.

Module QaZ9.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill (i:N) : nat :=
if i =? 151 then 25%nat else if i =? 154 then 43%nat else if i =? 661 then 8%nat else O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p | S k=>Seq Tick (ticks k p) end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in (i,match p with Seq h b=>Seq h(ticks (bill i) b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted (p:list(N*prog 64)):=filter_skip (List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i (h p:prog 64) :
emitted [(i,Seq h (Seq Tick p))] = emitted [(i,Seq h p)].
Proof.
unfold emitted;cbn [List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct (flatten false h i _ [] []) as [x [b m]].
destruct (flatten false p i m [] []) as [y [d k]].
cbn [filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i (h p:prog 64) n :
emitted [(i,Seq h (ticks n p))] = emitted [(i,Seq h p)].
Proof. induction n;[reflexivity|cbn [ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list (ds:list (N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as [|[i p] ds IH];[reflexivity|].
assert(Head:emitted [meter(i,p)]=emitted [(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in *;cbn [List.map filter_skip] in *.
destruct (prog_to_section (meter (i,p))), (prog_to_section(i,p)).
cbn [filter_skip] in *. rewrite IH. now inversion Head.
Qed.
Lemma erased : emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End QaZ9.

Module QbOf.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
 
Section Segments.
Context {a:N}.
 
 
Definition esc:N:=3.
Definition C:N:=10.
Variable extra:option N->N.
Fixpoint fee (p:wordLang.prog a)(post:N):N:=
match p with
| wordLang.Seq l r=>fee l (fee r post)
| wordLang.If _ _ _ l r=>N.max (fee l post)(fee r post)
| wordLang.Loop _ b _=>N.max C post+1
| wordLang.Call None d _ _=>C+extra d-1
| wordLang.Call (Some (_,(_, (q,_)))) d _ h=>extra d-1+N.max C (N.max (fee q post)(match h with None=>C|Some (_, (t,_))=>esc+fee t post end))
| wordLang.Tick=>post-1
| wordLang.Raise _ => C+1-esc
| wordLang.ShareInst _ _ _=>post+1
| wordLang.Break _|wordLang.Continue _|wordLang.Return _ _=>C
| _=>post end.
Fixpoint loops (p:wordLang.prog a):N:=
match p with
| wordLang.Seq l r|wordLang.If _ _ _ l r=>N.max(loops l)(loops r)
| wordLang.Loop _ b _=>N.max (fee b C) (loops b)
| wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>N.max (loops q)(match h with None=>0|Some (_, (t,_))=>loops t end)
| _=>0 end.
Fixpoint supported (p:wordLang.prog a) : bool :=
match p with
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>supported q && match h with None=>true|Some (_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match primitive_price p with Some _=>true|None=>false end end.
End Segments.
Definition premium (d:option N):N:=match d with
| None=>4 | Some i=>if i=?304 then 4 else if (i=?165)||(i=?319) then 2 else
if (i=?300)||(i=?301)||(i=?303)||(i=?333)||(i=?599) then 3 else 1 end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t) in supported p && (fee premium p C <=? C+premium(Some(fst t))) && (loops premium p <=? C+1).

Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
End QbOf.

Module QbZQ.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Definition due (post:N) (r:option(wordSem.result a)):=match r with
| None=>post | Some(wordSem.Exception _ _)=>7
| Some(wordSem.Result _ _)|Some(wordSem.Break _)|Some(wordSem.Continue _)=>10
| _=>0 end.
Definition paid ac p s post:Prop:=
exists k,bounded_goal k ac (p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) ->
k+due post r+wordSem.clock u<=fee premium p post+wordSem.clock s.
Lemma seq_paid ac p q s post:
paid ac p s (fee premium q post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u post) ->
paid ac (wordLang.Seq p q) s post.
Proof.
intros (k & B & L) H.
destruct(wordSem.evaluate(p,s))as[[z|] u]eqn:E.
- exists (sequence_grade p s k (fun _=>0));split.
+ apply sequence_simulation;[exact B|intros ? X;congruence].
+ specialize(L _ _ eq_refl);unfold sequence_grade;rewrite E;cbn [fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as <- <-.
cbn [fee];destruct z;cbn [due]in *;lia.
- destruct(H _ eq_refl)as(j & D & J).
exists (sequence_grade p s k (fun _=>j));split.
+ apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as <-;exact D].
+ specialize(L _ _ eq_refl);unfold sequence_grade;rewrite E;cbn [fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn [fee due] in *;lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s post -> paid ac q s post -> paid ac (wordLang.If cmp reg ri p q) s post.
Proof.
intros (k & B & L)(j & D & J).
exists(branch_grade cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold branch_grade;rewrite wordSem.evaluate_eqn in R;cbn [wordSem.evaluate_body]in R;cbn [fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as <- _;cbn[due];lia].
- specialize(L _ _ R);lia.
- specialize(J _ _ R);lia.
Qed.
End Credit.
End QbZQ.

Module QdKd.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Import QbZQ.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma call_path_credit post ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match call_follow ret h r u with
| None=>v=u /\ due post z<=due C r
| Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct (wordSem.get_vars args s) as [xs|]; [|discriminate C0].
destruct (wordSem.bad_dest_args dest args); [injection parent as <- _; contradiction|].
destruct (wordSem.find_code _ _ _ _) as [[ys [q ss]]|]; [|discriminate C0].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|]; [|discriminate C0].
injection C0 as <- <-. rewrite (proj2 (N.eqb_neq _ _) nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as [[loc vals|loc val| | | | | |]|]; cbn [call_follow]; try (injection parent as <- <-; first [contradiction|split;reflexivity]).
+ destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.pop_env u) as [y|]; [|injection parent as <- _; contradiction].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
+ destruct h as [[hv [handler [lab1 lab2]]]|]; [|injection parent as <- <-; split;reflexivity].
destruct (negb _); [injection parent as <- _; contradiction|].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
- injection C0 as <- <-. destruct (bool_decide _); [|injection parent as <- _; contradiction].
rewrite (proj2 (N.eqb_neq _ _) nz),body in parent.
destruct r as [[| | | | | | |]|];injection parent as <- <-;try contradiction;split;reflexivity.
Qed.

Lemma miss ret dest args h s z v post:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->due post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct (wordSem.get_vars args s);[|injection R as <- _;reflexivity].
destruct (wordSem.bad_dest_args dest args);[injection R as <- _;reflexivity|].
destruct (wordSem.find_code _ _ _)as[[ys [q ss]]|];[|injection R as <- _;reflexivity].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool;[injection R as <- _;reflexivity|].
destruct(wordSem.cut_envs live (wordSem.locals s));[|injection R as <- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;reflexivity|discriminate].
- destruct(bool_decide _);[|injection R as <- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;reflexivity|discriminate].
Qed.
End Credit.
End QdKd.

Module Qc5M.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Import QbZQ.
Import QdKd.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma cont_fee post ret dest args h r u q y :
call_follow ret h r u=Some(q,y) ->
premium dest+fee premium q post+C<=fee premium(wordLang.Call ret dest args h) post+1+due C r.
Proof.
unfold call_follow. destruct ret as [[vs [live [k labels]]]|],r as [[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros [= <- _];cbn[fee due];unfold C;lia.
- destruct h as[[v [p lab]]|];[|discriminate];intros [= <- _];cbn[fee due];unfold C,esc;lia.
Qed.
Lemma paid_call ac ret dest args h s post:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
paid ac p x C /\ fee premium p C<=C+premium dest) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->call_follow ret h r u=Some(q,y) ->paid ac q y post) ->
paid ac (wordLang.Call ret dest args h) s post.
Proof.
intros Body Next.
assert(Off:(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->
paid ac (wordLang.Call ret dest args h) s post).
{ intro A;exists (0+0);split.
- apply call_components;destruct A;intros;congruence.
- intros z v D;rewrite(miss _ _ _ _ _ _ _ _ D A);pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));lia. }
destruct(N.eq_dec(wordSem.clock s)0)as[Z|NZ];[apply Off;auto|].
destruct(call_child ret dest args h s)as[[p x]|]eqn:X;[|apply Off;auto].
destruct(Body _ _ eq_refl NZ)as((k & K & L) & Fee).
pose proof(proj1(proj2(child_fields _ _ _ _ _ _ _ X)))as T.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U; specialize(L _ _ eq_refl).
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[Bad|Ok].
{ exists 0;split.
- intros ? ? ? ? ? ? ? ? ? ? ? ? [run [good _]];congruence.
- intros ? ? E;rewrite D in E;injection E as <- <-;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));subst z;cbn[due];lia. }
pose proof(call_path_credit post _ _ _ _ _ _ _ _ _ _ _ X NZ U D Ok)as Path.
destruct(call_follow ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ eq_refl NZ U Y)as(j & J & B).
exists(k+j);split.
+ apply call_components.
* intros a1 a2 A _;rewrite X in A;injection A as <- <-;exact K.
* intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as <- <-;rewrite U in E;injection E as <- <-;rewrite Y in F0;injection F0 as <- <-;exact J.
+ intros ? ? E;rewrite D in E;injection E as <- <-.
specialize(B _ _ Path);pose proof(proj2(follow_fields _ _ _ _ _ _ Y)).
pose proof(cont_fee post ret dest args h r u q y Y);lia.
- exists(k+0);split.
+ apply call_components.
* intros a1 a2 A _;rewrite X in A;injection A as <- <-;exact K.
* intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as <- <-;rewrite U in E;injection E as <- <-;congruence.
+ intros ? ? E;rewrite D in E;injection E as <- <-;destruct Path as[-> Le].
destruct ret as[[vs [live [pr labels]]]|];cbn[fee];lia.
Qed.
End Credit.
End Qc5M.

Module Qc5N.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Import QbZQ.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma basic_paid ac p b s post:primitive_price p=Some b ->paid ac p s post.
Proof.
intros P;destruct p;try discriminate P;
first [exists 0;split;[apply tick_free|]
|exists b;split;[apply primitive_simulation;exact P|]];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as <-;cbn [fee];unfold C,esc;wev E.
all: repeat match type of E with
| context [if ?d then _ else _]=>destruct d eqn:?
| context [match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as <- _;cbn[due];lia].
all:try solve[injection E as <- <-;cbn[due];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as <- <-;cbn[due];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
| context [if ?d then _ else _]=>destruct d eqn:?
| context [match ?v with _=>_ end]=>destruct v eqn:?
| context [wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
| context [wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
| context [wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
| context [wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as <- _;cbn[due];lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due];lia.
Qed.
End Credit.
End Qc5N.

Module Qc5O.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Import QbZQ.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma loop_paid ac names p en s post:
fee premium p C<=11 ->
(forall x,wordSem.cut_state (names,LN) s=Some x ->paid ac p x C) ->
(forall x r u,wordSem.cut_state (names,LN) s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac (wordLang.Loop names p en) (wordSem.dec_clock u) post) ->
paid ac (wordLang.Loop names p en) s post.
Proof.
intros P B H.
destruct(wordSem.cut_state (names,LN) s)as[x|]eqn:X.
2:{ exists(loop_step_grade names p s (fun _=>0)(fun _=>0));split.
- apply loop_step;intros;congruence.
- unfold loop_step_grade;rewrite X;intros r t R;rewrite wev_loop,X in R;injection R as <- <-;cbn[due fee];ws_fields;lia. }
destruct(B x eq_refl)as(k & K & L).
pose proof(proj1(wcut_state_fields _ _ _ X))as Clock.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U.
specialize(L _ _ eq_refl).
assert(A:exists j,(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
bounded_goal j ac (wordLang.Loop names p en,wordSem.dec_clock u) /\
forall z v,wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u)=(z,v) ->
j+due post z+wordSem.clock v<=fee premium(wordLang.Loop names p en) post+wordSem.clock(wordSem.dec_clock u))).
{ destruct(wordSem.cont_loop r)eqn:R;[|exists 0;congruence].
destruct(N.eq_dec (wordSem.clock u)0)as[Z|NZ];[exists 0;intros;contradiction|].
destruct(H x r u eq_refl U R NZ)as(j & J);exists j;intros;exact J. }
destruct A as(j & J).
exists(loop_step_grade names p s (fun _=>k)(fun _=>j));split.
- apply loop_step.
+ intros y Y;rewrite X in Y;injection Y as <-;exact K.
+ intros y q v Y V R Z;rewrite X in Y;injection Y as <-;rewrite U in V;injection V as <- <-;exact(proj1(J R Z)).
- unfold loop_step_grade;rewrite X,U;intros z v V;rewrite wev_loop,X,U in V.
cbn[fee];unfold C in *.
destruct(wordSem.cont_loop r)eqn:R.
+ assert(Q:due 10 r=10)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
destruct(wordSem.clock u=?0)eqn:Z.
* injection V as <- <-;cbn[due];unfold wordSem.flush_state;ws_fields;lia.
* apply N.eqb_neq in Z;pose proof(proj2(J eq_refl Z) _ _ V)as M;cbn[fee]in M;unfold C,wordSem.dec_clock in M;ws_fields;lia.
+ destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
* apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W.
-- pose proof(proj1(wcut_state_fields _ _ _ W));injection V as <- <-;cbn[due]in *;lia.
-- injection V as <- <-;cbn[due]in *;ws_fields;lia.
* destruct r as[[| | | | | | |]|];try discriminate;injection V as <- <-;cbn[due]in *;lia.
Qed.
End Credit.
End Qc5O.

Module QcIq.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Import QbZQ.
Import Qc5M Qc5N Qc5O.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Definition valid (code:num_map(N*wordLang.prog a)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true /\ fee premium q C<=C+premium(Some i) /\ loops premium q<=11.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported primitive_price]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o as [[vs [live [ret labels]]]|],o1 as [[v [handler [l1 l2]]]|];try discriminate.
all:try apply Bool.andb_true_iff in B as [L R];repeat split;try discriminate;first[apply IH;assumption|exact Logic.I].
- apply Bool.andb_true_iff in B as [L R];split;apply IH;assumption.
- apply Bool.andb_true_iff in B as [L R];split;apply IH;assumption.
- apply IH;exact B.
Qed.
Lemma stable p s r u:valid(wordSem.code s) ->supported p=true ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros tab P Run;symmetry;eapply no_install_evaluate_const_code;split;[exact Run|].
split;[apply support_no_install;exact P|].
intros i n q L;apply support_no_install;exact(proj1(tab i n q L)).
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state; destruct (wordSem.cut_env _ _); [|discriminate]; intros E; injection E as <-; reflexivity. Qed.
Lemma child_credit ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
exists idx n, lookup idx (wordSem.code s)=Some(n,p) /\ premium (Some idx)<=premium dest.
Proof.
intros C. destruct (child_fields _ _ _ _ _ _ _ C) as (_ & _ & i & n & L).
destruct dest as [d|].
- unfold call_child in C. destruct (wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct (lookup d (wordSem.code s)) as [[m q]|] eqn:E; [|discriminate].
destruct (LENGTH _ =? m); [|discriminate].
destruct ret as [[vs [live rest]]|]; cbn in C.
+ destruct (wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m; split; [exact E|lia].
+ injection C as <- _. exists d,m; split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. repeat match goal with |-context[if ?test then _ else _]=>destruct test end;lia.
Qed.


Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->loops premium(wordLang.Call ret dest args h)<=11 ->
call_follow ret h r u=Some(q,y) ->supported q=true /\ loops premium q<=11.
Proof.
destruct ret as [[vs [live [p labels]]]|],h as[[v [handler lab]]|],r as[[| | | | | | |]|];
cbn[call_follow supported loops];try solve[intros;discriminate].
all:repeat match goal with |-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u) end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];injection E as <- _;split;first[assumption|lia].
Qed.
End Credit.
End QcIq.

Module Qb6Z.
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
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import QbOf.
Import QbZQ.
Import Qc5M Qc5N Qc5O.
Import QcIq.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Theorem word_credit ac cap:forall p s post,
wordSem.clock s<=cap -> valid(wordSem.code s) ->supported p=true ->loops premium p<=11 ->paid ac p s post.
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st post Lim Tab Supp Loop;
try solve[eapply basic_paid;reflexivity|discriminate Supp].
- apply paid_call.
+ intros q x Call NZ;destruct(child_fields _ _ _ _ _ _ _ Call)as(E & T & _).
destruct(child_credit _ _ _ _ _ _ _ Call)as(i & n & Look & Le).
destruct(Tab _ _ _ Look)as(Q & Price & Cy).
split;[apply(lower (wordSem.clock x));try lia;try assumption;now rewrite E|lia].
+ intros b x r u q y Call NZ Run Follow.
destruct(child_fields _ _ _ _ _ _ _ Call)as(E & T & i & n & Look).
destruct(continuation _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(follow_fields _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(lower (wordSem.clock y));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U (proj1(Tab _ _ _ Look)) Run).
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
apply(lower (wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(valid(wordSem.code u));now rewrite(stable _ _ _ _ T Supp E).
Qed.
End Credit.

Theorem optimized_valid:valid(fromAList WordPipeline.optimized).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff,!N.leb_le in H;unfold C in *;change (10+1) with 11 in H;tauto.
Qed.
End Qb6Z.

Module QbZR.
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
Import Qb6Z QcIq QbOf QbZQ.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
valid(wordSem.code s) -> premium (Some start)=1 ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=wordSem.clock s+10 /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero (Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct (word_credit ac (wordSem.clock s) (wordLang.Call None (Some start) [0] None) s 10 (N.le_refl _) price eq_refl (N.le_0_l _)) as (b & B & L).
specialize (L _ _ Hev). cbn [fee] in L. rewrite zero in L. unfold C in L.
assert (Bound:b<=wordSem.clock s+10) by lia.
destruct (B k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
(LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck, t1, res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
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
End QbZR.

Module QcrQ.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import QaZ9.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped (x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb (bill (fst x)) O end.
Lemma map_meter (f:N*prog a -> N*prog a) ds:
(forall x,shaped x=true -> meter(f x)=f(meter x)) ->
forallb shaped ds=true -> map meter (map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as [|x ds IH];[reflexivity|].
cbn [map forallb];rewrite Bool.andb_true_iff;intros (X & Y);now rewrite C,IH.
Qed.
Lemma on_body (f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks (bill i)p))) ->
forall x,shaped x=true -> meter(f x)=f(meter x).
Proof.
intros I C [i p] H.
destruct (bill i) eqn:B.
- pose proof (I i p) as E. destruct (f (i,p)) as [j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f (p:prog a) n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter (stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter (stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k (p:prog a) n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter (map(stack_remove.prog_comp j off k) ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next (p:prog a) n k:stack_alloc.next_lab(ticks n p) k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k (p:prog a) n:
stack_alloc.comp i k (ticks n p)=let '(q,l):=stack_alloc.comp i k p in (ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter (map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End QcrQ.

Module Qb60.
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

Definition receives (d:N):bool:=List.existsb (N.eqb d) [128;256;306;308;146;661;714;786].
Section Growth.
Context {a:N} (sizes:spt N).
Definition edge_ok (bonus:bool) (x y:prog a):bool:=
match dest_case x y with
|None=>true
|Some(k,d)=>match lookup d sizes with
|None=>false
|Some l=>(l<=?k)||(bonus && receives d)
end end.
Fixpoint legal (bonus:bool) (p:prog a):bool:=
match p with
|Seq x y=>edge_ok bonus x y && (legal bonus x && legal bonus y)
|If _ _ _ l r=>legal bonus l && legal bonus r
|Loop b=>legal bonus b
|Call (Some(q,_)) _ h=>legal bonus q && match h with Some(t,_)=>legal bonus t|None=>true end
|Install _ _ _ _ _=>false
| _=>true end.
Definition checked_func (d:N)(p:prog a):bool:=
(match p with Seq(StackAlloc n) _=>match lookup d sizes with Some k=>n=?k|None=>false end|_=>true end)
&& legal true p && (if receives d then legal false p else true).
Context {c F:Type}.
Definition valid (s:state a c F):Prop:=
(forall d p,lookup d (code s)=Some p ->checked_func d p=true) /\
(forall i,fst(snd(compile_oracle s i))=[]).
Lemma valid_run p (s:state a c F) r t:evaluate(p,s)=(r,t) -> valid s ->valid t.
Proof.
intros E (V & O);destruct(evaluate_code_bitmaps p s r t E)as(k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (V n q L)|].
apply in_map_iff in M as(x & <- & Hx);apply In_GENLIST_iff in Hx as(i & Hi & ->).
rewrite sptree.lookup_fromAList in L;apply ALOOKUP_In in L.
change (List.In (n,q) (fst(snd(compile_oracle s i)))) in L;rewrite O in L;contradiction.
- intros i;rewrite Eo;apply O.
Qed.
Lemma known_func (s:state a c F) d p:valid s -> lookup d (code s)=Some p ->legal true p=true.
Proof. intros(V & _) E;specialize(V _ _ E);unfold checked_func in V;rewrite !Bool.andb_true_iff in V;tauto. Qed.
Lemma known_call (s:state a c F) d p:valid s -> find_code d (regs s)(code s)=Some p ->legal true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(known_func s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(known_func s _ _ V)|discriminate].
Qed.
End Growth.
End Qb60.

Module QaUd.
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

Import QaZ9 QcrQ Qb60.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb (fun t=>checked_func idx (fst t) (snd t)) ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a)) t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t (p:prog a)n:comp t (ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter (stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body (fun '(n,b)=>(n,comp_top (collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite <-RawCalls.rawCalls_eq; symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End QaUd.

Module QbgO.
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



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import QcgH QcgI QcgJ.


Import QaGG QaZ9 QcrQ QaUd QbTW.

Definition allocated:=List.map meter StackAllocation.allocated.
Definition measured_removed:=List.map meter StackRemoval.removed.
Lemma approved_raw : List.forallb shaped RawCalls.rawCalls=true.
Proof. vm_compute;reflexivity. Qed.
Lemma approved_alloc : List.forallb shaped StackAllocation.allocated=true.
Proof. vm_compute;reflexivity. Qed.
Lemma approved_removed : List.forallb shaped StackRemoval.removed=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile (backend.data_conf baselineBackendConfig) raw=allocated.
Proof.
unfold raw,allocated;rewrite <-StackAllocation.allocated_eq.
unfold stack_alloc.compile;rewrite List.map_app,alloc_meter by exact approved_raw;reflexivity.
Qed.
Lemma removed_eq:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof.
unfold allocated,measured_removed;rewrite <-StackRemoval.removed_eq.
unfold stack_remove.compile;rewrite List.map_app,remove_meter by exact approved_alloc;reflexivity.
Qed.
Lemma renamed_eq:stack_names.compile guest_names measured_removed=metered.
Proof.
unfold measured_removed,metered;rewrite <-StackNames.renamed_eq,rename_meter by exact approved_removed;reflexivity.
Qed.
Lemma reachable_metered : removable_table 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F) oracle rename_oracle bm space fuel r u :
let removed := stack_namesProof.make_init guest_names (fromAList measured_removed) rename_oracle s in
let before := make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList allocated) removed in
discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList metered ->
compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None (inl bvl_to_bvi.InitGlobals_location) None,set_clock fuel before)=(r,u) -> r<>Some Error ->
exists v,evaluate(Call None (inl 0) None,set_clock (fuel+1) s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct (remove_init_run 6 guest_gen guest_heap_limit bm space guest_frame_reg bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac) allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate) empty run ok)
as (v & exec & trace).
rewrite <-renamed_eq in code_ok.
destruct (names_entry guest_names measured_removed rename_oracle s 0 (fuel+1) r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec) as (w & named & events).
exists w; split; [exact named|now rewrite events].
Qed.
End QbgO.

Module QaRq.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiQ QaGF.



Import FrontendWords.
Import QaPC QbgS.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa0a Qbn9.



Import QbqW QbqX.

Import stackSem.
Import Qbuh Qbui Qboa ExactAllocation.

Import Qbxu QaGG Qbxv AllocationInit Qbxw.



Import QaM2 QbBc.



Import Qa7U.
 
Import QbiR Qb6Z QbZR.

Import QaZ9 QaUd QbgO QbOf QcIq.
Import sptree.
Fixpoint wticks (n:nat)(p:wordLang.prog 64) :=
match n with Datatypes.O=>p|Datatypes.S m=>wordLang.Seq wordLang.Tick (wticks m p)end.
Definition wmeter (x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in (i,(k,wticks (bill i) p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.
Theorem measured_valid:valid(fromAList measured_words).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
assert(H:List.forallb word_ok measured_words=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff,!N.leb_le in H;unfold C in *;change (10+1) with 11 in H;tauto.
Qed.
Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f)) QaUd.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList QaUd.raw ->
(forall i, fst (snd (stackSem.compile_oracle s i))=[]) -> fixed_table s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L; apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with (x:=(idx,p)) in approved; [exact approved|exact L].
- intros i k p H; rewrite oracle in H; discriminate.
Qed.

Definition guest_raw_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList ds) co s.
End QaRq.

Module Qcgs.
Import Base.
Import list.

Import QaZ9 QaRq.

Open Scope N_scope.
Fixpoint lticks (k:nat)(p:loopLang.prog 64):=match k with
| O=>p | S j=>loopLang.Seq loopLang.Tick (lticks j p) end.
Definition lmeter (x:N*(list N*loopLang.prog 64)) :=
let '(i,(k,p)):=x in (i,(k,lticks (bill i) p)).
Definition measured_loops:=List.map lmeter FrontendLoops.loops.
Definition front_words:=List.map wmeter FrontendWords.words.
Lemma vars k p l:loopLang.acc_vars(lticks k p)l=loopLang.acc_vars p l.
Proof. induction k;auto. Qed.
Lemma comp_ticks k i args p:loop_to_word.comp_func i args(lticks k p)=
wticks k(loop_to_word.comp_func i args p).
Proof.
unfold loop_to_word.comp_func;rewrite vars.
induction k;[reflexivity|].
cbn [lticks wticks loop_to_word.comp]. rewrite <-IHk.
destruct(loop_to_word.comp _ _ _);reflexivity.
Qed.
Lemma front_eq:loop_to_word.compile measured_loops=front_words.
Proof.
unfold measured_loops,front_words;rewrite <-FrontendWords.words_eq.
generalize FrontendLoops.loops. induction l as [|[i [args p]] l IH];[reflexivity|].
unfold loop_to_word.compile,loop_to_word.compile_prog in *.
cbn [List.map lmeter wmeter MAP];rewrite comp_ticks,IH;reflexivity.
Qed.
End Qcgs.

Module QcrR.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QcIp.
Import Qcgs.


Definition charged_guest:=List.map (fun '(f,(ns,p))=>(f,(ns,cticks (entry_fee f)p))) FrontendCrep.crep.
Definition charged_loops:=crep_to_loop.compile_prog (ISA riscv_config) charged_guest.
Lemma charged_front:loop_to_word.compile charged_loops=front_words.
Proof. vm_compute;reflexivity. Qed.
End QcrR.

Module Qc5P.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QcIp.
Import Qcgs.


Import QcrR.
Lemma charged_code:code_rel2 guest_loop_context (alist_to_fmap charged_guest) (fromAList charged_loops).
Proof.
assert(F:make_funcs FrontendCrep.crep=make_funcs charged_guest).
{ unfold make_funcs,charged_guest;generalize FrontendCrep.crep;intro l.
rewrite !LENGTH_length,length_map.
set(ch:=fun x:funname*(list N*crepLang.prog 64)=>let '(f,(ns,p)):=x in (f,(ns,cticks (entry_fee f)p))).
assert (N:MAP FST (List.map ch l)=MAP FST l)by(subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn [MAP List.map FST];f_equal;assumption]).
assert (L:MAP (fun x=>LENGTH(FST(SND x))) (List.map ch l)=MAP (fun x=>LENGTH(FST(SND x))) l)by(clear N;subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn [MAP List.map FST SND];f_equal;assumption]).
rewrite N,L;reflexivity. }
unfold guest_loop_context;rewrite F.
apply (mk_ctxt_code_imp_code_rel2 _ _ (strlit "main") (match ALOOKUP charged_guest (strlit "main") with Some (_,p)=>p|_=>crepLang.Skip end)).
split; vm_compute; reflexivity.
Qed.
End Qc5P.

Module Qc5Q.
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

 
Import QbJG QbJH Qa6a QcW2.
Section Entry.
Context {a : N} {B C Ffi : Type}.
Theorem weighted_aligned_entry (cost:work a->N) : forall (mc_conf : machine_config a B C) (code : list (sec a))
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
forall extra,filter_skip extra=filter_skip code -> forall ticks out u,
let original := make_init mc_conf ffi t m dm sdm ms extra (lab_to_target.compile asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace coracle in
labSem.evaluate (labSem.set_clock ticks (align_dm (align_sdm original)))=(Halt out,u) ->
exists layout labs,
remove_labels (init_clock c) asm_conf 0 LN (TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered := make_init mc_conf ffi t m dm sdm ms (filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace ((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle) in
state_rel (mc_conf,(layout,(labs,get_pc mc_conf.(target) ms))) filtered t ms /\ oracle_tie mc_conf ms filtered /\
exists v,labSem.evaluate (labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u /\
lab_weight cost (labSem.set_clock ticks filtered)<=lab_weight cost (labSem.set_clock ticks (align_dm (align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre extra Erased ticks out u orig run.
destruct (priced_lab_entry mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)
as (layout & labs & check & machine & tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof (proj1 (proj1 pre)) as dim. pose proof run as whole.
change (labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u)) in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct (labSem.evaluate (labSem.set_clock ticks orig)) as [r v] eqn:E.
injection run as -> <-.
change (labSem.ffi (align_dm (align_sdm v))) with (labSem.ffi v).
match goal with |- exists w,labSem.evaluate (labSem.set_clock ticks ?f)=_ /\ _ =>
assert (Rel:lab_filterProof.state_rel f orig) end.
{ split;[exists (compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro; try reflexivity. all: cbn [orig make_init labSem.pc];rewrite ?lab_filterProof.adjust_pc_0, ?Erased; try reflexivity;rewrite <-Erased;reflexivity. }
destruct (filtered_halt_within _ _ _ _ _ Rel E) as (w & halt & trace). exists w. split;[exact halt|]. split;[exact trace|].
change (labSem.set_clock ticks (align_dm (align_sdm orig))) with (align_dm (align_sdm (labSem.set_clock ticks orig))).
rewrite (lab_weight_align cost (labSem.set_clock ticks orig) dim).
exact (filtered_weight cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.

End Entry.
End Qc5Q.

Module QcIr.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaZ9.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked : labels_ok measured_sections.
Proof. split; vm_compute; reflexivity. Qed.
Lemma guest_calling_convention :
EVERY (fun p => call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute; reflexivity. Qed.
Lemma guest_entry_pc : loc_to_pc 0 0 measured_sections = Some 0.
Proof. vm_compute; reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F) co save regs0 :
labSem.code s=measured_sections ->
ptr_reg s=10 -> len_reg s=11 -> ptr2_reg s=12 -> len2_reg s=13 -> link_reg s=1 ->
~failed s -> (forall i, FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in (cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save -> io_regs s n i k=None) ->
(forall k n,k IN save -> cc_regs s n k=None) ->
(forall x,x IN mem_domain s -> w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s -> w2n x MOD 8=0) ->
state_rel (make_init (fromAList metered) co regs0 save s) s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H; rewrite lookup_fromAList in H. split.
+ rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map, Forall_forall in A. exact (A _ (ALOOKUP_In _ _ _ H)).
+ rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with |- _ /\ _ => split end;try assumption;try (rewrite link,len;discriminate); try (rewrite link,ptr;discriminate);
try (rewrite link,len2;discriminate);try (rewrite link,ptr2;discriminate).
+ intros i. destruct (co i) as [cfg [ps bs]] eqn:E. specialize (empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+ rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+ rewrite cod;exact (proj1 (labels_ok_imp _ guest_labels_checked)).
+ unfold good_dimindex;vm_compute;auto.
Qed.
End QcIr.

Module QbJs.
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

 
Import QbJG QbJH.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbJF.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaI8 QaNM Qa9N Qb7w Qo0.
Import LabPrice Qbq1 QbE7 Qb7v QbJE QaOI.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QbpQ Qa6a QbRC QcCt Qc5Q QcIr QaZ9.
Definition guest_lab_start input ms :=
align_dm (align_sdm (make_init (machineConfig baselineSubmission) (sourceFfi input) bootstrapEndpoint
(packedWordMemory installedMemory) baselineDataDomain submissionSharedDomain ms measured_sections (lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w (LENGTH nativeCode))%w 3788 (fun _=>(guest_target_config,[])))).

Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite <- Sections.sections_eq. exact erased. Qed.


 
Theorem weighted_run_halts cost input ms ticks out u : guest_covered cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks (guest_lab_start input ms))=(Halt out,u) ->
native_halts input ms (lab_weight cost (labSem.set_clock ticks (guest_lab_start input ms))).
Proof.
intros checked R run.
set (mc:=machineConfig baselineSubmission).
pose proof (baseline_pan_installed ms R) as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as (ast & mem & ptr & dm & sdm & Hp & Hgis & Hshared & A2 & A4 & Ab & le & room & disj & B0 & B1 & B2 & B3 & B4 & bits & names & meta).
destruct (meta baselineFirst baseline_mmio_min_index) as (map_ok & mmio & size).
destruct target_config_binding as (_ & F & Sh).
assert (pos:lab_to_target.pos guest_target_config=LENGTH nativeCode).
{ pose proof (backendProof.compile_lab_LENGTH ac baseline_lab_config (filter_skip Sections.sections) nativeCode guest_target_config guest_lab_compilation) as P.
change (lab_to_target.pos baseline_lab_config) with 0 in P. rewrite N.add_0_r in P;exact P. }
assert (oracle:init_defs.compiler_oracle_ok (fun _=>(guest_target_config,[])) (labels guest_target_config) (LENGTH nativeCode) ac (targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact (conj eq_refl (conj pos F)). }
destruct (weighted_aligned_entry cost mc Sections.sections (fun _=>(guest_target_config,[]))
baseline_lab_config guest_target_config ac nativeCode ms 3788 bootstrapEndpoint (packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst (sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact guest_native_code_good|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact guest_lab_compilation|];split;[exact F|];
split;[exact (baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact guest_no_install|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
measured_sections filtered_same ticks out u run) as (layout & labs & check & machine & tie & v & halt & trace & light).
match type of machine with state_rel (_,(_,(_,?pc))) ?s ?a _ => set (st:=s) in *; set (p:=pc) in *; set (aa:=a) in * end.
pose proof (check_layout_covers cost _ _ (sr_code_similar (proj1 (state_rel_iff _ _ _ _ _ _ _) machine))
(guest_covered_layout cost layout labs checked check)) as covered.
destruct (weighted_layout_bound cost p layout labs _ covered (labSem.set_clock ticks st) (Halt out) v eq_refl halt
ltac:(discriminate) mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine)) as (steps & ms' & B & done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End QbJs.

Module Qb61.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaZ9 QcIr QbJs.
Local Opaque metered measured_sections.
Definition named_start input ms :=
stack_to_labProof.make_init (fromAList metered) stack_oracle (MAP (stack_names.find_name guest_names) [2;3;4]) guest_saved (guest_lab_start input ms).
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
End Qb61.

Module Qc5R.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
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
Import QaWc QbJs.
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
End Qc5R.

Module QbgP.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QaZ9 QbJs Qb61 QaUd QaRq QbgO.
Local Opaque metered ds measured_removed allocated.
Lemma checked_guest_stack : stack_to_labProof.good_code guest_frame_reg ds.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList measured_removed) stack_oracle (named_start input ms).
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle allocated (removed_start input ms).
Proof.
pose proof (stack_to_labProof.initialization_discharge guest_names (backend.data_conf baselineBackendConfig) false (asm.addr_offset ac)
guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location ds stack_oracle
(fromAList metered) stack_oracle guest_saved (guest_lab_start input ms) checked_guest_stack) as D.
assert (saved : EVERY (fun r=>@bool_decide (stack_names.find_name guest_names (r+guest_frame_reg-2) IN guest_saved) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as [<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize (D ltac:(intros;repeat split;reflexivity) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) riscv_names_bijective saved).
rewrite QaUd.raw_eq,QbgO.allocated_eq in D.
unfold removed_start,named_start. rewrite <-QbgO.removed_eq. exact D.
Qed.

Import Qc5R.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact (guest_memory_setup input ms R)].
Qed.

Definition allocated_start input ms :=
stack_removeProof.make_init_any guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms := guest_raw_input stack_oracle (allocated_start input ms).
Definition word_oracle (_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) :=
((LENGTH bitmaps,guest_target_config),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.full_make_init (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit
guest_frame_reg (asm.addr_offset ac) bitmaps ds (guest_lab_start input ms) guest_saved 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold guest_data_conf. rewrite QaUd.raw_eq,QbgO.allocated_eq.
change (stack_to_lab.jump (backend.stack_conf baselineBackendConfig)) with false.
fold guest_gen.
fold guest_heap_limit guest_frame_reg.

assert (cd:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated=measured_removed) by exact QbgO.removed_eq.
rewrite cd.
fold guest_names. rewrite QbgO.renamed_eq.

change (stack_removeProof.make_init_opt guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList allocated) (removed_start input ms)=Some v) in opt.
match goal with |- (stack_allocProof.make_init _ _ _ (stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _ (stack_namesProof.make_init _ _ ?o2 (stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) = _ =>
change o1 with stack_oracle; change o2 with stack_oracle; change o3 with stack_oracle;
assert (E:rs=MAP (stack_names.find_name guest_names) [2;3;4]) by (vm_compute;reflexivity); try rewrite E
end.
fold (named_start input ms). fold (removed_start input ms).

refine (f_equal (fun x => (compiled_stack_start input ms,x)) _). change (stack_removeProof.make_init_opt guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac) guest_frame_reg (fromAList allocated) (removed_start input ms)=Some (allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
comp_semantics.init_state_ok ac CompilerConfig.regs (compiled_stack_start input ms) word_oracle.
Proof.
intro R. eapply (stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps (List.tl bitmaps) word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact (concrete_full_init input ms R)].
Qed.
End QbgP.

Module QcrS.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbJs Qb61 QbgP.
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
End QcrS.

Module QcIs.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.



Import QaZ9 QaRq QaUd.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY (fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions (reg_count ac-(5+LENGTH (avoid_regs ac))) prg) measured_words.
Proof. vm_compute;reflexivity. Qed.
End QcIs.

Module Qb62.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import QaUd QaRq QbgP QcIs.
Definition compiled_word_start input ms :=
comp_semantics.make_init ac CompilerConfig.regs (compiled_stack_start input ms) (fromAList measured_words) word_oracle.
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
Local Opaque allocated_start.
Lemma raw_input_code {c F} co (s:stackSem.state 64 c F) :
stackSem.code (guest_raw_input co s)=fromAList ds.
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0 (compiled_word_start input ms) (compiled_stack_start input ms) [] 0.
Proof.
unfold compiled_word_start. apply compiled_initial_relation.
rewrite stack_result_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact (initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite (installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert (E:fst Stack.stackResult=Artifacts.bitmaps) by (vm_compute;reflexivity).
change (isPREFIX (fst Stack.stackResult) Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End Qb62.

Module Qc5S.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ QbJs Qb61 QbgP QcrS.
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
assert (CR:stack_removeProof.code_rel false (addr_offset ac) guest_frame_reg (fromAList QbgO.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert (Err:lookup stack_remove.stack_err_lab (stackSem.code s2)=Some (stack_remove.halt_inst (n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof (stack_removeProof.init_code_thm guest_gen guest_heap_limit guest_frame_reg bitmaps 0 s2 false (addr_offset ac) (fromAList QbgO.allocated) stack_oracle (conj Pre (conj CR (conj HCo (conj HOrc (conj Err HMaxHeap)))))) as Facts.
fold s2 in Facts,opt.
destruct (stackSem.evaluate (stack_remove.init_code guest_gen guest_heap_limit guest_frame_reg,s2)) as [[res|] t] eqn:E;[contradiction|].
destruct Facts as ((w2 & w3 & w4 & R2 & A2 & O2 & R4 & A4 & L24 & O4 & O3 & R3) & Rel & F & Init & Md & Sh & Mem).
assert (ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn [THE wordSem.theWord] in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert (bound:=O3 ltac:(repeat split;vm_compute;reflexivity || discriminate)).
set (red:=stack_removeProof.init_reduce guest_gen false (addr_offset ac) guest_frame_reg (fromAList QbgO.allocated) bitmaps 0 stack_oracle t).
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
End Qc5S.

Module QdKe.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qcgs QaUd QaRq QbJs QbgP QcrS Qb62 Qc5S.
Definition metered_initial input mem k target_mem :=
let s:=guest_loop_initial input mem k target_mem in
@loopSem.mk_state 64 HostMemory (loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s) k (fromAList measured_loops)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList measured_loops)(fromAList front_words).
Proof.
intros i args p L;split.
- rewrite <-front_eq;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY (fun f => ALL_DISTINCT (fst (snd f))) measured_loops) by (vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem (w : wordSem.state 64 c HostMemory) len :
let s:=metered_initial input mem (wordSem.clock w) (wordSem.memory w) in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP (wordSem.store w) stackLang.CurrHeap=Some (Word (loopSem.base_addr s)) ->
FLOOKUP (wordSem.store w) stackLang.HeapLength=Some (Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList front_words -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad; discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code (fromAList front_words) (compiled_word_start input ms).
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
(metered_initial input installed_pan_memory (wordSem.clock w) (wordSem.memory w)) w.
Proof.
intros w;apply (guest_word_state_rel _ _ _ (n2w 1944059904*bytes_in_word)%w).
all: pose proof (initial_fields stack_oracle (allocated_start input ms)) as (Md & Sd & Sm & St).
- change (stackSem.mdomain (guest_raw_input stack_oracle (allocated_start input ms))=crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
rewrite Md,(proj1 (proj2 (installed_heap input ms R)));apply installed_crep_domain.
- change (stackSem.sh_mdomain (guest_raw_input stack_oracle (allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1 (proj2 (proj2 (installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change (stackSem.be (compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps QaUd.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps QaUd.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End QdKe.

Module QcIt.
Import Base.
Import sptree alist.
Import list.
Import wordLang word_depth.

Import QaZ9 QaRq.

Open Scope N_scope.
Definition table:=spt(N*prog 64).
Definition charges (u v:table):Prop:=forall i,
lookup i v=option_map (fun '(n,p)=>(n,wticks (bill i)p)) (lookup i u).
Lemma loaded:charges(fromAList WordPipeline.optimized)(fromAList measured_words).
Proof.
unfold charges,measured_words;intro i;rewrite !lookup_fromAList.
generalize WordPipeline.optimized. induction l as [|[j [n p]] l IH];[reflexivity|].
cbn [List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma deleted u v d:charges u v -> charges(delete d u)(delete d v).
Proof. intros H i;rewrite !lookup_delete,H;destruct(decide _);reflexivity. Qed.
Lemma tick_graph u i ns m k p:call_graph u i ns m(wticks k p)=call_graph u i ns m p.
Proof.
destruct (@call_graph_eqns 64)as(A & _ & _ & _ & _ & _ & _ & L).
induction k;[reflexivity|].
cbn [wticks];rewrite A,IHk. specialize(L u i ns m Tick);cbn beta iota in L;rewrite L.
unfold mk_Branch;repeat destruct(decide _);congruence.
Qed.
Lemma charge_graph m (u v:table) i ns p:charges u v ->
call_graph v i ns m p=call_graph u i ns m p.
Proof.
destruct (@call_graph_eqns 64)as(A & B & C & D & E & F & G & L).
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
destruct ret as[[z [z1 [cont [j k]]]]|].
- assert(S:call_graph (delete d v)d[d]m b=call_graph (delete d u)d[d]m b).
{ refine(IH(size(delete d u)) _ _ _ _ _ _ eq_refl (deleted _ _ d H)).
rewrite X,size_delete;destruct(decide(lookup d u=None));[congruence|].
pose proof(lookup_size _ _ _ U);lia. }
destruct h as[[z2 [eh [j2 k2]]]|];cbn beta iota zeta in *;rewrite ?Bool.andb_false_r,tick_graph,S;repeat match goal with Eq:call_graph v _ _ _ _ = _ |- _ => rewrite Eq end;reflexivity.
- destruct(LENGTH ns <? m)eqn:K;[|reflexivity].
apply N.ltb_lt in K. assert(Lt:m-LENGTH(d::ns)<y). 2:{ rewrite tick_graph,(J _ Lt _ d b eq_refl);reflexivity. }
unfold LENGTH in *;cbn [length];lia.
Qed.

Lemma full_graph i: full_call_graph i (fromAList measured_words)=full_call_graph i(fromAList WordPipeline.optimized).
Proof.
assert(Q:size(fromAList measured_words)=size(fromAList WordPipeline.optimized))by(vm_compute;reflexivity).
unfold full_call_graph;rewrite Q,(loaded i).
destruct(lookup i(fromAList WordPipeline.optimized))as[[k p]|];[|reflexivity].
cbn [option_map];rewrite tick_graph, (charge_graph _ _ _ _ _ _ loaded);reflexivity.
Qed.
End QcIt.

Module Qb63.
 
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
(c -> list (N * (N * prog a)) -> option (list word8 * (list (word a) * c))).
Definition local_sim (len:N)(prog prog':wordLang.prog a) := forall st:state,
domain (locals st) = set (even_list len) -> gc_fun_const_ok (gc_fun st) ->
exists perm',
let '(res, rst) := evaluate (prog, set_permute perm' st) in
if bool_decide (res = SOME Error) then True else
let '(res', rcst) := evaluate (prog', st) in
res = res' /\ word_state_eq_rel rst rcst /\
match res with
| NONE => True
| SOME (Break _) => True
| SOME (Continue _) => True
| SOME _ => locals rst = locals rcst
end.

Definition code_rel (src dst:num_map(N*prog a)) :=
forall i n p,lookup i src=Some(n,p) ->
exists q,lookup i dst=Some(n,q) /\ local_sim n p q /\ no_install q /\ no_alloc q.
Lemma call_match (st : state) l o1 o' x args prog locsize :
code_rel (code st) l ->
find_code o1 (add_ret_loc o' x) (code st) (state_stack_size st) = SOME (args, (prog, locsize)) ->
exists q,local_sim (LENGTH args) prog q /\ (no_install q /\ no_alloc q) /\
find_code o1 (add_ret_loc o' x) l (state_stack_size st) = SOME (args, (q, locsize)).
Proof.
intros Hc Hf. destruct o1 as [p|]; unfold find_code in *.
- destruct (lookup p (code st)) as [[ar e]|] eqn:E; [|discriminate].
destruct (LENGTH (add_ret_loc o' x) =? ar) eqn:El; [|discriminate]. injection Hf as <- <- <-.
destruct (Hc _ _ _ E) as (q & Hl & Sim & K). apply N.eqb_eq in El.
exists q;split;[rewrite El;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El, N.eqb_refl. reflexivity.
- destruct (bool_decide (add_ret_loc o' x = [])) eqn:Eb; [discriminate|].
destruct (LAST (add_ret_loc o' x)) as [w|loc n] eqn:Ela; [discriminate|].
destruct (n =? 0); [|discriminate].
destruct (lookup loc (code st)) as [[ar e]|] eqn:E; [|discriminate].
destruct (LENGTH (add_ret_loc o' x) =? ar + 1) eqn:El; [|discriminate]. injection Hf as <- <- <-.
destruct (Hc _ _ _ E) as (q & Hl & Sim & K). apply N.eqb_eq in El.
assert (Hne : add_ret_loc o' x <> []) by (intros H; assert (Hb : bool_decide (add_ret_loc o' x = []) = true) by (apply bool_decide_spec, H); congruence).
assert (Hfl : LENGTH (FRONT (add_ret_loc o' x)) = ar) by (pose proof (LENGTH_FRONT_succ _ Hne); lia).
exists q;split;[rewrite Hfl;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El, N.eqb_refl. reflexivity.
Qed.
Local Definition nrel (cc : compile_fun) (rst rst1 : state) : Prop :=
code_rel (code rst) (code rst1) /\ domain (code rst) = domain (code rst1) /\
rst1 = tgo cc (code rst1) (compile_oracle rst) rst.

Lemma nrel_intro cc l (st s' : state) :
code s' = code st -> compile_oracle s' = compile_oracle st ->
code_rel (code st) l -> domain (code st) = domain l ->
nrel cc s' (tgo cc l (compile_oracle st) s').
Proof.
intros Hc Ho Hr Hd. unfold nrel. cbn [code tgo set_compile set_compile_oracle set_code].
rewrite Hc, Ho. auto.
Qed.

Lemma nrel_tc cc (s1 s2 : state) t k :
nrel cc s1 s2 -> nrel cc (set_termdep t (set_clock k s1)) (set_termdep t (set_clock k s2)).
Proof. intros (H1 & H2 & H3). split; [exact H1|split; [exact H2|]]. rewrite H3 at 1. reflexivity. Qed.

Lemma nrel_code cc (s1 s2 : state) : nrel cc s1 s2 -> s2 = tgo cc (code s2) (compile_oracle s1) s1.
Proof. intros (_ & _ & H). exact H. Qed.

Lemma nrel_f cc (s1 s2 : state) (f : state -> state) :
(forall s, code (f s) = code s) -> (forall s, compile_oracle (f s) = compile_oracle s) ->
(forall l' o' s, f (tgo cc l' o' s) = tgo cc l' o' (f s)) ->
nrel cc s1 s2 -> nrel cc (f s1) (f s2).
Proof.
intros Hc Ho Ht (H1 & H2 & H3). set (L := code s2) in *. rewrite H3, Ht. unfold nrel.
cbn [code tgo set_compile set_compile_oracle set_code]. rewrite Hc, Ho. auto.
Qed.

Lemma nrel_flush cc b (s1 s2 : state) : nrel cc s1 s2 -> nrel cc (flush_state b s1) (flush_state b s2).
Proof. apply nrel_f; [destruct b; reflexivity..|intros; apply tgo_flush_state]. Qed.
Lemma nrel_set_locals cc e (s1 s2 : state) : nrel cc s1 s2 -> nrel cc (set_locals e s1) (set_locals e s2).
Proof. apply nrel_f; [reflexivity..|intros; apply tgo_set_locals]. Qed.



Local Definition NI (st : state) (p : prog a) : Prop :=
no_install p /\ no_alloc p /\ no_install_code (code st) /\ no_alloc_code (code st).

Local Definition ni_goal (x : prog a * state) : Prop :=
forall l cc,
code_rel (code (snd x)) l -> domain (code (snd x)) = domain l ->
compile (snd x) = cc -> gc_fun_const_ok (gc_fun (snd x)) -> NI (snd x) (fst x) ->
exists perm',
let '(res, rst) := evaluate (fst x, set_permute perm' (snd x)) in
if bool_decide (res = SOME Error) then True else
let '(res1, rst1) := evaluate (fst x, tgo cc l (compile_oracle (snd x)) (snd x)) in
res1 = res /\ nrel cc rst rst1.

Ltac cs_const :=
unfold set_var, set_vars, unset_var, set_store, flush_state, dec_clock, set_fp_var in *;
cbn [code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer
set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];
first [ reflexivity
| match goal with
| E : inst _ _ = SOME _ |- _ => pose proof (inst_const_full _ _ _ E)
| E : mem_store _ _ _ = SOME _ |- _ => pose proof (mem_store_const _ _ _ _ E)
| E : jump_exc _ = SOME _ |- _ => pose proof (jump_exc_const _ _ _ E)
| E : alloc _ _ _ = _ |- _ => pose proof (alloc_code_gc_fun_const _ _ _ _ _ E)
| E : share_inst _ _ _ _ = _ |- _ => pose proof (share_inst_const _ _ _ _ _ _ E)
end; tauto ].

Ltac bd_simp :=
repeat match goal with
| |- context [@bool_decide (?u = ?v) ?d] =>
first [ replace (@bool_decide (u = v) d) with false
by (symmetry; apply Bool.not_true_iff_false; intros Hbd; apply bool_decide_spec in Hbd; discriminate)
| replace (@bool_decide (u = v) d) with true by (symmetry; apply bool_decide_spec; reflexivity) ]
end.

Ltac cs_loop :=
repeat first
[ progress bd_simp; cbn beta iota zeta
| match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with
| context [tgo] => fail
| context [evaluate] => fail
| context [match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E;
cbn [PAIR_MAP OPTION_MAP I] in *; autorewrite with tgo_db wdp
end
end ].

Ltac cs_cases :=
repeat match goal with
| E : ?X = ?v |- _ =>
lazymatch v with
| true => idtac | false => idtac | SOME _ => idtac | NONE => idtac
end;
lazymatch goal with |- context [X] => idtac end;
rewrite E; cbn beta iota zeta
end.

Ltac cs_go st stt Hsrc E1 F1 :=
rewrite (evaluate_eqn _ (set_permute _ st)), (evaluate_eqn _ (tgo _ _ _ st)); cbn [evaluate_body];
autorewrite with tgo_db wdp; cs_cases; autorewrite with tgo_db wdp;
rewrite !fix_clock_evaluate, Hsrc; fold stt; rewrite E1, ?F1;
autorewrite with tgo_db wdp; cs_cases; cbn beta iota zeta.

Ltac ni_fin :=
cbn beta iota zeta; bd_simp; cbn beta iota zeta;
first [ exact Logic.I
| match goal with |- (if ?b then True else _) => destruct b; [exact Logic.I|] end;
split; [reflexivity|]; apply nrel_intro; [cs_const|cs_const|assumption|assumption]
| split; [reflexivity|]; apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_simple st :=
exists (permute st); rewrite rm_perm;
rewrite (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)); cbn [evaluate_body];
autorewrite with tgo_db;
repeat match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with
| context [tgo] => fail
| context [match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E;
cbn [PAIR_MAP OPTION_MAP I] in *; autorewrite with tgo_db
end
end;
cbn [PAIR_MAP OPTION_MAP I];
first [ exact Logic.I
| split; [reflexivity|]; apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_err st :=
exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)); cbn [evaluate_body];
autorewrite with tgo_db; bd_simp; cs_cases; autorewrite with tgo_db; ni_fin.

Ltac ni_prog :=
first [ assumption
| match goal with H : no_install ?p /\ no_alloc ?p |- _ => first [exact (proj1 H) | exact (proj2 H)] end
| match goal with H : NI _ _ |- _ =>
let Hi := fresh in let Ha := fresh in destruct H as (Hi & Ha & _);
unfold no_install, no_alloc in *; cbn [not_created_subprogs] in Hi, Ha; tauto end ].

Ltac ni_code :=
cbn [code set_var set_vars set_locals set_permute set_termdep set_clock dec_clock call_env set_stack_max
set_locals_size];
repeat (match goal with H : code ?X = code ?Y |- context [code ?X] => progress rewrite H end);
match goal with H : NI _ _ |- _ => first [ exact (proj1 (proj2 (proj2 H))) | exact (proj2 (proj2 (proj2 H))) ] end.

Ltac ni_tac :=
cbn [fst snd]; unfold NI; split; [ni_prog|split; [ni_prog|split; ni_code]].

Theorem ni_main : forall x, ni_goal x.
Proof.
intros x; induction x as [[p st] IH] using (well_founded_induction eval_lt_wf).
unfold ni_goal. intros l cc Hcr Hdom Hcomp Hgc Hni. cbn [fst snd] in *.
destruct p.
all: try (ni_simple st; fail).
 
- destruct (termdep st =? 0) eqn:Et.
{ exists (permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Et. cbn. exact Logic.I. }
set (st' := set_termdep (termdep st - 1) (set_clock (MustTerminate_limit a) st)).
assert (Hlt : eval_lt (p, st') (MustTerminate p, st))
by (unfold eval_lt, st'; cbn; apply N.eqb_neq in Et; left; lia).
destruct (IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm H]. cbn [fst snd] in H.
exists perm. rewrite (evaluate_eqn _ (set_permute perm st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
autorewrite with tgo_db. cbn [termdep set_permute]. rewrite Et.
change (set_termdep (termdep st - 1) (set_clock (MustTerminate_limit a) (set_permute perm st)))
with (set_permute perm st').
change (tgo cc l ((compile_oracle st)) (set_termdep (termdep st - 1) (set_clock (MustTerminate_limit a) st)))
with (tgo cc l ((compile_oracle st')) st').
destruct (evaluate (p, set_permute perm st')) as [r1 s1] eqn:E1.
destruct (bool_decide (r1 = SOME Error)) eqn:Eb.
{ destruct (bool_decide (r1 = SOME TimeOut)); cbn beta iota zeta; [exact Logic.I|]. rewrite Eb. exact Logic.I. }
destruct (evaluate (p, tgo cc l ((compile_oracle st')) st')) as [r2 s2] eqn:E2. destruct H as [-> Hs].
destruct (bool_decide (r1 = SOME TimeOut)); cbn beta iota zeta; [exact Logic.I|]. rewrite Eb.
split; [reflexivity|]. apply nrel_tc, Hs.
 
- rename o into ret, o0 into dest, l0 into args, o1 into hdl.
destruct (get_vars args st) as [xs|] eqn:Egv; [|ni_err st].
destruct (bad_dest_args dest args) eqn:Ebd; [ni_err st|].
destruct (find_code dest (add_ret_loc ret xs) (code st) (state_stack_size st)) as [[args1 [prog ss]]|] eqn:Efc;
[|ni_err st].
destruct (call_match st l _ _ _ _ _ _ Hcr Efc) as (prog' & Hsnd & Hnp & Efc').
destruct ret as [[rn [names [rh [l1 l2]]]]|].
2: {
destruct hdl as [hh|]; [ni_err st|].
destruct (clock st =? 0) eqn:Ec0; [ni_err st|].
set (stt := call_env args1 ss (dec_clock st)).
assert (Hlt : eval_lt (prog', stt) (Call NONE dest args NONE, st))
by (unfold eval_lt, stt, call_env, dec_clock; cbn; apply N.eqb_neq in Ec0; right; split; [reflexivity|left; lia]).
destruct (IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm1 H1]. cbn [fst snd] in H1.
change (compile_oracle stt) with (compile_oracle st) in H1.
destruct (Hsnd (set_permute perm1 stt)
ltac:(apply domain_fromList2_even) Hgc) as [perm2 H2].
rewrite set_permute_set_permute in H2.
destruct (evaluate (prog, set_permute perm2 stt)) as [r0 s1] eqn:E2.
destruct (bool_decide (r0 = SOME Error)) eqn:Eb0.
{ exists perm2. rewrite (evaluate_eqn _ (set_permute perm2 st)). cbn [evaluate_body]. autorewrite with wdp.
rewrite Egv, Ebd, Efc. bd_simp. rewrite Ec0.
change (call_env args1 ss (set_permute perm2 (dec_clock st))) with (set_permute perm2 stt). rewrite E2.
apply bool_decide_spec in Eb0. subst r0. cbn. exact Logic.I. }
destruct (evaluate (prog', set_permute perm1 stt)) as [r c1] eqn:E1.
destruct H2 as (<- & Hw & Hloc).
rewrite Eb0 in H1.
destruct (evaluate (prog', tgo cc l ((compile_oracle st)) stt)) as [r1 t1] eqn:F1. destruct H1 as [-> Hs].
destruct (bad_fun_return r0) eqn:Ebf.
{ exists perm2. rewrite (evaluate_eqn _ (set_permute perm2 st)). cbn [evaluate_body]. autorewrite with wdp.
rewrite Egv, Ebd, Efc. bd_simp. rewrite Ec0.
change (call_env args1 ss (set_permute perm2 (dec_clock st))) with (set_permute perm2 stt). rewrite E2, Ebf.
cbn beta iota zeta. rewrite (bdt (SOME (@Error a) = SOME Error) eq_refl). exact Logic.I. }
assert (Hl1 : locals s1 = locals c1) by (destruct r0 as [[]|]; cbn in Ebf; try discriminate; exact Hloc).
pose proof (permute_swap_lemma prog (set_permute perm2 stt) (permute c1)) as Hsw. rewrite E2 in Hsw.
destruct (Hsw ltac:(intros E; rewrite E in Eb0; rewrite (bdt (SOME (@Error a) = SOME Error) eq_refl) in Eb0; discriminate))
as [perm3 E3]. rewrite set_permute_set_permute, (wser_locals_perm _ _ Hw Hl1) in E3.
exists perm3. rewrite (evaluate_eqn _ (set_permute perm3 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
autorewrite with wdp tgo_db.
rewrite Egv, Ebd, Efc, Efc'. bd_simp. rewrite Ec0.
change (call_env args1 ss (set_permute perm3 (dec_clock st))) with (set_permute perm3 stt). rewrite E3.
change (call_env args1 ss (tgo cc l ((compile_oracle st)) (dec_clock st))) with (tgo cc l ((compile_oracle st)) stt).
rewrite F1, Ebf. cbn beta iota zeta. rewrite Eb0. split; [reflexivity|exact Hs]. }
 
pose proof (evaluate_eqn (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args hdl) st) as EE.
cbn [evaluate_body] in EE. rewrite Egv, Ebd, Efc in EE. cbn beta iota zeta in EE.
match type of EE with _ = (if ?b then _ else _) => destruct b eqn:Ech end; [ni_err st|]. clear EE.
destruct (cut_envs names (locals st)) as [envs|] eqn:Ecut; [|ni_err st].
destruct (clock st =? 0) eqn:Ec0; [ni_err st|].
set (stt := call_env args1 ss (push_env envs hdl (dec_clock st))).
destruct (ce_facts args1 ss envs hdl (dec_clock st)) as (Hc_code & Hc_comp & Hc_or & Hc_gc & Hc_clk & Hc_td & Hc_loc).
fold stt in Hc_code, Hc_comp, Hc_or, Hc_gc, Hc_clk, Hc_td, Hc_loc.
cbn [code compile compile_oracle gc_fun clock termdep dec_clock set_clock] in Hc_code, Hc_comp, Hc_or, Hc_gc, Hc_clk, Hc_td.
assert (Hlt : eval_lt (prog', stt) (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args hdl, st))
by (unfold eval_lt; cbn [fst snd]; rewrite Hc_clk, Hc_td; apply N.eqb_neq in Ec0; right; split; [reflexivity|left; lia]).
destruct (IH _ Hlt l cc ltac:(cbn [snd]; rewrite Hc_code; exact Hcr) ltac:(cbn [snd]; rewrite Hc_code; exact Hdom)
ltac:(cbn [snd]; rewrite Hc_comp; exact Hcomp) ltac:(cbn [snd]; rewrite Hc_gc; exact Hgc) ltac:(ni_tac)) as [perm1 H1].
cbn [fst snd] in H1. rewrite Hc_or in H1.
destruct (Hsnd (set_permute perm1 stt)
ltac:(cbn [locals set_permute]; rewrite Hc_loc; apply domain_fromList2_even)
ltac:(cbn [gc_fun set_permute]; rewrite Hc_gc; exact Hgc)) as [perm2 H2].
rewrite set_permute_set_permute in H2.
assert (Hsrc : forall P, call_env args1 ss (push_env envs hdl (set_permute (perm_cons (permute st 0) P) (dec_clock st)))
= set_permute P stt)
by (intros P; rewrite (push_env_perm_cons' envs hdl (dec_clock st) P (permute st 0) eq_refl),
call_env_set_permute; reflexivity).
destruct (evaluate (prog, set_permute perm2 stt)) as [r0 s1] eqn:E2.
destruct (bool_decide (r0 = SOME Error)) eqn:Eb0.
{ apply bool_decide_spec in Eb0. subst r0. exists (perm_cons (permute st 0) perm2).
cs_go st stt Hsrc E2 E2. ni_fin. }
destruct (evaluate (prog', set_permute perm1 stt)) as [r c1] eqn:E1.
destruct H2 as (<- & Hw & Hloc).
rewrite Eb0 in H1.
destruct (evaluate (prog', tgo cc l ((compile_oracle st)) stt)) as [r1 t1] eqn:F1. destruct H1 as [-> Hs].
assert (Hr0 : r0 <> SOME Error)
by (intros E; rewrite E in Eb0; apply Bool.not_true_iff_false in Eb0; apply Eb0, bool_decide_spec; reflexivity).
assert (Hsw : forall pp, locals s1 = locals c1 ->
exists perm4, evaluate (prog, set_permute perm4 stt) = (r0, set_permute pp c1)).
{ intros pp Hl. pose proof (permute_swap_lemma prog (set_permute perm2 stt) pp) as Hp. rewrite E2 in Hp.
destruct (Hp Hr0) as [perm4 E4]. exists perm4. rewrite set_permute_set_permute in E4. rewrite E4.
rewrite <- (wser_locals_perm _ _ Hw Hl). reflexivity. }
destruct (evaluate_clock _ _ _ _ E1) as [Hck1 Htd1]. cbn [clock termdep set_permute] in Hck1, Htd1.
destruct (evaluate_consts _ _ _ _ E1) as (Hg1 & _ & _ & _ & Hcp1 & _). cbn [gc_fun compile set_permute] in Hg1, Hcp1.
assert (HcC1 : code c1 = code st).
{ rewrite <- Hc_code. symmetry. eapply (no_install_evaluate_const_code prog' (set_permute perm1 stt) _ c1).
split; [exact E1|split; [exact (proj1 Hnp)|]]. cbn [code set_permute]. rewrite Hc_code. exact (proj1 (proj2 (proj2 Hni))). }
destruct r0 as [[x ys|x y|kk0|kk0| | |ff|]|].
+  
destruct (pop_env c1) as [q|] eqn:Ep.
2: { destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. cs_loop; ni_fin. }
assert (Hq : clock q = clock c1 /\ termdep q = termdep c1 /\ code q = code c1 /\ gc_fun q = gc_fun c1 /\
compile_oracle q = compile_oracle c1)
by (pose proof (pop_env_const _ _ Ep); pose proof (pop_env_code_gc_fun_clock _ _ Ep); tauto).
destruct Hq as (Hqc & Hqt & Hqcd & Hqg & Hqo).
assert (Hcq : compile q = compile c1) by (unfold pop_env in Ep; destruct (stack c1) as [|[? ? ? [[? ?]|]] ?]; try discriminate; injection Ep as <-; reflexivity).
assert (Hlt3 : eval_lt (rh, set_vars rn ys q) (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args hdl, st)).
{ unfold eval_lt, set_vars; cbn [fst snd clock termdep set_locals]. rewrite Hqc, Hqt, Htd1, Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right; split; [reflexivity|left; lia]. }
destruct Hs as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt3 (code t1) cc ltac:(cbn [snd code set_vars set_locals]; rewrite Hqcd; exact Hr1)
ltac:(cbn [snd code set_vars set_locals]; rewrite Hqcd; exact Hd1)
ltac:(cbn [snd compile set_vars set_locals]; rewrite Hcq, <- Hcp1, Hc_comp; exact Hcomp)
ltac:(cbn [snd gc_fun set_vars set_locals]; rewrite Hqg, <- Hg1, Hc_gc; exact Hgc) ltac:(ni_tac)) as [perm3 H3].
cbn [fst snd] in H3. change (compile_oracle (set_vars rn ys q)) with (compile_oracle q) in H3. rewrite Hqo in H3.
destruct (Hsw perm3 Hloc) as [perm4 E4].
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all: try (ni_fin; fail).
all: exact H3.
+  
destruct hdl as [[n0 [h [l3 l4]]]|].
2: { destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs]. }
assert (Hlt3 : eval_lt (h, set_var n0 y c1) (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args (SOME (n0, (h, (l3, l4)))), st)).
{ unfold eval_lt, set_var; cbn [fst snd clock termdep set_locals]. rewrite Htd1, Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right; split; [reflexivity|left; lia]. }
destruct Hs as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt3 (code t1) cc ltac:(cbn [snd code set_var set_locals]; exact Hr1)
ltac:(cbn [snd code set_var set_locals]; exact Hd1)
ltac:(cbn [snd compile set_var set_locals]; rewrite <- Hcp1, Hc_comp; exact Hcomp)
ltac:(cbn [snd gc_fun set_var set_locals]; rewrite <- Hg1, Hc_gc; exact Hgc) ltac:(ni_tac)) as [perm3 H3].
cbn [fst snd] in H3. change (compile_oracle (set_var n0 y c1)) with (compile_oracle c1) in H3.
destruct (Hsw perm3 Hloc) as [perm4 E4].
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all: try (ni_fin; fail).
all: exact H3.
+  
exists (perm_cons (permute st 0) perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
exists (perm_cons (permute st 0) perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
exfalso; apply Hr0; reflexivity.
+  
exists (perm_cons (permute st 0) perm2). cs_go st stt Hsrc E2 F1. ni_fin.
 
- destruct (IH (p1, st) ltac:(unfold eval_lt; cbn; lia) l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm1 H1]. cbn [fst snd] in H1.
destruct (evaluate (p1, set_permute perm1 st)) as [r1 s1] eqn:E1.
destruct (bool_decide (r1 = SOME Error)) eqn:Eb1.
{ exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)). cbn [evaluate_body]. rewrite fix_clock_evaluate, E1.
apply bool_decide_spec in Eb1. subst r1. cbn. exact Logic.I. }
destruct (evaluate (p1, tgo cc l ((compile_oracle st)) st)) as [r1' t1] eqn:F1. destruct H1 as [-> Hs1].
destruct (bool_decide (r1 = NONE)) eqn:En.
+ apply bool_decide_spec in En. subst r1.
destruct (evaluate_clock _ _ _ _ E1) as [Hck Htd]. cbn [clock termdep set_permute] in Hck, Htd.
destruct (evaluate_consts _ _ _ _ E1) as (Hg1 & _ & _ & _ & Hc1 & _). cbn [gc_fun compile set_permute] in Hg1, Hc1.
assert (HcS1 : code s1 = code st).
{ symmetry. apply (no_install_evaluate_const_code p1 (set_permute perm1 st) NONE s1).
split; [exact E1|split; [|exact (proj1 (proj2 (proj2 Hni)))]].
destruct Hni as (Hi & _). unfold no_install in *. cbn [not_created_subprogs] in Hi. tauto. }
assert (Hlt : eval_lt (p2, s1) (Seq p1 p2, st)).
{ unfold eval_lt; cbn [fst snd psize]. right. split; [exact Htd|].
destruct (N.lt_ge_cases (clock s1) (clock st)); [left; exact H|right; split; lia]. }
destruct Hs1 as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt (code t1) cc Hr1 Hd1 ltac:(cbn [snd]; rewrite <- Hc1; exact Hcomp) ltac:(cbn [snd]; rewrite <- Hg1; exact Hgc) ltac:(ni_tac))
as [perm2 H2]. cbn [fst snd] in H2.
pose proof (permute_swap_lemma p1 (set_permute perm1 st) perm2) as Hsw. rewrite E1 in Hsw.
destruct (Hsw ltac:(discriminate)) as [perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite (evaluate_eqn _ (set_permute perm3 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite !fix_clock_evaluate, E3, F1. rewrite (bdt (@NONE (result a) = NONE) eq_refl).
rewrite <- Ht1 in H2. exact H2.
+ exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite !fix_clock_evaluate, E1, F1, En. rewrite Eb1. split; [reflexivity|exact Hs1].
 
- destruct (get_var n st) as [x|] eqn:Ex;
[|exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_get_var, Ex; ni_fin].
destruct (get_var_imm r st) as [y|] eqn:Ey;
[|exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_get_var, tgo_get_var_imm, Ex, Ey; ni_fin].
destruct (word_cmp c0 x y) as [[]|] eqn:Ew;
[| |exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_get_var, tgo_get_var_imm, Ex, Ey, Ew; ni_fin].
+ destruct (IH (p1, st) ltac:(unfold eval_lt; cbn; lia) l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm H]. cbn [fst snd] in H.
exists perm. rewrite (evaluate_eqn _ (set_permute perm st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite tgo_get_var, tgo_get_var_imm, sp_get_var, sp_get_var_imm, Ex, Ey, Ew. exact H.
+ destruct (IH (p2, st) ltac:(unfold eval_lt; cbn; lia) l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm H]. cbn [fst snd] in H.
exists perm. rewrite (evaluate_eqn _ (set_permute perm st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite tgo_get_var, tgo_get_var_imm, sp_get_var, sp_get_var_imm, Ex, Ey, Ew. exact H.
 
- destruct (cut_state (s, LN) st) as [stt|] eqn:Ecs;
[|exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_cut_state, Ecs; ni_fin].
destruct (cut_state_const _ _ _ Ecs) as [env ->].
assert (Hlt1 : eval_lt (p, set_locals env st) (Loop s p s0, st)) by (unfold eval_lt; cbn; lia).
destruct (IH _ Hlt1 l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm1 H1]. cbn [fst snd] in H1.
change (compile_oracle (set_locals env st)) with (compile_oracle st) in H1.
destruct (evaluate (p, set_permute perm1 (set_locals env st))) as [r1 s1] eqn:E1.
assert (Hrun : forall perm, cut_state (s, LN) (set_permute perm st) = SOME (set_permute perm (set_locals env st)))
by (intros perm; rewrite sp_cut_state, Ecs; reflexivity).
destruct (bool_decide (r1 = SOME Error)) eqn:Eb1.
{ apply bool_decide_spec in Eb1. subst r1. exists perm1.
rewrite (evaluate_eqn _ (set_permute perm1 st)). cbn [evaluate_body]. rewrite Hrun, fix_clock_evaluate, E1.
cbn [cont_loop]. destruct (bool_decide (SOME Error = SOME (Break 0))) eqn:Ebb; cbn beta iota zeta.
- apply bool_decide_spec in Ebb. discriminate.
- cbn [exit_loop]. rewrite (bdt (@SOME (result a) Error = SOME Error) eq_refl). exact Logic.I. }
destruct (evaluate (p, tgo cc l ((compile_oracle st)) (set_locals env st))) as [r1' t1] eqn:F1.
destruct H1 as [-> Hs1].
assert (Htrun : cut_state (s, LN) (tgo cc l ((compile_oracle st)) st) =
SOME (tgo cc l ((compile_oracle st)) (set_locals env st)))
by (rewrite tgo_cut_state, Ecs; reflexivity).
destruct (cont_loop r1) eqn:Ecl.
+ destruct (clock s1 =? 0) eqn:Ec0.
* exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E1, F1, Ecl.
assert (Hck : clock t1 = clock s1) by (rewrite (nrel_code _ _ _ Hs1); reflexivity).
rewrite Hck, Ec0. cbn beta iota zeta.
destruct (bool_decide (SOME TimeOut = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. apply nrel_flush, Hs1.
* destruct (evaluate_clock _ _ _ _ E1) as [Hck Htd]. cbn [clock termdep set_permute set_locals] in Hck, Htd.
destruct (evaluate_consts _ _ _ _ E1) as (Hg1 & _ & _ & _ & Hc1 & _).
cbn [gc_fun compile set_permute set_locals] in Hg1, Hc1.
assert (HcS1 : code s1 = code st).
{ symmetry. apply (no_install_evaluate_const_code p (set_permute perm1 (set_locals env st)) r1 s1).
split; [exact E1|split; [|exact (proj1 (proj2 (proj2 Hni)))]].
destruct Hni as (Hi & _). unfold no_install in *. cbn [not_created_subprogs] in Hi. tauto. }
assert (Hlt2 : eval_lt (Loop s p s0, dec_clock s1) (Loop s p s0, st)).
{ unfold eval_lt, dec_clock; cbn [fst snd clock termdep set_clock]. apply N.eqb_neq in Ec0. right; split; [exact Htd|left; lia]. }
destruct Hs1 as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt2 (code t1) cc Hr1 Hd1 ltac:(cbn [snd dec_clock compile set_clock]; rewrite <- Hc1; exact Hcomp)
ltac:(cbn [snd dec_clock gc_fun set_clock]; rewrite <- Hg1; exact Hgc) ltac:(ni_tac)) as [perm2 H2].
cbn [fst snd] in H2.
pose proof (permute_swap_lemma p (set_permute perm1 (set_locals env st)) perm2) as Hsw. rewrite E1 in Hsw.
destruct (Hsw ltac:(intros ->; discriminate)) as [perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite (evaluate_eqn _ (set_permute perm3 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E3, F1, Ecl.
assert (Hck1 : clock t1 = clock s1) by (rewrite Ht1; reflexivity).
change (clock (set_permute perm2 s1)) with (clock s1). rewrite Hck1, Ec0. unfold STOP.
change (dec_clock (set_permute perm2 s1)) with (set_permute perm2 (dec_clock s1)).
rewrite Ht1, tgo_dec_clock. exact H2.
+ destruct (bool_decide (r1 = SOME (Break 0))) eqn:Ebr.
* exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E1, F1, Ecl, Ebr.
rewrite (nrel_code _ _ _ Hs1). rewrite tgo_cut_state.
destruct (cut_state (s0, LN) s1) as [s2|] eqn:Ecs2; cbn [OPTION_MAP].
-- destruct (cut_state_const _ _ _ Ecs2) as [env2 ->]. cbn beta iota zeta.
destruct (bool_decide (@NONE (result a) = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite <- tgo_set_locals, <- (nrel_code _ _ _ Hs1). apply nrel_set_locals, Hs1.
-- cbn beta iota zeta. destruct (bool_decide (SOME (@Error a) = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite <- (nrel_code _ _ _ Hs1). exact Hs1.
* exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E1, F1, Ecl, Ebr. cbn beta iota zeta.
destruct (bool_decide (exit_loop r1 = SOME Error)); [exact Logic.I|]. split; [reflexivity|exact Hs1].
 
- exists (permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
cbn [code tgo set_compile set_compile_oracle set_code]. rewrite <- Hdom, tgo_set_var.
destruct (classical_dec _); ni_fin.
 
- exfalso. destruct Hni as (Hi & _). unfold no_install in Hi. cbn [not_created_subprogs] in Hi. exact (Hi eq_refl).
Qed.

Lemma tgo_self l (s : state) : tgo (compile s) l (compile_oracle s) s = set_code l s.
Proof. destruct s; reflexivity. Qed.

 
Theorem no_install_no_alloc_compile_single_correct : forall (prog : prog a) (st : state) l,
code_rel (code st) l /\ no_install prog /\ no_alloc prog /\
no_install_code (code st) /\ no_alloc_code (code st) /\
domain (code st) = domain l /\ gc_fun_const_ok (gc_fun st) ->
exists perm',
let '(res, rst) := evaluate (prog, set_permute perm' st) in
if bool_decide (res = SOME Error) then True else
let '(res1, rst1) := evaluate (prog, set_code l st) in
res1 = res /\ code_rel (code rst) (code rst1) /\ domain (code rst) = domain (code rst1) /\
rst1 = set_code (code rst1) rst.
Proof.
intros prog st l (Hcr & Hi & Ha & Hic & Hac & Hd & Hg).
destruct (ni_main (prog, st) l (compile st) Hcr Hd eq_refl Hg (conj Hi (conj Ha (conj Hic Hac)))) as [perm H].
exists perm. cbn [fst snd] in H. rewrite tgo_self in H.
destruct (evaluate (prog, set_permute perm st)) as [res rst] eqn:E.
destruct (bool_decide (res = SOME Error)); [exact Logic.I|].
destruct (evaluate (prog, set_code l st)) as [res1 rst1]. destruct H as (-> & H1 & H2 & H3).
split; [reflexivity|split; [exact H1|split; [exact H2|]]].
destruct (evaluate_consts _ _ _ _ E) as (_ & _ & _ & _ & Hc & _). cbn [compile set_permute] in Hc.
rewrite Hc, tgo_self in H3. exact H3.
Qed.

 
Theorem panLang_compile_word_to_word_thm : forall (st : state) l start,
code_rel (code st) l /\ no_install_code (code st) /\ no_alloc_code (code st) /\ no_mt_code (code st) /\
domain (code st) = domain l /\ gc_fun_const_ok (gc_fun st) ->
exists perm' (clk : N),
let prog := Call NONE (SOME start) [0] NONE in
let '(res, rst) := evaluate (prog, set_permute perm' st) in
if bool_decide (res = SOME Error) then True else
let '(res1, rst1) := evaluate (prog, set_code l st) in
res1 = res /\ clock rst1 = clock rst /\ ffi rst1 = ffi rst /\ stack_max rst1 = stack_max rst.
Proof.
intros st l start (Hcr & Hic & Hac & _ & Hd & Hg).
assert (Hi : no_install (@Call a NONE (SOME start) [0] NONE))
by (unfold no_install; cbn [not_created_subprogs]; repeat split; discriminate).
assert (Ha : no_alloc (@Call a NONE (SOME start) [0] NONE))
by (unfold no_alloc; cbn [not_created_subprogs]; repeat split; discriminate).
destruct (no_install_no_alloc_compile_single_correct (Call NONE (SOME start) [0] NONE) st l
(conj Hcr (conj Hi (conj Ha (conj Hic (conj Hac (conj Hd Hg))))))) as [perm H].
exists perm, 0. cbv zeta.
destruct (evaluate (Call NONE (SOME start) [0] NONE, set_permute perm st)) as [res rst].
destruct (bool_decide (res = SOME Error)); [exact Logic.I|].
destruct (evaluate (Call NONE (SOME start) [0] NONE, set_code l st)) as [res1 rst1].
destruct H as (-> & _ & _ & H3). rewrite H3. split; [reflexivity|]. repeat split.
Qed.

End Correct.
End Qb63.

Module QdKf.
 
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
Import QaZ9 QaRq QcIt Qb63.
Section Meter.
Context {c F:Type}.
Lemma pay_ticks n p q k: @local_sim 64 c F n p q ->
@local_sim 64 c F n (wticks k p)(wticks k q).
Proof.
intros M;induction k;[exact M|]. intros st Local G.
destruct (clock st =? 0)eqn:Z.
- exists (permute st);rewrite rm_perm.
cbn[wticks];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z.
cbn beta iota zeta;rewrite bool_decide_eq_false_2 by discriminate.
rewrite bool_decide_eq_false_2 by discriminate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn beta iota zeta.
repeat split;auto;try apply word_state_eq_rel_refl.
- destruct(IHk(dec_clock st) Local G)as[pr R];exists pr.
assert(Step:forall (s:wordSem.state 64 c F) b,(clock s=?0)=false ->
evaluate(Seq Tick b,s)=evaluate(b,dec_clock s)).
{ intros s b E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite E;reflexivity. }
cbn [wticks]. rewrite !Step by exact Z. exact R.
Qed.
End Meter.

Lemma list_charges (l:list(N*(N*prog 64))):charges(fromAList l)(fromAList(List.map wmeter l)).
Proof.
unfold charges;intro i;rewrite !lookup_fromAList.
induction l as [|[j [n p]] l IH];[reflexivity|].
cbn [List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma domains u v:charges u v -> domain u=domain v.
Proof.
intros M;apply set_ext;intro i;rewrite !domain_lookup,M.
destruct(lookup i u)as[[n p]|];cbn;split;intros[? E];try discriminate;eauto.
Qed.
Lemma charge_rel {c F} u v x y:charges u x -> charges v y ->
word_to_wordProof.code_rel u v -> no_install_code y -> no_alloc_code y ->
@Qb63.code_rel 64 c F x y.
Proof.
intros U V R I A i n p E. rewrite U in E.
destruct(lookup i u)as[[j b]|]eqn:B;try discriminate;injection E as <- <-.
destruct(R i _ B)as(col&t&k&alg&cfg&K).
set(q:=SND(SND(compile_single t k alg cfg ((i,(j,b)),col)))).
change (lookup i v=Some(j,q)) in K.
assert(H:lookup i y=Some(j,wticks(bill i)q))by(rewrite V,K;reflexivity).
eexists;split;[exact H|]. split;[|split;[eapply I|eapply A];exact H].
apply pay_ticks. intros st L G. exact(csl_cor t k alg cfg i col b j q st eq_refl L G).
Qed.
End QdKf.

Module Qc5T.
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
Lemma entry_safe start :
no_alloc (@wordLang.Call 64 None (Some start) [0] None) /\
no_install (@wordLang.Call 64 None (Some start) [0] None).
Proof. unfold no_alloc,no_install; cbn [not_created_subprogs]; repeat split; discriminate. Qed.
Import QbgS QdKf Qcgs QaRq QcIt.
Theorem optimized_word_run {c F} wconf co col optimized (s : wordSem.state 64 c F) start k r u :
word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->
no_install_code (fromAList(List.map wmeter optimized)) -> no_alloc_code (fromAList(List.map wmeter optimized)) ->
wordSem.code s=fromAList front_words -> wordSem.stack s=[] -> gc_fun_const_ok (gc_fun s) ->
let p:=@wordLang.Call 64 None (Some start) [0] None in
evaluate (p,set_clock k s)=(r,u) -> r<>Some Error ->
exists v, evaluate (p,set_clock k (set_code (fromAList (List.map wmeter optimized)) s))=(r,v) /\
clock v=clock u /\ ffi v=ffi u /\ stack_max v=stack_max u.
Proof.
intros compiled IT AT source empty gc p run ok.
assert (Hi : no_install_code (fromAList front_words)) by (rewrite <-front_eq; apply loop_to_wordProof.loop_compile_no_install_code).
assert (Ha : no_alloc_code (fromAList front_words)) by (rewrite <-front_eq; apply loop_to_wordProof.loop_compile_no_alloc_code).
assert (Hm : no_mt_code (fromAList front_words)) by (rewrite <-front_eq; apply loop_to_wordProof.loop_compile_no_mt_code).
assert (HU : no_mt_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof (no_mt_code_rel_ext _ _ (conj HU (code_rel_ext_word_to_word _ _ _ _ _ compiled))) as U.
pose proof (@charge_rel c F _ _ _ _ (list_charges FrontendWords.words) (list_charges optimized) U IT AT) as R.
assert(dom:domain(fromAList front_words)=domain(fromAList(List.map wmeter optimized))).
{ unfold front_words;rewrite <-(domains _ _ (list_charges FrontendWords.words)),<-(domains _ _ (list_charges optimized)).
exact (optimized_domains _ _ _ _ _ compiled). }
destruct (Qb63.panLang_compile_word_to_word_thm (set_clock k s) (fromAList (List.map wmeter optimized)) start) as (perm & ignored & H).
{ cbn [code set_clock gc_fun]; rewrite source; repeat (split; [assumption|]); exact gc. }
cbv zeta in H; fold p in H.
pose proof (permute_swap_lemma3 p (set_clock k s) perm) as swap; rewrite run in swap.
destruct swap as (perm' & stack' & permuted & _).
{ split; [exact ok|]. cbn [code set_clock wordSem.stack]; rewrite empty,source.
repeat split; try assumption; first [apply (proj1 (entry_safe start))|apply (proj2 (entry_safe start))]. }
rewrite permuted in H. destruct (bool_decide (r=Some Error)) eqn:err; [apply bool_decide_spec in err; contradiction|].
change (set_clock k (set_code (fromAList (List.map wmeter optimized)) s)) with (set_code (fromAList (List.map wmeter optimized)) (set_clock k s)).
destruct (evaluate (p,set_code (fromAList (List.map wmeter optimized)) (set_clock k s))) as [r' v] eqn:target.
destruct H as (-> & clocks & trace & depth). exists v; auto.
Qed.
End Qc5T.

Module QcIu.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.






Import Qboe QcIt QcIs QaUd QaRq QbgP Qb62 QcrS.
Lemma measured_memory_conventions :
code.no_install_code (fromAList measured_words) /\ code.no_alloc_code (fromAList measured_words).
Proof.
destruct optimized_memory_conventions as [I A].
split; intros i k p H;rewrite (loaded i) in H;
destruct (sptree.lookup i(fromAList WordPipeline.optimized))as[[j q]|]eqn:E;try discriminate;
injection H as <- <-.
- specialize(I i j q E);induction (QaZ9.bill i);[exact I|].
unfold wordConvs.no_install in *;cbn [wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
- specialize(A i j q E);induction (QaZ9.bill i);[exact A|].
unfold wordConvs.no_alloc in *;cbn [wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
Qed.
Lemma raw_stack_length {c F} co (s:stackSem.state 64 c F) :
LENGTH (stackSem.stack (guest_raw_input co s))=LENGTH (stackSem.stack s).
Proof. reflexivity. Qed.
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
pose proof (word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location [0] (wordSem.set_clock ck w) res t (fromAList measured_words)
(conj HE (conj good (sptree.subspt_refl (fromAList measured_words))))) as HM.
destruct measured_memory_conventions as [NI NA].
pose proof (call_limits_constant w _ ck _ _ HE NI NA) as C.
change (is_true (backendProps.option_le (wordSem.stack_max t)
(OPTION_MAP2 MAX (Some 1) (OPTION_MAP2 N.add (Some 1)
(word_depth.max_depth (wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location (fromAList measured_words))))))) in HM.
assert (frames : wordSem.state_stack_size w=word_to_stack.stack_frame_size (fst (snd Stack.stackResult))).
{ unfold w,compiled_word_start; eapply pan_to_targetProof.initial_stack_frames;[exact stack_result_eq|reflexivity]. }
rewrite frames,full_graph,Maximum.maximum_eq in HM.
change (is_true (backendProps.option_le (wordSem.stack_max t) (Some 539))) in HM.
destruct (finite_stack_max _ HM) as (m & Em & Bm).
exists m;split;[exact Em|]. rewrite C.
change (m<=LENGTH(stackSem.stack (guest_raw_input stack_oracle (allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2 (proj2 (installed_limits input ms R))).
change (m<=2097104). clear -Bm;lia.
Qed.
End QcIu.

Module QdKg.
Import Base.
Import alist sptree.
Import ZArith.
Import Qa0c Qa5j QbE0 Qbd8 QbXc Qb4l QbH0.
Import QaZ9.
Open Scope Z_scope.

 
Definition guest_wdata : table_data := mk_data [
(0%N,body (Some (-77440)) (Some (-1801)) (Some 88),None);
(1%N,body None None (Some 4),None);
(2%N,body None None (Some 4),None);
(4%N,body (Some 8) None (Some 11),None);
(5%N,body None (Some 9) None,None);
(6%N,body (Some 16) None None,None);
(64%N,body (Some (-77471)) (Some (-1832)) (Some 57),None);
(65%N,body (Some (-77515)) (Some (-1876)) (Some 13),None);
(66%N,body None (Some (-592)) (Some 12),None);
(67%N,body (Some 24) None None,None);
(68%N,body (Some (-606)) (Some (-1024)) (Some 7),None);
(69%N,body (Some 5) None None,None);
(70%N,body (Some 7) None None,None);
(71%N,body (Some (-613)) (Some (-1029)) (Some 7),None);
(72%N,body (Some 5) None None,None);
(73%N,body (Some 7) None None,None);
(74%N,body (Some (-614)) (Some (-1029)) (Some 7),None);
(75%N,body (Some 5) None None,None);
(76%N,body (Some 7) None None,None);
(77%N,body (Some (-1277)) None None,None);
(78%N,body (Some (-1278)) None None,None);
(79%N,body (Some (-470)) None None,None);
(80%N,body (Some (-475)) None None,None);
(81%N,body (Some 14) None None,None);
(82%N,body (Some 30) None None,None);
(83%N,body (Some 14) None None,None);
(84%N,body (Some 38) None None,None);
(85%N,body (Some (-279)) None None,None);
(86%N,body (Some 12) None None,None);
(87%N,body (Some (-560)) None (Some 15),None);
(88%N,body (Some 12) None None,None);
(89%N,body (Some (-405)) None (Some 7),None);
(90%N,body (Some (-1849)) (Some (-1194)) (Some 7),None);
(91%N,body (Some (-479)) None (Some (-310)),None);
(92%N,body (Some (-159)) None None,None);
(93%N,body (Some (-159)) None None,None);
(94%N,body (Some (-470)) (Some (-1033)) (Some 7),None);
(95%N,body (Some (-760)) (Some (-1321)) (Some 13),None);
(96%N,body (Some (-761)) (Some (-1321)) (Some 13),None);
(97%N,body (Some (-476)) None None,None);
(98%N,body (Some (-309)) (Some (-1466)) (Some 7),None);
(99%N,body (Some 4) None None,None);
(100%N,body (Some 1) None None,None);
(101%N,body (Some (-155)) None None,None);
(102%N,body (Some (-154)) None None,None);
(103%N,body (Some (-158)) None None,None);
(104%N,body (Some (-152)) None (Some 7),None);
(105%N,body (Some (-150)) None None,Some (body (Some (-150)) None None));
(106%N,body (Some (-317)) None None,None);
(107%N,body (Some (-465)) None None,None);
(108%N,body (Some (-317)) None None,None);
(109%N,body (Some (-465)) None None,None);
(110%N,body (Some (-750)) None (Some 21),None);
(111%N,body (Some 5) None None,None);
(112%N,body (Some 5) None None,Some (body (Some 5) None None));
(113%N,body (Some 5) None None,Some (body (Some 5) None None));
(114%N,body (Some 5) None None,None);
(115%N,body (Some 28) None None,None);
(116%N,body (Some 27) None None,Some (body (Some 27) None None));
(117%N,body (Some 31) None None,Some (body (Some 31) None None));
(118%N,body (Some 35) None None,Some (body (Some 35) None None));
(119%N,body (Some 61) None None,None);
(120%N,body (Some (-380)) None (Some 7),None);
(121%N,body (Some (-3339)) None (Some 22),None);
(122%N,body (Some (-1557)) None None,None);
(123%N,body (Some (-475)) None None,None);
(124%N,body (Some 49) None None,None);
(125%N,body (Some 18) None None,Some (body (Some 18) None None));
(126%N,body (Some (-473)) None None,None);
(127%N,body (Some (-620)) None (Some 7),None);
(128%N,body (Some (-2526)) None (Some 34),Some (body (Some (-2529)) None (Some 31)));
(129%N,body (Some (-135)) (Some (-2688)) (Some 7),None);
(130%N,body (Some (-425)) (Some (-2976)) (Some 13),None);
(131%N,body (Some (-423)) (Some (-2976)) (Some 13),Some (body (Some (-426)) (Some (-2979)) (Some 10)));
(132%N,body (Some (-283)) None None,None);
(133%N,body (Some (-143)) (Some (-4708)) (Some 7),None);
(134%N,body (Some (-143)) (Some (-4708)) (Some 7),None);
(135%N,body (Some (-143)) (Some (-3855)) (Some 7),None);
(136%N,body (Some (-143)) (Some (-3964)) (Some 7),None);
(137%N,body (Some (-1899)) None None,Some (body (Some (-1899)) None None));
(138%N,body (Some (-2346)) None (Some 7),None);
(139%N,body (Some (-2635)) None (Some 13),None);
(140%N,body (Some (-3077)) None (Some 37),None);
(141%N,body (Some (-150)) None None,None);
(142%N,body (Some (-150)) None None,None);
(143%N,body (Some (-304)) None (Some 7),None);
(144%N,body (Some (-149)) None (Some 7),None);
(145%N,body (Some (-152)) None (Some 7),None);
(146%N,body (Some (-1263)) None (Some 7),Some (body (Some (-1266)) None (Some (-618))));
(147%N,body (Some (-1163)) None (Some 7),None);
(148%N,body (Some (-3395)) None (Some 18),None);
(149%N,body (Some (-1788)) (Some (-1312)) (Some 14),None);
(150%N,body (Some 45) None None,None);
(151%N,body (Some 531) None (Some 7),None);
(152%N,body (Some (-470)) None (Some 7),None);
(153%N,body (Some (-5463)) None (Some 21),None);
(154%N,body (Some 509) None (Some 7),None);
(155%N,body (Some (-2498)) (Some (-1312)) (Some 14),None);
(156%N,body (Some (-360)) None (Some 7),None);
(157%N,body (Some (-1449)) None (Some 7),None);
(158%N,body (Some (-7202)) None (Some 24),None);
(159%N,body None (Some (-149)) None,None);
(160%N,body (Some (-1268)) (Some (-1063)) (Some 7),None);
(161%N,body (Some (-467)) (Some (-589)) (Some 7),None);
(162%N,body (Some (-1075)) (Some (-876)) (Some 14),None);
(163%N,body (Some (-467)) (Some (-589)) (Some 7),None);
(164%N,body (Some (-466)) (Some (-1334)) (Some 7),None);
(165%N,body (Some (-1334)) (Some (-1905)) (Some 15),None);
(166%N,body (Some (-1074)) (Some (-876)) (Some 14),None);
(167%N,body (Some (-469)) (Some (-1470)) (Some 7),None);
(168%N,body (Some (-151)) (Some (-2145)) (Some 7),None);
(169%N,body (Some (-2136)) (Some (-1757)) (Some 15),None);
(170%N,body (Some (-1583)) (Some (-591)) (Some 7),None);
(171%N,body (Some (-1578)) (Some (-1065)) (Some 7),None);
(172%N,body (Some (-478)) None None,None);
(173%N,body (Some (-478)) None None,None);
(174%N,body (Some (-151)) None (Some 7),None);
(175%N,body (Some (-152)) None (Some 7),None);
(176%N,body (Some (-310)) None (Some 7),None);
(177%N,body (Some (-151)) None (Some 7),None);
(178%N,body (Some (-309)) None (Some (-151)),None);
(179%N,body (Some (-627)) None (Some 7),None);
(180%N,body (Some (-312)) None (Some (-153)),None);
(181%N,body (Some (-152)) None (Some 7),None);
(182%N,body (Some (-3873)) (Some (-1307)) (Some 17),None);
(183%N,body (Some (-3905)) (Some (-1312)) (Some 17),None);
(184%N,body (Some (-478)) None None,None);
(185%N,body (Some (-475)) None None,None);
(186%N,body (Some (-919)) None (Some 15),None);
(187%N,body (Some (-920)) None (Some 15),None);
(188%N,body (Some (-146)) (Some (-2060)) (Some 7),None);
(189%N,body (Some (-1972)) (Some (-2344)) (Some 16),None);
(190%N,body (Some (-419)) (Some (-2344)) (Some 15),None);
(191%N,body (Some (-7360)) (Some (-1298)) (Some 25),None);
(192%N,body (Some (-1973)) (Some (-3545)) (Some 20),None);
(193%N,body (Some (-914)) None (Some 19),None);
(194%N,body (Some (-468)) None (Some 7),None);
(195%N,body (Some 2) None None,None);
(196%N,body (Some 2) None None,None);
(197%N,body (Some (-152)) None None,None);
(198%N,body (Some (-1360)) (Some (-1300)) (Some 23),None);
(199%N,body (Some (-9840)) (Some (-1305)) (Some 20),None);
(200%N,body (Some (-9872)) (Some (-1310)) (Some 20),None);
(201%N,body (Some 2) None None,None);
(202%N,body (Some (-542)) None (Some 13),None);
(203%N,body (Some (-1174)) None (Some 21),None);
(204%N,body (Some (-592)) None (Some 17),None);
(205%N,body (Some (-870)) None (Some 26),Some (body (Some (-873)) None (Some 23)));
(206%N,body (Some 1066) None (Some 891),None);
(207%N,body (Some 641) None (Some 469),None);
(208%N,body (Some (-452)) None (Some 7),None);
(209%N,body (Some (-603)) None (Some (-144)),None);
(210%N,body (Some (-583)) None (Some 21),None);
(211%N,body (Some (-143)) None (Some 7),None);
(212%N,body (Some (-1158)) None (Some 25),None);
(213%N,body (Some (-734)) None (Some (-130)),None);
(214%N,body (Some (-602)) None (Some (-143)),None);
(215%N,body (Some (-289)) (Some (-4110)) (Some (-139)),None);
(216%N,body (Some (-289)) (Some (-4001)) (Some (-139)),None);
(217%N,body (Some (-452)) (Some (-4839)) (Some 7),None);
(218%N,body (Some (-598)) (Some (-4985)) (Some (-139)),None);
(219%N,body (Some (-729)) None (Some (-125)),None);
(220%N,body (Some 28) None None,None);
(221%N,body (Some 20) None None,None);
(222%N,body (Some (-309)) None None,None);
(223%N,body (Some (-592)) None (Some 23),None);
(224%N,body (Some (-256)) None (Some 2041),None);
(225%N,body (Some 1724) None (Some 4017),None);
(226%N,body (Some (-3347)) None (Some 26),None);
(227%N,body (Some (-6085)) (Some (-7820)) (Some 42),None);
(228%N,body (Some 654) None (Some 938),None);
(229%N,body (Some 360) None (Some 1509),None);
(230%N,body (Some (-558)) None (Some 7),None);
(231%N,body (Some (-584)) (Some (-4930)) (Some 28),None);
(232%N,body (Some (-10541)) (Some (-1601)) (Some 15),None);
(233%N,body (Some (-311)) (Some (-1897)) (Some 7),None);
(234%N,body (Some (-149)) (Some (-1629)) (Some 7),None);
(235%N,body (Some (-3708)) (Some (-3907)) (Some 18),None);
(236%N,body (Some (-2192)) None (Some 23),None);
(237%N,body (Some (-6462)) (Some (-1601)) (Some 16),None);
(238%N,body (Some (-9238)) (Some (-1885)) (Some 16),None);
(239%N,body (Some (-14424)) (Some (-1874)) (Some 16),None);
(240%N,body (Some (-10064)) (Some (-1599)) (Some 16),None);
(241%N,body (Some (-4027)) (Some (-1304)) (Some 20),None);
(242%N,body (Some (-3293)) (Some (-2195)) (Some 7),None);
(243%N,body (Some (-11382)) (Some (-1875)) (Some 17),None);
(244%N,body (Some (-3136)) None (Some 18),None);
(245%N,body None (Some (-149)) None,None);
(246%N,body (Some (-151)) None (Some 6),None);
(247%N,body (Some (-1768)) None (Some 14),None);
(248%N,body (Some (-310)) (Some (-1073)) (Some 7),None);
(249%N,body (Some (-27586)) (Some (-1362)) (Some 13),None);
(250%N,body (Some (-152)) (Some (-1396)) (Some 7),None);
(251%N,body (Some (-150)) (Some (-910)) (Some 7),None);
(252%N,body (Some (-1397)) (Some (-1321)) (Some 14),None);
(253%N,body (Some (-3755)) (Some (-593)) (Some 7),None);
(254%N,body (Some (-10495)) (Some (-591)) (Some 7),None);
(255%N,body (Some (-912)) (Some (-1190)) (Some 17),None);
(256%N,body (Some (-24514)) (Some (-592)) (Some 7),Some (body (Some (-24517)) (Some (-595)) (Some (-145))));
(257%N,body (Some (-19352)) (Some (-1601)) (Some 15),None);
(258%N,body (Some (-6485)) (Some (-4192)) (Some 15),None);
(259%N,body (Some (-101459)) (Some (-1599)) (Some 17),None);
(260%N,body (Some (-21077)) (Some (-1601)) (Some 15),None);
(261%N,body (Some (-16079)) (Some (-1601)) (Some 15),None);
(262%N,body (Some (-16235)) (Some (-1601)) (Some 15),None);
(263%N,body (Some (-17648)) (Some (-1601)) (Some 15),None);
(264%N,body (Some (-12650)) (Some (-1601)) (Some 15),None);
(265%N,body (Some (-11471)) (Some (-1588)) (Some 18),None);
(266%N,body (Some (-70638)) (Some (-1601)) (Some 15),None);
(267%N,body (Some (-189261)) (Some (-1601)) (Some 15),None);
(268%N,body (Some (-2404)) None (Some 19),None);
(269%N,body (Some (-1709)) (Some (-871)) (Some 18),None);
(270%N,body (Some (-2796)) (Some (-1154)) (Some 16),None);
(271%N,body (Some (-3880)) (Some (-1160)) (Some 13),None);
(272%N,body (Some (-1394)) (Some (-871)) (Some 18),None);
(273%N,body (Some (-1073)) (Some (-873)) (Some 17),None);
(274%N,body (Some (-60381)) (Some (-1165)) (Some 13),None);
(275%N,body (Some (-5756)) (Some (-1591)) (Some 18),None);
(276%N,body (Some (-24971)) (Some (-1309)) (Some 16),None);
(277%N,body (Some (-33338)) (Some (-1885)) (Some 15),None);
(278%N,body (Some (-3064)) (Some (-303)) (Some 7),None);
(279%N,body (Some (-3119)) (Some (-5668)) (Some 17),None);
(280%N,body (Some (-3405)) (Some (-5952)) (Some 17),None);
(281%N,body (Some (-145)) (Some (-6546)) (Some 7),None);
(282%N,body (Some (-1202)) (Some (-1602)) (Some 18),None);
(283%N,body (Some (-1953)) (Some (-1785)) (Some 20),None);
(284%N,body (Some (-149)) (Some (-1629)) (Some 7),None);
(285%N,body (Some (-51973)) (Some (-302)) (Some 7),None);
(286%N,body None (Some (-149)) None,None);
(287%N,body (Some (-19472)) (Some (-1312)) (Some 14),None);
(288%N,body (Some (-960)) None None,None);
(289%N,body (Some (-2760)) (Some (-591)) (Some 7),None);
(290%N,body (Some (-789)) None None,None);
(291%N,body (Some (-917)) None (Some 19),None);
(292%N,body (Some (-4030)) (Some (-1305)) (Some 19),None);
(293%N,body (Some (-5113)) (Some (-2066)) (Some 7),None);
(294%N,body (Some (-1365)) None (Some 13),None);
(295%N,body (Some (-882)) (Some (-1308)) (Some 16),None);
(296%N,body (Some (-867)) (Some (-1302)) (Some 19),Some (body (Some (-870)) (Some (-1305)) (Some 16)));
(297%N,body (Some (-871)) (Some (-1304)) (Some 18),Some (body (Some (-874)) (Some (-1307)) (Some 15)));
(298%N,body (Some (-2466)) (Some (-1312)) (Some 14),None);
(299%N,body (Some 11) None None,None);
(300%N,body (Some (-1055)) (Some (-855)) (Some 24),None);
(301%N,body (Some (-1671)) (Some (-1153)) (Some 23),None);
(302%N,body (Some (-458)) (Some (-1738)) (Some 7),None);
(303%N,body (Some (-749)) (Some (-2021)) (Some 14),None);
(304%N,body (Some (-1613)) (Some (-2590)) (Some 16),None);
(305%N,body (Some (-908)) (Some (-3327)) (Some 22),None);
(306%N,body (Some (-466)) (Some (-900)) (Some 7),Some (body (Some (-469)) (Some (-903)) (Some (-457))));
(307%N,body (Some (-2027)) (Some (-2461)) (Some 21),None);
(308%N,body (Some (-887)) (Some (-1306)) (Some 17),Some (body (Some (-890)) (Some (-1309)) (Some 14)));
(309%N,body (Some (-2407)) (Some (-2826)) (Some 14),None);
(310%N,body (Some (-2464)) (Some (-1628)) (Some 7),None);
(311%N,body (Some (-4081)) (Some (-2198)) (Some 16),None);
(312%N,body (Some (-3366)) (Some (-1583)) (Some 21),None);
(313%N,body (Some (-1049)) (Some (-3372)) (Some 7),None);
(314%N,body (Some (-3676)) (Some (-1580)) (Some 24),None);
(315%N,body (Some (-462)) (Some (-1039)) (Some 7),None);
(316%N,body (Some (-1582)) (Some (-1224)) (Some 7),None);
(317%N,body (Some (-152)) (Some (-1227)) (Some 7),None);
(318%N,body (Some (-936)) (Some (-1050)) (Some 7),None);
(319%N,body (Some (-1798)) (Some (-1617)) (Some 17),None);
(320%N,body (Some (-4131)) (Some (-1911)) (Some 16),None);
(321%N,body (Some (-302)) (Some (-1457)) (Some 7),None);
(322%N,body (Some (-4103)) (Some (-1666)) (Some 7),None);
(323%N,body (Some (-156)) None None,None);
(324%N,body (Some (-2553)) (Some (-1607)) (Some 14),None);
(325%N,body (Some (-151)) (Some (-912)) (Some 7),None);
(326%N,body (Some (-1104)) None (Some (-470)),None);
(327%N,body (Some (-152)) (Some (-1232)) (Some 7),None);
(328%N,body (Some (-152)) (Some (-913)) (Some 7),None);
(329%N,body (Some (-150)) (Some (-1232)) (Some 7),None);
(330%N,body (Some (-152)) (Some (-1518)) (Some 7),None);
(331%N,body (Some (-1720)) (Some (-2124)) (Some 7),None);
(332%N,body (Some (-4246)) (Some (-1881)) (Some 16),None);
(333%N,body (Some (-11482)) (Some (-1150)) (Some 26),None);
(334%N,body (Some (-5470)) None (Some 26),None);
(335%N,body (Some (-1709)) (Some (-871)) (Some 18),None);
(336%N,body (Some (-3907)) (Some (-1159)) (Some 13),None);
(337%N,body (Some (-2792)) (Some (-1151)) (Some 17),None);
(338%N,body (Some (-1073)) (Some (-873)) (Some 17),None);
(339%N,body (Some (-1394)) (Some (-871)) (Some 18),None);
(340%N,body (Some (-1233)) (Some (-873)) (Some 17),None);
(341%N,body (Some (-1073)) (Some (-873)) (Some 17),None);
(342%N,body (Some (-3797)) (Some (-2044)) (Some 15),None);
(343%N,body (Some (-3802)) (Some (-2044)) (Some 15),None);
(344%N,body (Some (-3797)) (Some (-2044)) (Some 15),None);
(345%N,body (Some (-41021)) (Some (-303)) (Some 7),None);
(346%N,body (Some (-41313)) (Some (-589)) (Some 13),None);
(347%N,body (Some 2) None None,None);
(348%N,body (Some 6) None None,None);
(349%N,body (Some 2) None None,None);
(350%N,body (Some 6) None None,None);
(351%N,body (Some 4) None None,None);
(352%N,body (Some 6) None None,None);
(353%N,body (Some 6) None None,None);
(354%N,body (Some (-156)) None None,None);
(355%N,body (Some 2) None None,None);
(356%N,body (Some 3) None None,None);
(357%N,body (Some (-5756)) (Some (-1591)) (Some 18),None);
(358%N,body (Some (-3082)) None (Some 14),None);
(359%N,body (Some (-155)) None (Some (-471)),None);
(360%N,body (Some (-469)) None (Some 7),None);
(361%N,body (Some (-1830)) None (Some 18),None);
(362%N,body (Some (-1063)) None (Some 24),None);
(363%N,body (Some (-10997)) None (Some 19),None);
(364%N,body (Some (-469)) None (Some 7),None);
(365%N,body (Some (-1830)) (Some (-15435)) (Some 18),None);
(366%N,body (Some (-1507)) None (Some 17),None);
(367%N,body (Some (-26063)) (Some (-3113)) (Some 16),None);
(368%N,body (Some (-26221)) (Some (-3271)) (Some (-142)),None);
(369%N,body (Some (-7489)) None (Some 17),None);
(370%N,body (Some (-34424)) (Some (-3683)) (Some 17),None);
(371%N,body (Some (-34581)) (Some (-3840)) (Some (-140)),None);
(372%N,body (Some (-34581)) (Some (-3840)) (Some (-140)),None);
(373%N,body (Some (-34581)) (Some (-3840)) (Some (-140)),None);
(374%N,body (Some (-34581)) (Some (-3840)) (Some (-140)),None);
(375%N,body (Some (-34581)) (Some (-3840)) (Some (-140)),None);
(376%N,body (Some (-34581)) (Some (-3840)) (Some (-140)),None);
(377%N,body (Some (-150)) (Some (-1853)) (Some 7),None);
(378%N,body (Some (-6155)) (Some (-729)) (Some 35),None);
(379%N,body (Some (-9109)) (Some (-1597)) (Some 16),None);
(380%N,body (Some (-10541)) (Some (-1601)) (Some 15),None);
(381%N,body (Some (-22159)) (Some (-2046)) (Some 15),None);
(382%N,body (Some (-21706)) (Some (-1595)) (Some 16),None);
(383%N,body (Some (-476)) None None,None);
(384%N,body (Some (-2115)) None (Some 21),None);
(385%N,body (Some (-5400)) (Some (-2708)) (Some 14),None);
(386%N,body (Some (-38050)) (Some (-1305)) (Some 18),None);
(387%N,body (Some (-34188)) (Some (-1312)) (Some 14),None);
(388%N,body (Some (-6237)) (Some (-2246)) (Some 16),None);
(389%N,body (Some (-1366)) (Some (-2567)) (Some 15),None);
(390%N,body (Some 5) None None,None);
(391%N,body (Some (-469)) (Some (-4296)) (Some 7),None);
(392%N,body (Some (-3126)) None (Some 21),None);
(393%N,body (Some (-868)) (Some (-1298)) (Some 21),None);
(394%N,body (Some (-1149)) (Some (-1577)) (Some 22),None);
(395%N,body (Some (-2464)) (Some (-1309)) (Some 16),None);
(396%N,body (Some (-2257)) (Some (-3826)) (Some 20),None);
(397%N,body (Some (-11284)) (Some (-1602)) (Some 14),None);
(398%N,body (Some (-11733)) (Some (-1890)) (Some 13),None);
(399%N,body (Some (-12179)) (Some (-2178)) (Some 13),None);
(400%N,body (Some (-1359)) (Some (-5134)) (Some 21),None);
(401%N,body (Some (-13384)) (Some (-2466)) (Some 14),None);
(402%N,body (Some (-911)) (Some (-3039)) (Some 19),None);
(403%N,body (Some (-13390)) (Some (-2467)) (Some 13),None);
(404%N,body (Some (-3624)) (Some (-3825)) (Some 21),None);
(405%N,body (Some (-4233)) (Some (-4114)) (Some 13),None);
(406%N,body (Some (-3624)) (Some (-3825)) (Some 21),None);
(407%N,body (Some (-4233)) (Some (-4114)) (Some 13),None);
(408%N,body (Some (-909)) (Some (-11381)) (Some 21),None);
(409%N,body (Some (-1364)) None (Some 14),None);
(410%N,body (Some (-7486)) (Some (-7248)) (Some 15),None);
(411%N,body (Some (-1355)) (Some (-7608)) (Some 22),None);
(412%N,body (Some (-4783)) None (Some 13),None);
(413%N,body (Some (-4073)) (Some (-4113)) (Some 13),None);
(414%N,body (Some (-1518)) (Some (-7164)) (Some 20),None);
(415%N,body (Some (-4680)) (Some (-4401)) (Some 14),None);
(416%N,body (Some (-151)) None (Some 7),None);
(417%N,body (Some (-4073)) (Some (-4113)) (Some 13),None);
(418%N,body (Some (-4073)) (Some (-4113)) (Some 13),None);
(419%N,body (Some (-6521)) (Some (-2527)) (Some 20),None);
(420%N,body (Some (-13180)) (Some (-4107)) (Some 19),None);
(421%N,body (Some (-1358)) (Some (-4854)) (Some 21),None);
(422%N,body (Some (-8465)) (Some (-4468)) (Some 14),None);
(423%N,body (Some (-7573)) (Some (-2811)) (Some 15),None);
(424%N,body (Some (-16799)) (Some (-5141)) (Some 14),None);
(425%N,body (Some (-2257)) (Some (-3826)) (Some 20),None);
(426%N,body (Some (-5670)) (Some (-5490)) (Some 17),None);
(427%N,body (Some (-31715)) (Some (-4393)) (Some 19),None);
(428%N,body (Some (-15402)) (Some (-4398)) (Some 18),None);
(429%N,body (Some (-15140)) (Some (-4398)) (Some 18),None);
(430%N,body (Some (-15150)) (Some (-4402)) (Some 14),None);
(431%N,body (Some (-24619)) (Some (-1306)) (Some 18),None);
(432%N,body (Some (-469)) (Some (-4746)) (Some 7),None);
(433%N,body (Some (-4269)) (Some (-5028)) (Some 20),None);
(434%N,body (Some (-308)) None None,None);
(435%N,body (Some (-1781)) (Some (-1307)) (Some 17),None);
(436%N,body (Some (-1797)) (Some (-1312)) (Some 17),None);
(437%N,body (Some (-303)) (Some (-1456)) (Some 7),None);
(438%N,body (Some (-13379)) (Some (-1594)) (Some 15),None);
(439%N,body (Some (-1362)) (Some (-2842)) (Some 19),None);
(440%N,body (Some (-459)) (Some (-2218)) (Some 7),None);
(441%N,body (Some (-3917)) (Some (-3124)) (Some 19),None);
(442%N,body (Some (-3920)) (Some (-3129)) (Some 14),None);
(443%N,body (Some (-2386)) (Some (-3119)) (Some 18),None);
(444%N,body (Some (-2436)) (Some (-3124)) (Some 16),None);
(445%N,body (Some (-2395)) (Some (-3125)) (Some 16),None);
(446%N,body (Some (-1653)) (Some (-3130)) (Some 13),None);
(447%N,body (Some (-1360)) (Some (-5640)) (Some 20),None);
(448%N,body (Some (-1799)) (Some (-6082)) (Some 22),None);
(449%N,body (Some (-3782)) (Some (-6917)) (Some 21),None);
(450%N,body (Some (-5345)) (Some (-8913)) (Some 23),None);
(451%N,body (Some (-468)) None (Some 7),None);
(452%N,body (Some (-1356)) None (Some 22),None);
(453%N,body (Some (-1359)) None (Some 21),None);
(454%N,body (Some (-939)) (Some (-8118)) (Some 7),None);
(455%N,body (Some (-5798)) (Some (-6554)) (Some 13),None);
(456%N,body (Some (-315)) None None,None);
(457%N,body (Some (-152)) (Some (-1907)) (Some 7),None);
(458%N,body (Some (-2092)) (Some (-1587)) (Some 14),None);
(459%N,body (Some (-26376)) (Some (-2755)) (Some 22),None);
(460%N,body (Some (-6988)) (Some (-2257)) (Some 7),None);
(461%N,body (Some (-1842)) (Some (-1831)) (Some 7),None);
(462%N,body (Some (-154)) None None,None);
(463%N,body (Some (-157)) None None,None);
(464%N,body (Some (-153)) None (Some 7),None);
(465%N,body (Some (-443)) None (Some 13),None);
(466%N,body (Some (-1666)) None (Some 23),None);
(467%N,body (Some (-1552)) None (Some 14),None);
(468%N,body (Some (-156)) None None,None);
(469%N,body (Some (-315)) (Some (-303)) None,None);
(470%N,body (Some (-306)) (Some (-302)) None,None);
(471%N,body (Some (-145)) (Some (-1228)) (Some 7),None);
(472%N,body (Some (-422)) None (Some 20),None);
(473%N,body (Some 7) None None,None);
(474%N,body (Some 20) None None,None);
(475%N,body (Some (-303)) (Some (-302)) None,None);
(476%N,body (Some (-613)) (Some (-457)) (Some 7),None);
(477%N,body (Some (-901)) (Some (-742)) (Some 16),None);
(478%N,body (Some (-1219)) (Some (-900)) (Some 7),None);
(479%N,body (Some (-1126)) None (Some 13),None);
(480%N,body (Some (-580)) None (Some 25),None);
(481%N,body (Some (-1013)) None (Some 21),None);
(482%N,body (Some (-152)) (Some (-2096)) (Some 7),None);
(483%N,body (Some (-2365)) (Some (-1909)) (Some 22),None);
(484%N,body (Some (-1885)) None (Some 7),None);
(485%N,body (Some (-2944)) (Some (-1310)) (Some 20),None);
(486%N,body (Some (-154)) None None,None);
(487%N,body (Some (-2468)) (Some (-1312)) (Some 14),None);
(488%N,body (Some (-2476)) (Some (-1317)) (Some 14),None);
(489%N,body (Some (-14922)) (Some (-1900)) (Some 14),None);
(490%N,body (Some 9) None None,None);
(491%N,body (Some 6) None None,None);
(492%N,body (Some (-313)) (Some (-301)) None,None);
(493%N,body (Some (-1204)) None (Some 19),None);
(494%N,body (Some (-2257)) (Some (-3826)) (Some 20),None);
(495%N,body (Some (-1653)) None (Some 13),None);
(496%N,body (Some (-312)) (Some (-4272)) (Some 7),None);
(497%N,body (Some (-3252)) (Some (-591)) (Some 13),None);
(498%N,body (Some (-3659)) (Some (-591)) (Some 13),None);
(499%N,body (Some (-3248)) (Some (-591)) (Some 13),None);
(500%N,body (Some (-3704)) (Some (-591)) (Some 13),None);
(501%N,body (Some (-3422)) (Some (-591)) (Some 13),None);
(502%N,body (Some (-3702)) (Some (-591)) (Some 13),None);
(503%N,body (Some (-3422)) (Some (-591)) (Some 13),None);
(504%N,body (Some (-4015)) (Some (-591)) (Some 13),None);
(505%N,body (Some (-4015)) (Some (-591)) (Some 13),None);
(506%N,body (Some (-9285)) (Some (-591)) (Some 13),None);
(507%N,body (Some (-3873)) (Some (-591)) (Some 13),None);
(508%N,body (Some (-4202)) (Some (-591)) (Some 13),None);
(509%N,body (Some (-4350)) (Some (-591)) (Some 13),None);
(510%N,body (Some (-4202)) (Some (-591)) (Some 13),None);
(511%N,body (Some (-4350)) (Some (-591)) (Some 13),None);
(512%N,body (Some (-4035)) (Some (-591)) (Some 13),None);
(513%N,body (Some (-3446)) (Some (-591)) (Some 13),None);
(514%N,body (Some (-2979)) (Some (-591)) (Some 13),None);
(515%N,body (Some (-2979)) (Some (-591)) (Some 13),None);
(516%N,body (Some (-2979)) (Some (-591)) (Some 13),None);
(517%N,body (Some (-2386)) (Some (-591)) (Some 13),None);
(518%N,body (Some (-4162)) (Some (-591)) (Some 13),None);
(519%N,body (Some (-3874)) (Some (-591)) (Some 13),None);
(520%N,body (Some (-3874)) (Some (-591)) (Some 13),None);
(521%N,body (Some (-4028)) (Some (-591)) (Some 13),None);
(522%N,body (Some (-5319)) (Some (-591)) (Some 13),None);
(523%N,body (Some (-16901)) (Some (-591)) (Some 13),None);
(524%N,body (Some (-274)) None (Some 21),None);
(525%N,body (Some (-1954)) (Some (-591)) (Some 13),None);
(526%N,body (Some (-2671)) (Some (-591)) (Some 13),None);
(527%N,body (Some (-2080)) (Some (-590)) (Some 14),None);
(528%N,body (Some (-2080)) (Some (-590)) (Some 14),None);
(529%N,body (Some (-885)) (Some (-590)) (Some 14),None);
(530%N,body (Some (-6015)) (Some (-591)) (Some 13),None);
(531%N,body (Some (-4567)) (Some (-591)) (Some 13),None);
(532%N,body (Some (-6445)) (Some (-591)) (Some 13),None);
(533%N,body (Some (-2080)) (Some (-590)) (Some 14),None);
(534%N,body (Some (-6333)) (Some (-591)) (Some 13),None);
(535%N,body (Some (-1487)) (Some (-591)) (Some 13),None);
(536%N,body (Some (-7315)) (Some (-747)) (Some 7),None);
(537%N,body (Some (-2101)) (Some (-587)) (Some 16),None);
(538%N,body (Some 31) None None,None);
(539%N,body (Some (-1466)) (Some (-587)) (Some 16),None);
(540%N,body (Some (-148)) None None,None);
(541%N,body (Some (-467)) (Some (-780)) None,None);
(542%N,body (Some (-3315)) (Some (-590)) (Some 14),None);
(543%N,body (Some (-2678)) (Some (-590)) (Some 14),None);
(544%N,body (Some (-3476)) (Some (-590)) (Some 14),None);
(545%N,body (Some (-587)) (Some (-1739)) (Some 17),None);
(546%N,body (Some (-14251)) (Some (-590)) (Some 14),None);
(547%N,body (Some (-4629)) None (Some 13),None);
(548%N,body (Some (-5682)) (Some (-7251)) (Some 13),None);
(549%N,body (Some (-16873)) (Some (-591)) (Some 13),None);
(550%N,body (Some (-40600)) (Some (-590)) (Some 13),None);
(551%N,body (Some (-8919)) (Some (-591)) (Some 13),None);
(552%N,body (Some (-10097)) (Some (-590)) (Some 13),None);
(553%N,body (Some (-3640)) (Some (-590)) (Some 14),None);
(554%N,body (Some (-11441)) (Some (-591)) (Some 13),None);
(555%N,body (Some (-3639)) (Some (-590)) (Some 14),None);
(556%N,body (Some (-3640)) (Some (-590)) (Some 14),None);
(557%N,body (Some (-1788)) (Some (-590)) (Some 14),None);
(558%N,body (Some (-8044)) (Some (-591)) (Some 13),None);
(559%N,body (Some (-2079)) (Some (-590)) (Some 14),None);
(560%N,body (Some (-5904)) (Some (-588)) (Some 16),None);
(561%N,body (Some (-6187)) (Some (-868)) (Some 21),None);
(562%N,body (Some (-2080)) (Some (-590)) (Some 14),None);
(563%N,body (Some (-6188)) (Some (-869)) (Some 20),None);
(564%N,body (Some (-1787)) (Some (-590)) (Some 14),None);
(565%N,body (Some (-5727)) (Some (-4401)) (Some 14),None);
(566%N,body (Some (-13227)) (Some (-591)) (Some 13),None);
(567%N,body (Some (-17042)) (Some (-591)) (Some 13),None);
(568%N,body (Some (-2080)) (Some (-590)) (Some 14),None);
(569%N,body (Some (-7127)) (Some (-591)) (Some 13),None);
(570%N,body (Some (-12208)) (Some (-591)) (Some 13),None);
(571%N,body (Some (-6318)) (Some (-590)) (Some 14),None);
(572%N,body (Some 7) None None,None);
(573%N,body (Some (-2084)) (Some (-590)) (Some 14),None);
(574%N,body (Some (-3146)) (Some (-591)) (Some 13),None);
(575%N,body (Some (-5789)) (Some (-590)) (Some 14),None);
(576%N,body (Some (-3747)) (Some (-591)) (Some 13),None);
(577%N,body (Some (-3936)) (Some (-590)) (Some 14),None);
(578%N,body (Some (-2375)) (Some (-590)) (Some 14),None);
(579%N,body (Some (-2375)) (Some (-590)) (Some 14),None);
(580%N,body (Some (-2375)) (Some (-590)) (Some 14),None);
(581%N,body (Some (-2375)) (Some (-590)) (Some 14),None);
(582%N,body (Some (-3646)) (Some (-590)) (Some 14),None);
(583%N,body (Some (-2375)) (Some (-590)) (Some 14),None);
(584%N,body (Some (-17870)) (Some (-1601)) (Some 14),None);
(585%N,body (Some (-592)) (Some (-2071)) (Some 24),None);
(586%N,body (Some (-3950)) (Some (-590)) (Some 14),None);
(587%N,body None (Some (-590)) (Some 14),None);
(588%N,body (Some (-56186)) (Some (-589)) (Some 14),None);
(589%N,body (Some (-602)) None (Some 15),None);
(590%N,body (Some (-625)) (Some (-5846)) (Some 7),None);
(591%N,body (Some (-6623)) (Some (-4688)) (Some 15),None);
(592%N,body (Some (-6195)) (Some (-4396)) (Some 17),None);
(593%N,body (Some (-11820)) (Some (-1582)) (Some 26),None);
(594%N,body (Some (-5440)) (Some (-4554)) (Some 7),None);
(595%N,body (Some (-1040)) (Some (-1354)) (Some 7),None);
(596%N,body (Some (-17666)) (Some (-2181)) (Some 21),None);
(597%N,body (Some (-573)) None (Some 15),None);
(598%N,body (Some (-623)) (Some (-3316)) (Some 7),None);
(599%N,body (Some (-1224)) (Some (-3600)) (Some 16),None);
(600%N,body (Some (-308)) (Some (-4735)) (Some 7),None);
(601%N,body (Some (-5520)) (Some (-1034)) (Some 7),None);
(602%N,body (Some (-472)) (Some (-2423)) (Some 7),None);
(603%N,body (Some (-20365)) (Some (-612)) (Some 7),None);
(604%N,body (Some 18) None None,None);
(605%N,body (Some (-6042)) (Some (-2021)) (Some 7),None);
(606%N,body (Some (-21157)) (Some (-302)) (Some 7),None);
(607%N,body (Some (-29783)) (Some (-459)) (Some 7),None);
(608%N,body (Some (-42465)) (Some (-5427)) (Some 15),None);
(609%N,body (Some 23) None None,None);
(610%N,body (Some (-1786)) (Some (-2887)) (Some 15),None);
(611%N,body (Some (-1517)) None (Some 18),None);
(612%N,body (Some (-2991)) (Some (-1563)) (Some 37),None);
(613%N,body (Some (-136)) (Some (-1780)) (Some 7),None);
(614%N,body (Some (-13678)) (Some (-1598)) (Some 17),None);
(615%N,body (Some (-22058)) (Some (-1596)) (Some 19),None);
(616%N,body (Some (-7369)) (Some (-301)) (Some 7),None);
(617%N,body (Some (-33740)) (Some (-589)) (Some 14),None);
(618%N,body (Some (-40471)) (Some (-589)) (Some 14),None);
(619%N,body (Some (-1753)) (Some (-1594)) (Some 40),None);
(620%N,body (Some (-1835)) None (Some 18),None);
(621%N,body (Some (-36633)) (Some (-590)) (Some 14),None);
(622%N,body (Some (-35157)) (Some (-590)) (Some 14),None);
(623%N,body (Some (-30799)) (Some (-590)) (Some 14),None);
(624%N,body (Some (-30804)) (Some (-590)) (Some 14),None);
(625%N,body (Some (-7736)) (Some (-1309)) (Some 17),None);
(626%N,body (Some (-149)) (Some (-1628)) (Some 7),None);
(627%N,body (Some (-155)) None None,None);
(628%N,body (Some (-156)) None None,None);
(629%N,body (Some (-155)) None None,None);
(630%N,body (Some (-863)) None (Some 7),None);
(631%N,body (Some (-6670)) None (Some 7),None);
(632%N,body (Some (-149)) (Some (-1628)) (Some 7),None);
(633%N,body (Some 44) None None,None);
(634%N,body (Some (-4373)) None (Some 27),None);
(635%N,body (Some (-958)) None None,None);
(636%N,body (Some (-478)) None None,None);
(637%N,body (Some (-956)) None None,None);
(638%N,body (Some (-617)) None (Some 7),None);
(639%N,body (Some (-1984)) None (Some 21),None);
(640%N,body (Some (-472)) None (Some 7),None);
(641%N,body (Some (-5202)) (Some (-1587)) (Some 21),None);
(642%N,body (Some (-536)) None (Some 14),None);
(643%N,body (Some (-1172)) None (Some 22),None);
(644%N,body (Some (-859)) None (Some 32),Some (body (Some (-862)) None (Some 29)));
(645%N,body (Some (-583)) None (Some 1109),None);
(646%N,body (Some (-1011)) None (Some 681),None);
(647%N,body (Some (-729)) None (Some (-125)),None);
(648%N,body (Some 28) None None,None);
(649%N,body (Some 20) None None,None);
(650%N,body (Some (-591)) None (Some 24),None);
(651%N,body (Some (-843)) None (Some 35),None);
(652%N,body (Some (-6399)) None (Some 43),None);
(653%N,body (Some (-588)) None (Some 24),None);
(654%N,body (Some (-7653)) None (Some 552),None);
(655%N,body (Some (-577)) (Some (-19359)) (Some 35),None);
(656%N,body (Some (-1637)) (Some (-582)) (Some 22),None);
(657%N,body (Some (-149)) (Some (-1628)) (Some 7),None);
(658%N,body (Some (-1108)) None (Some 14),None);
(659%N,body (Some (-1172)) None (Some 22),None);
(660%N,body (Some (-591)) None (Some 18),None);
(661%N,body (Some 284) None (Some 1165),Some (body (Some 281) None (Some 1162)));
(662%N,body (Some 148) None (Some 1029),None);
(663%N,body (Some 128) None (Some 1009),None);
(664%N,body (Some (-864)) None (Some 38),None);
(665%N,body (Some (-2647)) None (Some 28),None);
(666%N,body (Some (-2746)) None (Some 1105),None);
(667%N,body (Some (-471)) None (Some 7),None);
(668%N,body (Some (-4287)) (Some (-1597)) (Some 17),None);
(669%N,body (Some (-4289)) (Some (-1599)) (Some 16),None);
(670%N,body (Some (-146)) (Some (-2519)) (Some 882),None);
(671%N,body (Some (-753)) (Some (-2041)) (Some 428),None);
(672%N,body (Some (-469)) None (Some 7),None);
(673%N,body (Some (-469)) None (Some 7),None);
(674%N,body (Some (-470)) None (Some 7),None);
(675%N,body (Some (-469)) None (Some 7),None);
(676%N,body (Some (-632)) None None,None);
(677%N,body (Some (-626)) None None,None);
(678%N,body (Some (-1565)) None (Some 17),None);
(679%N,body (Some (-1535)) None (Some 18),None);
(680%N,body (Some (-5503)) None (Some 18),None);
(681%N,body (Some (-789)) None None,None);
(682%N,body (Some (-25570)) (Some (-1587)) (Some 19),None);
(683%N,body (Some (-2633)) (Some (-4065)) (Some 23),None);
(684%N,body (Some (-14384)) (Some (-1584)) (Some 29),None);
(685%N,body (Some (-11869)) (Some (-1570)) (Some 22),None);
(686%N,body (Some (-2041)) None (Some 18),None);
(687%N,body (Some (-1536)) None (Some 18),None);
(688%N,body (Some (-470)) None (Some 7),None);
(689%N,body (Some (-471)) None (Some 7),None);
(690%N,body (Some (-465)) None (Some 737),None);
(691%N,body (Some (-17432)) (Some (-1600)) (Some 16),None);
(692%N,body (Some (-2292)) (Some (-4174)) (Some 21),None);
(693%N,body (Some (-64877)) (Some (-1598)) (Some 18),None);
(694%N,body (Some (-4585)) (Some (-1910)) (Some 17),None);
(695%N,body (Some (-3829)) None (Some 18),None);
(696%N,body (Some (-8635)) (Some (-11940)) (Some 18),None);
(697%N,body (Some (-2156)) None (Some 26),None);
(698%N,body (Some (-6649)) (Some (-1600)) (Some 16),None);
(699%N,body (Some (-5749)) (Some (-1599)) (Some 16),None);
(700%N,body (Some (-15373)) (Some (-1914)) (Some 16),None);
(701%N,body (Some (-12399)) (Some (-583)) (Some 21),None);
(702%N,body (Some (-11498)) (Some (-582)) (Some 22),None);
(703%N,body (Some (-20112)) (Some (-1313)) (Some 22),None);
(704%N,body (Some 7644) (Some (-1626)) (Some 7),None);
(705%N,body (Some (-152)) None None,None);
(706%N,body (Some (-146)) None None,Some (body (Some (-146)) None None));
(707%N,body (Some (-317)) None None,None);
(708%N,body (Some 40) None None,None);
(709%N,body (Some 46) None None,None);
(710%N,body (Some (-610)) None (Some 14),None);
(711%N,body (Some (-402)) None (Some 14),None);
(712%N,body (Some (-583)) None (Some 20),None);
(713%N,body (Some (-764)) None (Some (-140)),None);
(714%N,body (Some (-15217)) None (Some 41),Some (body (Some (-15220)) None (Some 38)));
(715%N,body (Some (-15371)) None (Some (-113)),None);
(716%N,body (Some (-15341)) None (Some (-83)),None);
(717%N,body (Some (-15371)) None (Some (-113)),None);
(718%N,body (Some 17) None None,Some (body (Some 17) None None));
(719%N,body (Some (-297)) None (Some 7),None);
(720%N,body (Some (-586)) None (Some 20),None);
(721%N,body (Some (-16380)) None (Some 14),None);
(722%N,body (Some (-422)) None (Some 7),None);
(723%N,body (Some (-15660)) None (Some 14),Some (body (Some (-15663)) None (Some 11)));
(724%N,body (Some (-16233)) None (Some 14),None);
(725%N,body (Some 245) None (Some 7),None);
(726%N,body (Some (-4173)) None (Some 22),None);
(727%N,body (Some (-918)) None (Some 18),None);
(728%N,body (Some (-21678)) None (Some 23),None);
(729%N,body (Some (-1566)) None (Some 15),None);
(730%N,body (Some (-1567)) None (Some 15),None);
(731%N,body (Some 57) None None,None);
(732%N,body (Some (-134)) None None,None);
(733%N,body (Some (-576)) None (Some 30),None);
(734%N,body (Some (-1716)) None (Some 60),None);
(735%N,body (Some (-1300)) None (Some 60),None);
(736%N,body (Some (-1693)) None (Some 35),None);
(737%N,body (Some (-1875)) None (Some (-99)),None);
(738%N,body (Some (-831)) None (Some 35),None);
(739%N,body (Some (-50098)) None (Some 68),None);
(740%N,body (Some (-33380)) None (Some 41),None);
(741%N,body (Some (-1525)) None (Some 41),None);
(742%N,body (Some (-30941)) None (Some 47),None);
(743%N,body (Some (-80657)) None (Some 41),None);
(744%N,body (Some (-6790)) (Some (-1598)) (Some 18),None);
(745%N,body (Some (-16086)) None (Some 28),None);
(746%N,body (Some (-1566)) None (Some 15),None);
(747%N,body (Some (-1567)) None (Some 15),None);
(748%N,body (Some (-3957)) None (Some 15),None);
(749%N,body (Some (-6016)) None (Some 17),None);
(750%N,body (Some (-4768)) None (Some 17),None);
(751%N,body (Some (-5953)) None (Some 16),None);
(752%N,body (Some (-470639)) (Some (-1597)) (Some 17),None);
(753%N,body (Some (-8865)) (Some (-1599)) (Some 16),None);
(754%N,body (Some (-651178)) (Some (-1599)) (Some 16),None);
(755%N,body (Some (-1566)) None (Some 15),None);
(756%N,body (Some (-6109)) None (Some 15),None);
(757%N,body (Some (-8637)) (Some (-1601)) (Some 15),None);
(758%N,body (Some (-1452443)) (Some (-1597)) (Some 17),None);
(759%N,body (Some (-1452602)) (Some (-1756)) (Some (-142)),None);
(760%N,body (Some (-8101)) None (Some 16),None);
(761%N,body (Some (-2557123)) (Some (-1599)) (Some 16),None);
(762%N,body (Some (-258671)) None (Some 16),None);
(763%N,body (Some (-12962)) (Some (-1600)) (Some 16),None);
(764%N,body (Some (-21648)) (Some (-1886)) (Some 15),None);
(765%N,body (Some (-18524332)) (Some (-1598)) (Some 16),None);
(766%N,body (Some 100) None None,None);
(767%N,body (Some (-305)) None None,None);
(768%N,body (Some (-1566)) None (Some 15),None);
(769%N,body (Some (-1145)) None (Some 24),None);
(770%N,body (Some (-183618)) None (Some 53),None);
(771%N,body (Some (-2442)) None (Some 32),None);
(772%N,body (Some (-6751)) (Some (-1598)) (Some 18),None);
(773%N,body (Some (-48031)) None (Some 30),None);
(774%N,body (Some (-47979)) None (Some 26),Some (body (Some (-47982)) None (Some 23)));
(775%N,body (Some (-1362)) None (Some 16),None);
(776%N,body (Some (-93739)) (Some (-1599)) (Some 16),None);
(777%N,body (Some (-9111)) (Some (-1600)) (Some 15),Some (body (Some (-9114)) (Some (-1603)) (Some 12)));
(778%N,body (Some (-2333)) None (Some 15),None);
(779%N,body (Some (-293)) None None,None);
(780%N,body (Some (-1566)) None (Some 15),None);
(781%N,body (Some (-2300)) None (Some 7),None);
(782%N,body (Some (-523287)) (Some (-1599)) (Some 16),None);
(783%N,body (Some (-2597)) (Some (-3415)) (Some 18),None);
(784%N,body (Some (-6428)) (Some (-1598)) (Some 18),None);
(785%N,body (Some (-3785)) (Some (-1599)) (Some 16),None);
(786%N,body (Some (-122983)) (Some (-1600)) (Some 16),Some (body (Some (-122986)) (Some (-1603)) (Some 13)));
(787%N,body (Some (-1362)) (Some (-9918)) (Some 16),None);
(788%N,body (Some (-93433)) (Some (-1599)) (Some 16),None);
(789%N,body (Some (-8776)) (Some (-1600)) (Some 15),None);
(790%N,body (Some (-469459)) (Some (-1599)) (Some 16),None);
(791%N,body (Some (-669249)) (Some (-1597)) (Some 18),None);
(792%N,body (Some (-1520063)) (Some (-1588)) (Some 28),None);
(793%N,body (Some (-21582)) (Some (-1588)) (Some 28),None);
(794%N,body (Some (-748)) (Some (-3425)) (Some 18),None);
(795%N,body (Some (-95100)) None (Some 26),None);
(796%N,body (Some (-334593)) None (Some 67),None);
(797%N,body (Some (-417)) None (Some 7),None);
(798%N,body (Some (-97408)) (Some (-1599)) (Some 16),None);
(799%N,body (Some (-441087)) (Some (-1585)) (Some 21),None);
(800%N,body (Some (-214749)) (Some (-1598)) (Some 17),None);
(801%N,body (Some (-1090295)) (Some (-1599)) (Some 16),None);
(802%N,body (Some (-6549)) (Some (-1597)) (Some 19),None);
(803%N,body (Some (-369423)) (Some (-1600)) (Some 16),None);
(804%N,body (Some (-1468497)) (Some (-1599)) (Some 16),None);
(805%N,body (Some (-145)) (Some (-1909)) (Some 7),None);
(806%N,body (Some (-907)) (Some (-2510)) (Some 7),None);
(807%N,body (Some (-2123)) None (Some 17),None);
(808%N,body (Some (-18586684)) (Some (-1598)) (Some 18),None);
(809%N,body (Some 7354) (Some (-1913)) (Some 14),None);
(810%N,body (Some (-4494)) (Some (-1600)) (Some 16),None);
(811%N,body (Some (-5381)) (Some (-1599)) (Some 17),None);
(812%N,body (Some (-4494)) (Some (-1600)) (Some 16),None);
(813%N,body (Some (-5381)) (Some (-1599)) (Some 17),None);
(814%N,body (Some (-11787)) (Some (-1599)) (Some 17),None);
(815%N,body (Some (-3739)) (Some (-1600)) (Some 16),None);
(816%N,body (Some (-4052)) (Some (-1600)) (Some 16),None);
(817%N,body (Some (-9944)) (Some (-1600)) (Some 16),None);
(818%N,body (Some 6874) (Some 5430) (Some 6755),None);
(819%N,body (Some (-156)) None None,None);
(820%N,body (Some (-156)) None None,None);
(821%N,body (Some (-6909)) (Some (-298)) (Some 7),None);
(822%N,body (Some (-10087)) (Some (-298)) (Some 7),None);
(823%N,body (Some (-6909)) (Some (-298)) (Some 7),None);
(824%N,body (Some (-10087)) (Some (-298)) (Some 7),None);
(825%N,body (Some (-15279)) (Some (-298)) (Some 7),None);
(826%N,body (Some (-6153)) (Some (-298)) (Some 7),None);
(827%N,body (Some (-6466)) (Some (-298)) (Some 7),None);
(828%N,body (Some (-12358)) (Some (-298)) (Some 7),None);
(829%N,body (Some (-920)) None (Some 16),None);
(830%N,body (Some (-1312)) (Some (-1315)) (Some 22),None);
(831%N,body (Some (-7972)) (Some (-1318)) (Some 22),None);
(832%N,body (Some (-11272)) (Some (-582)) (Some 22),None);
(833%N,body (Some (-10750)) (Some (-1318)) (Some 22),None);
(834%N,body (Some (-10504)) (Some (-298)) (Some 7),None);
(835%N,body (Some (-4660)) None (Some 19),None);
(836%N,body (Some (-20386)) (Some (-4478)) (Some 27),None);
(837%N,body (Some (-2721)) (Some (-1027)) (Some 7),None);
(838%N,body (Some (-9441)) (Some (-1597)) (Some 17),None);
(839%N,body (Some (-2039)) (Some (-3751)) (Some 19),None);
(840%N,body (Some (-2765)) None (Some 19),None);
(841%N,body (Some (-475)) None None,None);
(842%N,body (Some (-3526)) None (Some 7),None);
(843%N,body (Some (-13280)) (Some (-2076)) (Some 19),None);
(844%N,body (Some (-1843)) None (Some 45),None);
(845%N,body (Some (-5787)) (Some (-1308)) (Some 17),None);
(846%N,body (Some (-1367)) (Some (-1308)) (Some 17),None);
(847%N,body (Some (-7697)) (Some (-1590)) (Some 17),None);
(848%N,body (Some (-29503)) (Some (-303)) (Some 7),None);
(849%N,body (Some (-1363)) (Some (-3998)) (Some 15),None);
(850%N,body (Some (-20415)) (Some (-1586)) (Some 21),None);
(851%N,body (Some (-1674)) None (Some 17),None);
(852%N,body (Some (-29055)) (Some (-1311)) (Some 15),None);
(853%N,body (Some (-28589)) (Some (-1882)) (Some 16),None);
(854%N,body (Some (-74375)) (Some (-1305)) (Some 21),None);
(855%N,body (Some (-156)) None None,None);
(856%N,body (Some (-156)) None None,None);
(857%N,body (Some (-3933)) None (Some 21),None);
(858%N,body (Some (-620)) (Some (-1170)) (Some 7),None);
(859%N,body (Some (-2466)) (Some (-1311)) (Some 15),None);
(860%N,body (Some (-68728)) (Some (-1596)) (Some 17),None);
(861%N,body (Some (-111064)) (Some (-1598)) (Some 15),None);
(862%N,body (Some (-18044)) (Some (-728)) (Some 40),None);
(863%N,body (Some (-259808)) (Some (-1596)) (Some 16),None);
(864%N,body (Some (-1048)) (Some (-1607)) (Some 15),None);
(865%N,body (Some (-41050)) (Some (-1598)) (Some 15),None);
(866%N,body (Some (-2437)) (Some (-1304)) (Some 19),None);
(867%N,body (Some (-448376)) (Some (-1299)) (Some 25),None);
(868%N,body (Some (-763365)) (Some (-1304)) (Some 22),None);
(869%N,body (Some (-985258)) (Some (-583)) (Some 20),None);
(870%N,body (Some (-985548)) (Some (-868)) (Some 14),None);
(871%N,body (Some (-985838)) (Some (-1153)) (Some 14),None);
(872%N,body (Some (-986128)) (Some (-1438)) (Some 14),None);
(873%N,body (Some (-986418)) (Some (-1723)) (Some 14),None);
(874%N,body (Some (-986708)) (Some (-2008)) (Some 14),None);
(875%N,body (Some (-986998)) (Some (-2293)) (Some 14),None);
(876%N,body (Some (-987288)) (Some (-2578)) (Some 14),None);
(877%N,body (Some (-3186)) (Some (-2861)) (Some 16),None)
] None.

Theorem guest_wtable_checked : check_wtable guest_kinds (Z.of_N 162) guest_wdata metered=true.
Proof. vm_compute; reflexivity. Qed.
 
Theorem guest_wentry_checked : wentry_ok 162 guest_wdata 0 0=true.
Proof. vm_compute; reflexivity. Qed.
End QdKg.

Module QdKh.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.

Import QaPC.

Import QbZ5.


Import QbE0 Qa6a Qbd8 QbH0 QbXc Qb4l QaZ9 QdKg.
Import ZArith.
Open Scope N_scope.


 
Lemma renamed_halts {c F} : halt_assum F c (fromAList metered).
Proof. eapply installed_halt_stub. rewrite lookup_fromAList. vm_compute. reflexivity. Qed.
Lemma word_flatten_finish {c F} (s:stackSem.state 64 c F) wr out :
code s=fromAList metered -> word_outcome wr out ->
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

Local Opaque metered.
Definition weighted_entry_rate (c F:Type) (cost:work 64->N) (R B:N) : Prop :=
forall (s1:stackSem.state 64 c F) r s2 t1 out,
code s1=fromAList metered ->
(forall i,FST(SND(compile_oracle s1 i))=[]) -> evaluate(Call None (inl 0) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc 0 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ lab_weight cost (labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.

Theorem guest_weighted_entry_table {c F} W R d B :
check_wtable W (Z.of_N R) d metered=true -> wentry_ok R d 0 B=true ->
weighted_entry_rate c F (kind_cost W) R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact (weighted_entry_all W R d metered B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.

 
Theorem guest_weighted_entry_tight {c F} : weighted_entry_rate c F (kind_cost guest_kinds) 162 0.
Proof. exact (guest_weighted_entry_table guest_kinds 162 guest_wdata 0 guest_wtable_checked guest_wentry_checked). Qed.

Theorem stack_to_lab_at_weight {c F} cost R B (s:stackSem.state 64 c F) (t:labSem.state 64 c F) limit out :
weighted_entry_rate c F cost R B ->
code s=fromAList metered -> (forall i,FST(SND(compile_oracle s i))=[]) ->
state_rel s t -> loc_to_pc 0 0 (labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit /\ evaluate(Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ word_outcome wr out) ->
exists ticks u, labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
lab_weight cost (labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start (fuel & wr & v & bound & exec & result).
destruct (rate (set_clock fuel s) _ v (labSem.set_clock fuel t) out cod empty exec
(state_rel_with_clock fuel s t related) start (word_flatten_finish (set_clock fuel s) wr out cod result))
as (ticks & u & run & trace & total).
exists ticks,u. split;[exact run|].
change (lab_weight cost (labSem.set_clock ticks t)<=R*(fuel-clock v)+B) in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End QdKh.

Module QdKi.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qboe QS9 Qa9N Qo0 Qak Qhx Qa0a Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbqY QbpQ.

Import QbDk Qa6a Qbd8 QbH0 QbRC QcCs QbJs QdKh Qb61.
Definition renamed_run input ms out fuel : Prop := exists wr v,
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ word_outcome wr out.
Definition covered_starts (P:_ -> _ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> P input ms out.
Definition renamed_run_budget limit : Prop :=
covered_starts (fun input ms out=>exists fuel,fuel<=limit /\ renamed_run input ms out fuel).

 
Definition native_rate x y : Prop := forall input ms out fuel,
target_state_rel riscvTarget bootstrapEndpoint ms -> renamed_run input ms out fuel -> native_halts input ms (x*fuel+y).

Theorem certificate_at_native_rate x y limit : native_rate x y -> renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (23077+(x*limit+y))) (finite (23077+(x*limit+y))).
Proof.
intros rate runs. apply finite_of_native_halts;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct (runs input gas out events src covered ms R) as (fuel & bound & run).
apply (native_halts_mono input ms (x*fuel+y));[|exact (rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.



 
Theorem weighted_native_rate cost R B : guest_covered cost=true ->
weighted_entry_rate lab_to_target.config HostMemory cost R B -> native_rate R B.
Proof.
intros checked rate input ms out fuel Rel (wr & v & run & outcome).
destruct (stack_to_lab_at_weight cost R B (named_start input ms) (guest_lab_start input ms) fuel out rate eq_refl (fun _=>eq_refl)
(named_start_related input ms) (named_entry_location input ms)
(ex_intro _ fuel (ex_intro _ wr (ex_intro _ v (conj (N.le_refl _) (conj run outcome))))))
as (ticks & u & exec & total).
exact (native_halts_mono input ms _ _ total (weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.

Theorem guest_native_rate : native_rate 162 0.
Proof. exact (weighted_native_rate (kind_cost guest_kinds) 162 0 guest_kinds_cover guest_weighted_entry_tight). Qed.

 
Definition weighted_score limit := 23077+(162*limit+0).
Theorem weighted_run_certificate limit : renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (weighted_score limit)) (finite (weighted_score limit)).
Proof. exact (certificate_at_native_rate 162 0 limit guest_native_rate). Qed.
End QdKi.

Module Qc5U.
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
Import Qb60.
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
End Qc5U.

Module Qc5V.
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
Import Qb60.
Definition approved:=List.forallb (fun t=>checked_func idx (fst t) (snd t)) ds.
Eval vm_compute in List.map fst (List.filter (fun t=>negb(checked_func idx (fst t) (snd t)))ds).
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
End Qc5V.

Module QdKj.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiQ QaGF.



Import FrontendWords.
Import QaPC QbgS.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa0a Qbn9.



Import QbqW QbqX.

Import stackSem.
Import Qbuh Qbui Qboa ExactAllocation.

Import Qbxu QaGG Qbxv AllocationInit Qbxw.



Import QaM2 QbBc.



Import Qa7U.
 
Import QbiR Qb6Z QbZR.
Import QaZ9 QaUd QbgO QaRq.
Lemma metered_entries : allocation_entries QaUd.raw=true.
Proof. vm_compute;reflexivity. Qed.
Theorem stack_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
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
destruct (QbZR.priced_entry ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
measured_valid eq_refl (conj run (conj ok (comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (extra<=k+10) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.


Theorem guest_half_entry {c} (t : stackSem.state 64 c HostMemory) k r u :
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->
exists fuel v, 2*fuel<=3*k /\ stackSem.evaluate (stackLang.Call None (inl first_name) None,
stackSem.set_clock fuel (stackSem.set_code (fromAList QaUd.raw) t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok. rewrite <- QaUd.raw_eq.
eapply Qc5U.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof QaUd.approved_ok as G.
unfold QaUd.approved in G;rewrite List.forallb_forall in G.
exact (G (d,p) H).
Qed.
Theorem raw_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=3*n+15 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList QaUd.raw) t))=(OPTION_MAP gc.compile_result wr,v) /\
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
let allocated:=wordSem.set_code (fromAList measured_words) w in
stackSem.code t=fromAList ds ->
let raw:=stackSem.set_code (fromAList QaUd.raw) t in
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
let allocated:=wordSem.set_code (fromAList measured_words) w in
let oracle := (I ## (MAP (@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init guest_names (fromAList measured_removed) rename_oracle s in
let before := stack_removeProof.make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList QbgO.allocated) removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle QbgO.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList metered -> compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=3*n+15+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set (raw:=stack_allocProof.make_init guest_data_conf (fromAList QaUd.raw) co before).
assert (CI:stack_allocProof.CI (stackSem.compile before) guest_data_conf raw).
{ apply allocation_invariant;[apply allocation_entries_sound,metered_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply initialized_bitmap_bound;[exact D|exact P]]. }
assert (restore:stack_allocProof.tr (stackSem.compile before) (gc_fun before) guest_data_conf (regs raw) raw=before).
{ apply allocation_reconstruct; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold guest_data_conf;rewrite QbgO.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert (raw_eq:set_code (fromAList QaUd.raw) t=raw).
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
End QdKj.

Module QcrT.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qboe QS9 Qa9N Qo0 Qak Qhx Qa0a Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbiR.

Import QbqY QbJw QbpQ QbDk QblA.


 
Import QbJs Qb61 QdKi QbgP Qb62 QcIu QaRq QdKj.
Definition word_inputs n : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
optimized_budget (compiled_word_start input ms) out events n.
Theorem word_renamed_runs : forall n,word_inputs n -> renamed_run_budget (3*n+15+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize (cost input gas out events src covered ms R).
set (w:=compiled_word_start input ms).
assert (restored:wordSem.set_code (fromAList measured_words) w=compiled_word_start input ms) by reflexivity.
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
- change (state_rel.state_rel ac CompilerConfig.regs 0 0 (wordSem.set_code (fromAList measured_words) w) (compiled_stack_start input ms) [] 0).
exact (eq_ind_r (fun a=>state_rel.state_rel ac CompilerConfig.regs 0 0 a (compiled_stack_start input ms) [] 0) (installed_word_stack_relation input ms R) restored).
- exact (eq_ind_r (fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location) safe restored).
- rewrite restored. exact cost.
Qed.

Definition word_quote n:=23077+(162*(3*n+15+1)+0).
Theorem metered_word_certificate n:word_inputs n ->
Certificate(with_budget baselineSubmission(word_quote n))(finite(word_quote n)).
Proof. intro H;exact(weighted_run_certificate _ (word_renamed_runs _ H)). Qed.
End QcrT.

Module QcrU.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qcgs QaUd QaRq QbJs QbgP QcrS Qb62 Qc5S.
Import Qb4k Qb4m Qcc3 QbsH.
Import QdKe QcrR Qc5T QcIu QcrT.
Import crep_to_loopProof.
Import QbgS Qboe Qa9N QS9.
Import Challenge NatE.
Import BaselineCertificate.
Import crep_to_loop.
Import Qa0a.
Import SourceDeclarations Observations SubmissionModel.
Import pan_to_wordProof.
Definition metered_initial input mem k target_mem :=
let s:=guest_loop_initial input mem k target_mem in
@loopSem.mk_state 64 HostMemory (loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s) k (fromAList charged_loops)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList charged_loops)(fromAList front_words).
Proof.
intros i args p L;split.
- rewrite <-charged_front;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY (fun f => ALL_DISTINCT (fst (snd f))) charged_loops) by (vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem (w : wordSem.state 64 c HostMemory) len :
let s:=metered_initial input mem (wordSem.clock w) (wordSem.memory w) in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP (wordSem.store w) stackLang.CurrHeap=Some (Word (loopSem.base_addr s)) ->
FLOOKUP (wordSem.store w) stackLang.HeapLength=Some (Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList front_words -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad; discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code (fromAList front_words) (compiled_word_start input ms).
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
(metered_initial input installed_pan_memory (wordSem.clock w) (wordSem.memory w)) w.
Proof.
intros w;apply (guest_word_state_rel _ _ _ (n2w 1944059904*bytes_in_word)%w).
all: pose proof (initial_fields stack_oracle (allocated_start input ms)) as (Md & Sd & Sm & St).
- change (stackSem.mdomain (guest_raw_input stack_oracle (allocated_start input ms))=crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
rewrite Md,(proj1 (proj2 (installed_heap input ms R)));apply installed_crep_domain.
- change (stackSem.sh_mdomain (guest_raw_input stack_oracle (allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1 (proj2 (proj2 (installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change (stackSem.be (compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps QaUd.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps QaUd.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
Import GasLimit.
Import Submission.
Import Qo0.
Definition loop_bound input mem target_mem out events cap:Prop:=forall start_clock:N,
exists fuel r u, fuel<=cap /\
loopSem.evaluate (loopLang.Call None (Some first_name) [] None,loopSem.set_clock fuel (metered_initial input mem start_clock target_mem))=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Theorem word_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (metered_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
loop_bound input mem (wordSem.memory w) out events cap ->
exists k r u, k<=cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k w)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros M T R ret price.
destruct (price (wordSem.clock w)) as (k & r & u & B & E & O & obs).
set (s:=metered_initial input mem (wordSem.clock w) (wordSem.memory w)) in *.
assert (ok : r<>Some loopSem.Error) by (intros ->; exact O).
assert (locals_ok : loop_to_wordProof.locals_rel (@LN N) (loopSem.locals (loopSem.set_clock k s)) (wordSem.locals (wordSem.set_clock k w))).
{ split; [split; [intros; exact Logic.I|intros x y [Hx _]; destruct Hx]|].
split; intros ? ? bad; discriminate. }
destruct (loop_to_wordProof.compile_correct (loopLang.Call None (Some first_name) [] None) (loopSem.set_clock k s)
r u (wordSem.set_clock k w) LN (Loc 1 0) (0,0)) as (v & wr & run & ff & post).
{ split. { exact E. } split. { exact ok. } split. { apply loop_to_wordProof.state_rel_with_clock,R. }
split. { exact locals_ok. } split. { exact ret. } split. { vm_compute; intuition congruence. }
split; [discriminate|intros x Hx; destruct Hx]. }
exists k,wr,v; split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as [[vs|exc|bn|cn| |f|]|]; try contradiction; cbn [loop_outcome] in O.
- destruct post as (_ & -> & _); split; [reflexivity|exact O].
- subst wr; exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (metered_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList front_words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
loop_bound input mem (wordSem.memory w) out events cap ->
exists k r u, k<=cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k (wordSem.set_code (fromAList measured_words) w))=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced.
destruct (word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced)
as (k & r & u & budget & run & answer & events_ok).
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (Qc5T.optimized_word_run _ _ _ _ w first_name k r u WordPipeline.word_pipeline_eq (proj1 measured_memory_conventions) (proj2 measured_memory_conventions) code stack gc run ok)
as (v & compiled & clk & trace & depth).
exists k,r,v; split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.

Definition loop_inputs cap:=forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall target_mem,
mem_rel installed_pan_memory target_mem (crepSem.memaddrs (guest_crep_initial input installed_pan_memory)) ->
loop_bound input installed_pan_memory target_mem out events cap.
Theorem clock_word_inputs C : loop_inputs C -> word_inputs C.
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize (cost input gas out events src covered).
set (w:=unoptimized_word_start input ms).
assert (ret:lookup 0 (wordSem.locals w)=Some (Loc 1 0)).
{ change (lookup 0 (insert 0 (@Loc 64 1 0) LN)=Some(Loc 1 0));rewrite lookup_insert; destruct (decide (0=0));congruence. }
assert (gc:word_simpProof.gc_fun_const_ok (wordSem.gc_fun w)).
{ change (@word_simpProof.gc_fun_const_ok 64 (word_gcFunctions.word_gc_fun guest_data_conf));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert (restored:wordSem.set_code (fromAList measured_words) w=compiled_word_start input ms) by reflexivity.
rewrite <- restored. exact (optimized_run_at_clock input installed_pan_memory w out events C installed_pan_agreement
(installed_memory_relation input ms R) (installed_loop_relation input ms R) ret eq_refl eq_refl gc (cost _ (installed_memory_relation input ms R))).
Qed.
End QcrU.

Module QcrV.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QcIp.
Definition guest_entry_grade input mem k := crep_steps (crepLang.Call None (strlit "main") [])
(priced_crep_state (crepSem.set_clock k (guest_crep_initial input mem))).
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
End QcrV.

Module QdKk.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QaMm.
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
End QdKk.

Module QdKl.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QdKk.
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
End QdKl.

Module QdKm.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiQ QaGF.



Import FrontendWords.
Import QaPC QbgS.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa0a Qbn9.



Import QbqW QbqX.

Import stackSem.
Import Qbuh Qbui Qboa ExactAllocation.

Import Qbxu QaGG Qbxv AllocationInit Qbxw.



Import QaM2 QbBc.



Import Qa7U.
 
Import QbiR Qb6Z QbZR.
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
destruct (QbZR.priced_entry ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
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
eapply Qc5U.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof Qc5V.approved_ok as G.
unfold Qc5V.approved in G;rewrite List.forallb_forall in G.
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
End QdKm.

Module QdKn.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qboe QS9 Qa9N Qo0 Qak Qhx Qa0a Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbiR.

Import QbqY QbJw QbpQ QbDk QblA.


 
Import Qb4k Qb4m Qcc3 Qbm9 QdKm.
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
End QdKn.

Module QcIv.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiQ QaGF.



Import FrontendWords.
Import QaPC QbgS.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa0a Qbn9.



Import QbqW QbqX.

Import stackSem.
Import Qbuh Qbui Qboa ExactAllocation.

Import Qbxu QaGG Qbxv AllocationInit Qbxw.



Import QaM2 QbBc.



Import Qa7U.

Import QbiR QbsH Qb4j QcCq.

 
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
pose proof (QdKl.guest_entry_grade_bound _ _ _ _ _ E ok) as grade.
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
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qboe QS9 Qa9N Qo0 Qak Qhx Qa0a Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbiR.

Import QbqY QbJw QbpQ QbDk QblA.



Import Qb4k Qb4m Qcc3 QbsH.

 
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

Import QdKn.
End QcIv.

Module Qc5W.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbsH Qb4j.
Import QcrR Qc5P QcrU QbcX QbiL QcrV.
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

Import Qbe0 QcrT QcIv.
Lemma charged_inputs cap :covered_clock cap -> loop_inputs (29*SUC cap).
Proof.
intros P input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct (crep_run_at_clock input installed_pan_memory out events cap installed_pan_agreement price src) as (q & v & E & O & _).
assert (noerr:q<>Some crepSem.Error) by (intros ->; exact O).
pose proof (QcrV.guest_entry_grade_bound _ _ _ _ _ E noerr) as grade.
destruct (loop_run_at_clock input installed_pan_memory target_mem out events cap base installed_pan_agreement T price src)
as (extra & r & u & bound & run & outcome & trace).
exists (SUC cap+extra),r,u. split; [clear -bound grade; cbn zeta in *; lia|auto].
Qed.


Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import QS9 Qa9N.
Import GasLimit.
Import Submission.
Import Qo0.
End Qc5W.

Module QdKo.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QaMZ.
 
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
End QdKo.

Module QcrW.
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
Import QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QaiS QatG QbqZ Qa9x.
Import QbeX.
Import QbgJ QaLJ QgF QyE QaA4 QJU Q9r Qa9V QanP QalP QJw QJ QwY.
Import Qbxi QatZ QL4 QbiY QbgZ QbQ Qba QbbB QaM Qbp QbBr QbiZ Qbi0 Qbc7 Q4G QtU QaLT Qa7X Qat Qfn Qf4 QaYU Qa9U QbbC QdG QrL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

 
Import QbZc Qa6t QdKo.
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
Lemma parse_work {F}(s:state 64 F)n:mapped s ->has_word s(strlit "n")(n2w n) ->n<=256 ->Qf4.work_at s header_loop_setup parse_grade.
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
End QcrW.

Module QdKp.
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
Import QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QaiS QatG QbqZ Qa9x.
Import QbeX.
Import QbgJ QaLJ QgF QyE QaA4 QJU Q9r Qa9V QanP QalP QJw QJ QwY.
Import Qbxi QatZ QL4 QbiY QbgZ QbQ Qba QbbB QaM Qbp QbBr QbiZ Qbi0 Qbc7 Q4G QtU QaLT Qa7X Qat Qfn Qf4 QaYU Qa9U QbbC QdG QrL.
Import QaEb QbZc QaMZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import Qbbi.
Import QBv QrX Qsa Qwv QFC QDl QbJb.
Import QbJc.

Definition fast_static f:=if bool_decide(f=strlit "validate_headers") then Some QcrW.headers_price else if bool_decide(f=strlit "header_hash") then normal_lookup header_table f else blob_static f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") then Some vh else
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f]) else option_map static_cost (fast_static f).
Definition fast_pending vh si ph eb (f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes") then vh else pending_price si ph eb f.
 
Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+QcrW.headers_price.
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
rewrite L in D;injection D as _ <- _;pose proof(QcrW.headers_work F)as H;rewrite QcrW.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(header_table_sound F _ _ _ _ _ D).
- exact(blob_static_sound F _ _ _ _ _ D).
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
End QdKp.

Module QdKq.
Import QaJe.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.

Import QaRE QbkW QaND Qayl Qauu QaEJ.


Import QatE QaYz QaoN Qbll Qau.


Import QbeI QgB.
Import QbZg QcG Qhv QaM Qd0 QcR QaF QaO.
Local Abbreviation row:=QarH.bloom_log_row.
Local Abbreviation rows:=QarH.bloom_rows.

Import QcfJ Q4G Qf4 QFB QL3 Q3G QaEb QbAP QuS.
Import QbZs Qc4n QcHj.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->block_bloom_layout s logs(receipt_source front out) ->
log_count_at s logs<=31457280 ->
Qf4.work_at s (function_body guestFn_logs_bloom) 41000000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=41000000000000000000000-2000000).
assert(Q:Qf4.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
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
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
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
End QdKq.

Module QcrX.
Import Qaaz.
Import QXT QCR.
Import QVw.
Import Qac.
Import QvJ.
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
Import Qbj QcA QCR Qby Qd4 Qas QuI QT Qah Qcf Qbl QabA QQ Qac2 Qaf QJ Qvh Qhy QG Qav2 Qaz Qp0 QqW Qpp QoA Q8N Qgz.
Import QXz.
Import QX4 QauV Qmb Ql2 QnG Qad.
Import QTy QaX QXT.
Import QaFX Qaap Qaw Qae Qse Qag7 Qsu.
Import QLA QUq QTI QUg Qsf Qj5 Qln QMX QMi QPF Q3D QEL QqH QGA.
Import Qa3 QIr Qa2 Qt5 QNh QN QKm QamW QaJ QbW QbK.
Import Qafz QVv Qyl Qtx Qth Qto Q3A Qds QdI QaQ Qar.
Import Qcw.
Import QyK.
Import Qra QaBU QaDA Qauc QaEH QaLF QaAZ Qsb Qaa6 QP4 Qalg Q2S Qav9 Qazt QahQ Qa2u QanZ.
Import QHW QGB QoO Qis Qh5 QuA.
Import Qxs.
Import QgM.
Import QuF.
Import QwI.
Import Qq9.
Import QY QZ Qam.
Import HostMemory.
Import QJu QJs.
Import QRq QIi.
Import Ql2.
Import Qq6.
Import QlH QHx Qwh QnG QvD.
Import QQf QO7 Qvh QyK Qse QHF QbE.
Import QPw.
Import QRf QRg Qtx Qyl.
Import QGB.
Import QQU QnI.
Import QFY.
Import Qq9 Qoa Qdi QkB Qxs QpM Qua QqC Qus QvN Qth QoA.



Import QJc QOP QP2 Qhy Qn9 QdI.


Import QDU QPW QQH QPn.
Import QPH QRO.
Import QOQ.
Import QLy QLU QPG QMY QOY.
Import Qaw QMq QCR QQS QuI Qbl QBU Qrt QvJ Qto Qa7 QkA Qzj QQ8 QAk Qp0 QqW Qpp Qsu QdJ.
Import QK9 QE0 QF1.
Import QO0.
Import QSl Qiz QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq QUj.
Import QX4.


Import QuA.
Import QYD.

Import QIr.
Import QgM.

Import Q0d.
Import Q0c QKm.

Import Qt5.
Import Qrx QBS QaQ.
Import Q0e QUU QTg Qiq.
Import Q0s.
Import QTy Qaa5 Qac7 QP3 QFQ Q3D QEL Qh5.
Import QamH Qaaz QanX Qamh QanM Qaap QL8.
Import QRi QHj QakV Q6o Qep QXT.
Import Qbz QbY Qh2 QyJ Qid QWc QPL QdK QVZ Qw4 QvG QGt Qqx QVa QWd QNr QWe QIH QfF QSq QWf Qdg QuM QeL Qb8 Qrd Qnj QMO QbG Qhj Qdp QEo Qou QjZ QTH Qlp QPK QTQ Qhw Qb6 Qe3 Qff QSS QT7 QTR Qrn QFZ QV0 Qqg Qag QOH QHh QVD QSr QiB Qxz QP0 QRm Qfp QeA QfV QfN QaL Qdx Qce Qd9 Qeo Qch QcL Qbh Qc8 QcK Qcl ProtectedGlobal Qfa Qbm QbN QeG Qaj QbI Qew Qfc QcI QdX Qbq QaZ Qa5 Qan QbR QcH QdF Qdl QcF Qcr QdP Qb9 QdA Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qax Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qga Qfz QgG Qb1 Qgv Qgk QgD QfQ QgE QgI Qgw QeO Qgr QeH Qet Qd2 QdC QcO Qey Qgx Qil Qe9 QcB QcX Qia Qi9 Qa8 QfB QiP Qk8 QWm QWX QXA QYr QBB QKP QJ9 Qln QHp QAa Qtc Qpw Qio Qby Qfu QYc QaB Qcc QaM QbP QaC QfZ QeZ QcD QaI Qbs Qjc Qf1 Qgd QfE QjC Qj9 Qka QhF Qe7 Qcf QcE QcS QjE Qg4 Qib Qfq QhO Qg3 QeN Qkb Qg2 QdS QjQ Qkg Qeb Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5 Qll QmO QkP Qj1 Qva Qi8 QtW Qo2 Qrf QYA Qht.
Import Qba.
Import Qaz.

Import Qbv.
Import Qa1.
Import QaV.
Import Qak.
Import Qav.
Import QaA.


Import Qcd.
Import Qfx.


Import Qcb.


Import QFO.
Import QfL.
Import QCg.



Import QLQ.
Import QUC.
Import QcR.
Import QVI.
Import QVs.
Import Qn5.
Import QPm.
Import QWp.
Import QSf Qd4.
Import QH3 QWq.
Import Qpv QV1.
Import QUZ.
Import QMJ.

Import QWT.

Import QVu QRJ QRC QVV QHg.
Import QXg QWS Qhe Qfl QXJ.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS QaG.
Import Qsm QT Qah QU Qap QlX QQ Qaf QcC QJ QN Qdh Qi6 Qau.
Import Qys Qar Qam Qcq QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QbT Qbd QhY Qae Qlf QtA Qsw QaN Qcx QxE Qso QXK QXW QjM Qbr.
Import QWH.
Import QdH QK4.
Import QUr QWY Qd1 Qh3 Qbi.
Import QcM QTr Qis Qj5 Qmm Qdf Qd7 QgA Qgz QXG Qfk QLK QMo QXB.
Import QVP Q0o.
Import Qrh Q0G QhU QrE QcA Qlg QiM Qdu QaX Qho.

Import QKM QNt QapO Qaj6 QmD Qe0 QaGP QapN Qds Qbe QbZ Qm8 QmJ QTx QjX.

Import Qaez Qav7 QatX Qav6.

Import QayM.
Import QaQq QaHE QaKd QaFZ Qas6 QNm QKg QCl QRh.
Import QaRg QXz QakB.
Import Qaob Qams QMi QMX QqH Qafl Quj Qmb QaH QGA.
Import QSQ.
Import QVv.
Import QaEH QaYy QaW7 Qa1a QaSf QZP QZt QazE QeD QLL QoG Qgo.
Import QaeZ.
Import QaAZ Qauc QaDA QaBU Qra Q7q QTh QD5 Qp4 QoO QLA QUq QpD Q3A QID QVw QbJ.
Import QHA.
Import QTI.
Import Qa9j.
Import QPF.
Import Qsf.
Import Qafz QUg.
Import QoZ Q4Q Qh6 QbK QbW.
Import QlV.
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
Import QcA QmJ Qa3 Qb8 QY QT Qah QU Qm8 Qay Qap QZ QcX Q0r QK5 Qa1 Qdi QQ Qa2 Qai Qaf QJ QaY Qac QeD QkL Qaa Qbi QaQ Qam QuW Qar QG Qlf QaP5 Q8N Qbz Qad QaX Qbe QbW Qdn.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QxE Qa4W QTz Qbj Qab Qdf Qby.
Local Opaque evaluate guestAst.
Import QxE QeD Qd4 Qtk QQ Qae Qra QZs Qanb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Import Qaz.
Import Qio.
Import QbR.
Import Qcx.
Import QgU.
Import Qgg.
Import QpD.
Import Qr8.
Import Qcg.
Import Qcr.
Import Qfl.
Import Qcm.
Import Qtg.
Import QfL.
Import Qd4.
Import QgX.
Import Qb1.
Import QeO.
Import QYL.
Import QJh.
Import QJg.
Import QoC.
Open Scope N_scope.
Import Qam Qaj QY QbZ QKM QNt.
Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.
Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Import QtY QBd.
Import QDt QWw QfS Qkt Qfu.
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
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7.
Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.
Import QR4 QPD QJW Qpe Qfu QKq Qor QOk.
Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Import QIs QRn QT1 QAj QTd Qi3 Qbu ProtectedGlobal QaW Qbh QU3 QVy Qbg QbZ.
Import QRp QH8.
Import HostMemory.
Import QTn Qah.
Import QVL.
Import QUV QWW Qam Qar QeD Qdn QtY QCy QWv Qk8 QnA Qm8 QAj QUR QiP.
Import Qaw QSi Qdd QP9 Qas QAf Qzt QaE QRV QhW QG0 QWG QXy QQy Qtb Qhu Qhq QT9 QaH QMM QtX QaR Qb0 Qag QYF QXX QHd QEN QbP QaA Qik QcZ QpZ QYX QHE Qeu Qbx Qbk QsX QUK QLY QSj Qv9 Qdi Qcy QIu Qg6 Qpr QaQ Qmw QE2 QHD QYY QYs Qke QJ0 QYZ QXk Qa5 QYG QY0 ReceiptHistoryRelocationStep QWk ReceiptHistoryCoveredDestroy Qa7 QO3 QFJ QPu Qk6 Qbi Qye QOG Qbb QrR QlL Qd8 Qbl QaU QeI QaY QXi QQJ QRw QWF QqS QXv QdB QgL Qkd QdJ Qdq QjH Qiz QbG QcQ QiF QwX QVO Qhi QSK Qw8 QfB QMw QcP QS8 QXU Qq7 QX5 QXM QS2 QU6 QYf QX6 QYg QPx QZu QwM QsN Qw5 QUs QLz Qsw.
Import alignment.
Import panLang.
Import QI2.

Open Scope N_scope.
Import QZc QZi QZa QYU QWl Qxf QYE Qwx QLX QTJ QZb QUm QYz QNW QwB QYV QVi QeY Qbt QbC Qa4 Qbp Qbo QIb QW7 QAh.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QZF QZ2 QJ8 QXe QvO QnZ QzQ Qc8 Qbr Qzu QAg Qp1.
Import panLang.
Import Q0g QZf.
Import panLang.
Import QtA QdE QYT QcA QND QM2 QIe QKn QY8 QxQ QIM QbS QPE QIx Qrl QJr QMW QRy QNc QyD Qps QhQ Qwa QGz QGV Qlh QXN QNl Qhv QMb Qk3 QNu QKF QLr QE4 QSu QFK QAr QoJ QEi Qu3 QZj QUb QEF QY1 QUc QOX QOU QWJ Q1F QbT.
Import QEW QrW QFV QJT QZB Qet QeH Qcd Qkv Qbd Qc4 QUu Qso Qrh Qi6 Qdh QcC Qsm QlX Qq4 QuE QJM QFw.
Import alist.
Import Qdz Qau Qcz QcV QdM Qlf Ql6 QJD QNK QIh Qnw.
Import panLang.
Open Scope N_scope.
Import QBj Qr8 Qw5 QsN QwM Qak0 QavJ QeD QcA QgM QID Qcd QLh Qm8.
Open Scope N_scope.
Import QrW QeO Qd2 QdC.
Local Opaque evaluate guest_table guestAst.
Import Qaqp.
Import QkL.
Import QvT QbK Qar QbW Qdi.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZN Qap QaU Qak QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qpr Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QYe QTO QeD Qa5 Qcd Qbb Qbr QaV QbX Qke Qi3 QkS QZU Qhe QhY QjM QdU Qau QaL.
Import Q6c Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdd QFJ Qar Qaw QaR QyN Qgz QgW Qae Qpr Qhu Q4o Qag Qiq QEZ Qac.
Import QVH.
Import Qbj.
Import Qay Qbq Qbc QIs.
Import Q0f Q7s Qtb QHD QHd Q08 QG0 QHE Q6Y Qbk QZ QxY ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT0 Q5G Qym Qcg QaN Q7a Q4D QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Q79 Q5Y Qaaq Q8K QaaM Qaar Qabm Qaad Qab1 Qab2 QacD Qaa7 Qadk Q3F Qaem Q9o Q3P QaaN Qae7 Q8r Q5f QaoM QasM Q2U.
Import Qa0 QJR.
Import QbU QaY QalN QaL QlR.

Import Q2U Qaen QasA QaxV QnM QaD QFP Qfu QcK Qac.
Import QaNF QaOu QaPq.
Import Qav QaQr.
Import QfS.
Import QkL Qkz QsN QwM Qw5 Qr8 QPx QdB Qaw QkA QbE Qa2 QN.
Import Qiz QbT QavK Qbd.
Import Qd4.
Import Qbl Qoa.
Import Qdi QZh.
Import QII QqC QaqF QIb QWZ QatF QJz QajP Qadl Qahv QahP Qsu Qpp.
Import Qasq QgX QrN QaQ QjX Qad.
Import Qbi QiB QX9 QaH Qar QacS Qby.
Import QdI Qn9 QfF Qhi.
Import Quj Qhy Ql2 QnG.
Import QE2.
Import QOT QagT.
Import Qami.
Import Q36.
Import Qaz9 Qgz QaR QaJ QqW QbU Qap.
Import QaiB Qamj Qi3.
Import Qbs Qa5.
Import QVQ.
Import Qaoo QJO QbZ Qho QaP.
Import Qaoa Q3C QEL.
Import Qamt.
Import QadB QVw.
Import Qj5.
Import Qanu Qmm Qln Qbg Qao Qab.
Import QGP QL8.
Import Qrx QBS QZ Qfl QKA.
Import Q7q Qh6 Qag.
Import QQ QQT QQz QOx QaY QnZ Qik.
Import Qsf Qab0 Qanv QO1 Qra QgM QoO.
Import QRi Qalx.
Import QHW QGB Qis Qh5 QuA.
Import Qxs.
Import QuF.
Import QwI.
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
Import Qaw QcA Qmb QbF Qby Qd4 Qas QuI Qid QT QU QnG Qbl Qoa Qap QBU Qgo Qep Qrt QvJ Qto Qdi Qa7 QkA Qcb Qai Ql2 QJ Qde Qac QoZ QkB QpM QJu QIi Qua Qzj QJs QqC QFY Qus Qt5 QvN QAk QnI QE0 Qhy QN Qar QG Qaz Qp0 Qse Qtx Qth QqW Qpp Qsu QoA QbY Qbz Qyl Qad Qgz QdJ QyK.
Import QJL QFL QGe QaV Qay QBu QaZ Qab9.
Import extra.
Import QRq.
Import Qq6.
Import QlV Qrf Qio Qdf QlH QHx Qwh QvD.
Import QQf QO7 Qvh QHF QbE.
Import QK9 QPw.
Import QRf QRg QaX QbW.
Import QGA.
Import QO0 QQU.
Import Qiq QPG.
Import Qw4.
Import Qcw QbK QiB.
Import QJc QpD QOP QP2 Qds Qn9 QdI Qdu Qdn.
Import QjX.
Import QAa Qbj QrE Qd7 QfF QiP QCl.
Import QDU QPW QQH QPn.
Import QPH QNm QRO QOQ.
Import QLy Qiz.
Import QLU QMY QOY.
Import QMq QCR QQS QQ8.
Import QF1 Qa3 Qbe QaJ QaH.
Import QQ9 QRa QPQ QRz QQr QR8 QQL QSD QSO QQM QTq.
Import QSl Qbi QUj.
Import QY5 QcJ.
Import QUt QRj QsY Ql9 Qh6 QpM.
Import QHV Qala Qme Qah Qbc QbN Qaf Qaa QaQ.
Import QNn QLA QZh Q2Q Qhu Qh5 QGP QoO Qra QXz.
Import Qhr Qgo QhW.
Import Qae6 Qac.
Import QJz.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import QNn QII QagT.
Import Qami QUt QGP Qad.
Import QaEK.
Import Q36.
Import QzQ Qap QbU.
Import QaiB Qamj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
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
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Open Scope N_scope.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QBj QacE QEW QWZ QsN QaaO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qad2 Qae8 QahP Qadl Qahv QanO Q3j Qaas QaaP Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Import Qaz.
Import Qio.
Import QbR.
Import Qcx.
Import QgU.
Import Qgg.
Import QpD.
Import Qr8.
Import Qcg.
Import Qcr.
Import Qfl.
Import Qcm.
Import Qtg.
Import QfL.
Import Qd4.
Import QgX.
Import Qb1.
Import QeO.
Import QYL.
Import QJh.
Import QJg.
Import QoC.
Import Qbz.
Import Qh5.
Open Scope N_scope.
Import Qam Qaj QY QbZ QKM QNt.
Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.
Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Import QtY QBd.
Import QDt QWw QfS Qkt Qfu.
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
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7.
Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.
Import QR4 QPD QJW Qpe Qfu QKq Qor QOk.
Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Import QIs QRn QT1 QAj QTd Qi3 Qbu ProtectedGlobal QaW Qbh QU3 QVy Qbg QbZ.
Import QRp QH8.
Import HostMemory.
Import QTn Qah.
Import QVL.
Import QUV QWW Qam Qar QeD Qdn QtY QCy QWv Qk8 QnA Qm8 QAj QUR QiP.
Import Qaw QSi Qdd QP9 Qas QAf Qzt QaE QRV QhW QG0 QWG QXy QQy Qtb Qhu Qhq QT9 QaH QMM QtX QaR Qb0 Qag QYF QXX QHd QEN QbP QaA Qik QcZ QpZ QYX QHE Qeu Qbx Qbk QsX QUK QLY QSj Qv9 Qdi Qcy QIu Qg6 Qpr QaQ Qmw QE2 QHD QYY QYs Qke QJ0 QYZ QXk Qa5 QYG QY0 ReceiptHistoryRelocationStep QWk ReceiptHistoryCoveredDestroy Qa7 QO3 QFJ QPu Qk6 Qbi Qye QOG Qbb QrR QlL Qd8 Qbl QaU QeI QaY QXi QQJ QRw QWF QqS QXv QdB QgL Qkd QdJ Qdq QjH Qiz QbG QcQ QiF QwX QVO Qhi QSK Qw8 QfB QMw QcP QS8 QXU Qq7 QX5 QXM QS2 QU6 QYf QX6 QYg QPx QZu QwM QsN Qw5 QUs QLz Qsw.
Import alignment.
Import panLang.
Import QI2.

Open Scope N_scope.
Import QZc QZi QZa QYU QWl Qxf QYE Qwx QLX QTJ QZb QUm QYz QNW QwB QYV QVi QeY Qbt QbC Qa4 Qbp Qbo QIb QW7 QAh.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QZF QZ2 QJ8 QXe QvO QnZ QzQ Qc8 Qbr Qzu QAg Qp1.
Import panLang.
Import Q0g QZf.
Import panLang.
Import QtA QdE QYT QcA QND QM2 QIe QKn QY8 QxQ QIM QbS QPE QIx Qrl QJr QMW QRy QNc QyD Qps QhQ Qwa QGz QGV Qlh QXN QNl Qhv QMb Qk3 QNu QKF QLr QE4 QSu QFK QAr QoJ QEi Qu3 QZj QUb QEF QY1 QUc QOX QOU QWJ Q1F QbT.
Import QEW QrW QFV QJT QZB Qet QeH Qcd Qkv Qbd Qc4 QUu Qso Qrh Qi6 Qdh QcC Qsm QlX Qq4 QuE QJM QFw.
Import alist.
Import Qdz Qau Qcz QcV QdM Qlf Ql6 QJD QNK QIh Qnw.
Import panLang.
Open Scope N_scope.
Import QBj Qr8 Qw5 QsN QwM Qak0 QavJ QeD QcA QgM QID Qcd QLh Qm8.
Open Scope N_scope.
Import QrW QeO Qd2 QdC.
Import QamY QaHF QUM Ql9 Qsb QP4 Q2S Qcg QK5 QdE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaAx QBj Qr8 QUu QamY.
Import Qaie QSE Ql9 QMQ QOZ QJD QaJB QcV Qkv QQ2 Qnw QJT Qd4 QdE QIh Qac3 QacA QrW QsY Qsb Qc4 QdM QaV QbZ Qab QQ.
Import Qbz QbY Qh2 QyJ Qid QWc QPL QdK QVZ Qw4 QvG QGt Qqx QVa QWd QNr QWe QIH QfF QSq QWf Qdg QuM QeL Qb8 Qrd Qnj QMO QbG Qhj Qdp QEo Qou QjZ QTH Qlp QPK QTQ Qhw Qb6 Qe3 Qff QSS QT7 QTR Qrn QFZ QV0 Qqg Qag QOH QHh QVD QSr QiB Qxz QP0 QRm Qfp QeA QfV QfN QaL Qdx Qce Qd9 Qeo Qch QcL Qbh Qc8 QcK Qcl ProtectedGlobal Qfa Qbm QbN QeG Qaj QbI Qew Qfc QcI QdX Qbq QaZ Qa5 Qan QbR QcH QdF Qdl QcF Qcr QdP Qb9 QdA Qat QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qax Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs Qga Qfz QgG Qb1 Qgv Qgk QgD QfQ QgE QgI Qgw QeO Qgr QeH Qet Qd2 QdC Qe0 QcO Qey Qgx Qil Qe9 QcB QcX Qia Qi9 Qa8 QfB QiP Qk8 QKg QWm QWX QXA QYr QBB Qmb QKP QJ9 QlV Qln QHp QAa Qtc Qpw Qio Qby Qfu QYc QaB Qcc QaM QbP QaC QfZ QeZ QcD QaI Qbs Qjc Qf1 Qgd QfE QjC Qj9 Qka QhF Qe7 Qcf QcE QcS QjE Qg4 Qib Qfq QhO Qg3 QeN Qkb Qg2 QdS QjQ Qkg Qeb Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5 Qll QmO QkP Qj1 Qva Qi8 QtW Qo2 Qrf QYA Qht QLL.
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
Import Qaa QaV Qcz.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb2.
Import Qcd.
Import alignment.
Import Qfx.
Import extra.
Import option.
Import QbZ Qas.
Import QoG.
Import asm.
Import list.
Import alist.
Import Qcb Qhe.
Import ffi.


Import QFO.
Import QfL.
Import QCg.

Import QgA.

Import QLQ.
Import QUC.
Import QcR.
Import QVI.
Import QVs.
Import Qn5.
Import QPm.
Import QWp.
Import QSf Qd4.
Import QH3 QWq.
Import Qpv QV1.
Import QUZ.
Import QMJ.

Import QWT.

Import QK4 QVu QRJ QRC QVV QHg.
Import QXg QWS Qhe Qfl QXJ.
Import QS5 QdY QtK Qqn Qb3 Qao Qcj Qab QaP QaY QdW Qdr Qdu Qcw QnA Qac QMe Qbx Qcz Qbc QcV QdM Qc4.
Import Qkt QfS Qbe Qlg Qho QaG.
Import Qsm QT Qah QU QbZ Qap QlX QQ Qaf QcC QJ QN Qdh Qi6 Qau.
Import Qfk Qys Qar Qam Qcq QbW QbJ QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QeD Qm8 QaX Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QcA QmJ QbT Qbd QhY Qae Qlf Qrh QtA Qsw QaN Qcx QxE Qp4 Qso QXK QXW QjM Qbr.
Import HostMemory.
Import QLK QWH QMo.

Import QdH QoG QK4.
Import QUr QWY Qd1 Qh3 Qbi.
Import QcM QTr QqH QbW Qis QjX Qj5 Qmm Qdf Qd7 QgA Qds QbK Qgz QXG Qfk QLK QMo QXB QRh.
Import Qgo QKg QLL QCl QVP QZt QZP Q0o.
Import QD5 Qrh Q0G QpD QhU QrE QeD QcA Qlg QiM Qdu QaX Qp4 Qho.
Import QTh Qax5 QauY QaE Qb2.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import Qs7 QhZ Qarz Qax4 QG3.

Import QP4 QcJ.
Import QbZ QJH QkO Qi6 QcC QEK QtK Qsm QHZ Qqn Qq4.
Import Qsb QZs Qalg.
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
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Import Qaz.
Import Qio.
Import QbR.
Import Qcx.
Import QgU.
Import Qgg.
Import QpD.
Import Qr8.
Import Qcg.
Import Qcr.
Import Qfl.
Import Qcm.
Import Qtg.
Import QfL.
Import Qd4.
Import QgX.
Import Qb1.
Import QeO.
Import QYL.
Import QJh.
Import QJg.
Import QoC.
Open Scope N_scope.
Import Qam Qaj QY QbZ QKM QNt.
Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.
Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Import QtY QBd.
Import QDt QWw QfS Qkt Qfu.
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
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7.
Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.
Import QR4 QPD QJW Qpe Qfu QKq Qor QOk.
Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Import QIs QRn QT1 QAj QTd Qi3 Qbu ProtectedGlobal QaW Qbh QU3 QVy Qbg QbZ.
Import QRp QH8.
Import HostMemory.
Import QTn Qah.
Import QVL.
Import QUV QWW Qam Qar QeD Qdn QtY QCy QWv Qk8 QnA Qm8 QAj QUR QiP.
Import Qaw QSi Qdd QP9 Qas QAf Qzt QaE QRV QhW QG0 QWG QXy QQy Qtb Qhu Qhq QT9 QaH QMM QtX QaR Qb0 Qag QYF QXX QHd QEN QbP QaA Qik QcZ QpZ QYX QHE Qeu Qbx Qbk QsX QUK QLY QSj Qv9 Qdi Qcy QIu Qg6 Qpr QaQ Qmw QE2 QHD QYY QYs Qke QJ0 QYZ QXk Qa5 QYG QY0 ReceiptHistoryRelocationStep QWk ReceiptHistoryCoveredDestroy Qa7 QO3 QFJ QPu Qk6 Qbi Qye QOG Qbb QrR QlL Qd8 Qbl QaU QeI QaY QXi QQJ QRw QWF QqS QXv QdB QgL Qkd QdJ Qdq QjH Qiz QbG QcQ QiF QwX QVO Qhi QSK Qw8 QfB QMw QcP QS8 QXU Qq7 QX5 QXM QS2 QU6 QYf QX6 QYg QPx QZu QwM QsN Qw5 QUs QLz Qsw.
Import alignment.
Import panLang.
Import QI2.

Open Scope N_scope.
Import QZc QZi QZa QYU QWl Qxf QYE Qwx QLX QTJ QZb QUm QYz QNW QwB QYV QVi QeY Qbt QbC Qa4 Qbp Qbo QIb QW7 QAh.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QZF QZ2 QJ8 QXe QvO QnZ QzQ Qc8 Qbr Qzu QAg Qp1.
Import panLang.
Import Q0g QZf.
Import panLang.
Import QtA QdE QYT QcA QND QM2 QIe QKn QY8 QxQ QIM QbS QPE QIx Qrl QJr QMW QRy QNc QyD Qps QhQ Qwa QGz QGV Qlh QXN QNl Qhv QMb Qk3 QNu QKF QLr QE4 QSu QFK QAr QoJ QEi Qu3 QZj QUb QEF QY1 QUc QOX QOU QWJ Q1F QbT.
Import QEW QrW QFV QJT QZB Qet QeH Qcd Qkv Qbd Qc4 QUu Qso Qrh Qi6 Qdh QcC Qsm QlX Qq4 QuE QJM QFw.
Import alist.
Import Qdz Qau Qcz QcV QdM Qlf Ql6 QJD QNK QIh Qnw.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qae8 QatF Qr8 Qw5 Qd4 Qfu.
Import Qm6.
Import Qad2 QaaP QaKf QBj QJz Ql9 QsY QSE QII QhQ.

Import Qbgv Qadl QaYB Qaoy QaKe Qagw QaAx Q3j Qaas QajQ QamY QsN QwM Qak0 Qaa6 Qajo.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QaZZ Qa9s QaTo QbtV.
Import Qba9.
Import QaU5.

Import Qa9l QajQ QwM QhU QpD QOU QWJ QID Qw5 Qbiw Qagw.
Import QahQ QaBZ QaF2 Qatm QaNJ.
Import Qnq Qbia Qa1B Qlf QmV QmX Qhe Qalg.


Import QN QT QJ Qaf QaL Qdx Qah Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qau QQ.
Import Qaa QbI Qcz Qfc QcI QdX Qbq Qa5 Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import Qfr QaZ Q1G.
Import Qfz QdW.
Import Qc4 QdM Qac.
Import QcV Q6M Qpt QMe QcC QaP Qai QaY.
Import QaAh Qao6 QaE0 QlX.

Import QapE Qqn Qax.
Import QaOf.

Import QaRW.

Import QaRX.
Import Qak6.
Import QaJ3 QaPc QaKv Qgk QacO Qad Qba Qdr.
Import QaQ1 QaQ0.

Import QaoC.
Import Qcs QaB QXm QaHq.
Import QmD QG3 QaLs QaMI QaIO.
Import QapN.
Import QaNs Qap QY.
Import QgY QhL Qce Qq4 QaRY Qb2.

Import Qkv QcR Qeu QatN QaA QKM QaaF Qk9 QaE QK5 Qs7 QaEx QapO Qaj6 Ql9 Qajo Q2S Qanw QP4 QaEI QhQ QCO Qa6r Qa3E QUM.
Import Qew Qf9 Qbr QaV.
Import Qa49 Qa6s QbAL.
Import QaAZ QD5 Qp4.
Import Qb1 Qns QhY Qxq QaZT.

Import Qcw QiF Qh6 QbF Qd4 QvB QaJ5 QaG0 QaJ4 QaY4 Qa7i QbZ QaR7 Qala QI4 QcJ Qa1 Qcb QbcD QVP QtA QeD Qa7v Qln Qj5 Qa2g Qi6 QbW Qdq QTh.
Import Qsb Qra QZs QbpF QaQh QgM QoO QaQi.
Import Qa4U.
Import Qa9c.
Import Qbtn.

Import QaKh QaLF Qauc Qa9F QbJi QbAT QbTA QbNZ QbZr Qb6G.
Local Opaque evaluate guest_table guestAst.

Import QaNg Qat QabE.
Import QaU5 QaTo Qa9 QaGN Qb3 Qqn.

Import Qbrx QKk Qavt QaPJ QCI Qbr QaV QoD QzC QyO QgQ QbeG Qdk QaN.

Import QbTB QbJj QMg Qbfm Qh8 Qb5 QJL Qay Qch Qdx Qcl QcK Qce.


Import Qa5B.
Import Qagr.












Import Qaf.
Import QdL QbN QbI.
Import Qq0 QR3.
Import QiV QahF.
Import QbB QaK Qc2 Qqq Qaq Qb4 Qcn QaZ QZL QEE.
Import QbpP.
Import QeS.




Import QSz.
Import QQ0 QuX.
Import Qbdp Qbmd Qan QU Qac.
Import QaXK QaDL Qbjn Qu6 Qbme.
Import Qa8c.


Import Qa4b.
Import Qbrw Qbjo.


Import QboI Qmc QxL.
Import QhD QmT QNw Q9I.

Import QavT.
Import QaSE Qav Qfb Qdy Qax QbM QaOQ Qms QmP QaUo QyV Qzl QaUn.

Import QYx QaWw Qpk Qv4 Qxx Qai QaS QbS.
Import QvK Qdm Qec QbD.
Import QQ QG QT QN QJ Qak Qoq Qow QlN Qdk QoB QVn Q3U Q5j Qu9 QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ Qb1.

Import QBz QnN QuQ.
Import Qagh Qoc QaUv.
Import Qbfi Qa94 QaVs.
Import QaPJ.
Import Qj0 Qbx9 Qa1A Qbmf.
Import QAz QrX Qsa Qah3 Qvt QFv Qwv QaCz QaP QBV Qaa Qa9 Qb8O Qb8L Qb8M QbN0.
Import QatE QaYz QaoN QbU QbeI QbZs Qcrf Qcrg Qcrh.
Import QaO QaF.

Local Opaque evaluate guest_table guestAst source_work.
 
Import QdKq.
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
Lemma call_quote:QdG.normal_quote_using(fun _ _=>None)bloom_only block_bloom_call=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work (s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qf4.work_at(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qf4.work_at s block_bloom_call bloom_call_price.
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
Example call_not_later:forallb(fun p=>negb(block_bloom_mark p))(Qdb.subs withdrawal_root_allocation)=true.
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
lreach bloom_allocation e block_bloom_call s ->Qf4.work_at s block_bloom_call bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(reached_bloom_layout start s block_bloom_call M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QdR.lreach_deccall _ _ _ _ _ _ _ _ R)as[(Bad & _)|(pc & ls & sh & val & z & (vs & Args & Look & _) & Call & _ & Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Me),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 256) val(proj1 Me)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at e p)in Hp;unfold heap_ptr_at in He,Hp;rewrite He in Hp;injection Hp as <-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in * end.
assert(Sb:s=b).
{ destruct(QdR.lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(w & _ & Right)]];[discriminate Bad| |].
- destruct(QdR.lreach_first _ _ _ _ Left)as[(_ & E)|(q & u & E & _)];[exact E|inversion E].
- exfalso;pose proof(Qdb.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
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
match goal with |- Qf4.work_at ?x _ _=>set(entry:=x)end.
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
End QcrX.

Module QdKr.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ.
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
End QdKr.

Module QcrY.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G QaEb QKb QvQ QaLJ QdG QaA4 QgF.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QdKr Q4p Qli QaTp Qa0 QyT.
 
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
apply bool_decide_spec in B;subst f;intros [= <-];exact(QaTp.sha_env_sound F _ _ _ _ _ D eq_refl).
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
End QcrY.

Module QbZS.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G QaEb QKb QvQ QaLJ QdG QaA4 QgF QaTp.
Import Qb3 QGQ QJU QJ QalP QJw QwY Qvi Qfn Qlx QBv QrX Qsa Qwv QFC QDl.
Import Qa9x Q4p QacI QbZh Qa9y QrL Qbt2 Q7v Q0Y QyE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbTq QW0 QG QaV QaGN Qa9F QbJj QbN0 QcrX.
 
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

Definition block_known (f:mlstring):=if bool_decide(f=strlit "compute_requests_hash") then Some QcrY.requests_hash_price else QbTq.block_known f.
Lemma block_known_sound F:@normal_env F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QbTq.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as <-;rewrite Qa9x.requests_decl in D;injection D as _ <- _;exact(QcrY.requests_hash_work F).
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

Import QrX Qsa QBv QFC QDl QGQ.
Theorem log_block_phase_late d:2<=d ->covered_exit_facts_late d ->phase_ok Block log_block_price.
Proof.
intros Two Exits;refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_bloom_call_late d Two Exits))).
intros input ctxt s0 k(D & Bloom);cbv zeta;intros cost Calls Loop.
unfold start_setup in D.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(log_block_work _ cost M Bloom Calls Loop).
Qed.


Theorem log_block_closed:phase_ok Block log_block_price.
Proof. exact(log_block_phase_late 17 ltac:(lia) (Qcrk.covered_exit_facts_hold Qvt.covered_facts QFv.covered_histories)). Qed.
End QbZS.

Module QbOg.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QbcX Qc5K Qc5L.
Import QbiL.
Section Free.
Context {a:N} {F:Type}.
Definition rebate(p:crepLang.prog a):N:=match p with crepLang.Tick|crepLang.Seq crepLang.Tick crepLang.Tick=>1|_=>0 end.
Fixpoint free_layer (lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => declaration_price s v e (free_layer lower q)
| crepLang.Seq q r => sequence_price q s (free_layer lower q s-rebate q) (free_layer lower r)
| crepLang.If e q r => branch_price s e (free_layer lower q s) (free_layer lower r s)
| crepLang.While e q => loop_grade (free_layer lower q) (lower p) e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade (fuel : nat) : grader :=
match fuel with
| Datatypes.O => free_layer (fun _ _=>0)
| Datatypes.S n => free_layer (free_grade n) end.
Definition free_steps p (s : crepSem.state a F) := free_grade (N.to_nat (crepSem.clock s)) p s.
End Free.
End QbOg.

Module QbTP.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QbcX QbiL.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import QbOg.
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg (p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q (seg r post)-rebate q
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
free_layer lower (crepLang.Call k name es) s + due r post <= seg (crepLang.Call k name es) post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [free_layer]; unfold call_parts; cbn [seg].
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
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
free_layer lower p s + due r post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u post C R cap_ok E ok;
try solve [cbn [seg free_layer crep_block_ticks];destruct outcome;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock u));lia];
try solve [eapply call_segment; eassumption].
all: cbn [seg free_layer cycles] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn [due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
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
pose proof(rebate_le lower _ _ _ _ A)as Disc.
pose proof (IHp1 _ _ _ (seg p2 post) C ltac:(lia) cap_ok A okay) as left.
destruct o as [o|]; [destruct o;injection E as <- <-;cbn [due] in *;destruct Disc;try discriminate;try lia;destruct(N.le_gt_cases (rebate p1) (free_layer lower p1 s));[lia|replace (free_layer lower p1 s-rebate p1) with 0 by (symmetry;apply N.sub_0_le;lia);apply N.le_0_l]|]. destruct Disc;[|discriminate]. cbn [due] in left.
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
assert (paid : comparison_cost e+free_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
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
Theorem free_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (free_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u post C R cap_ok E ok; cbn [free_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok. specialize (all (N.to_nat(crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok). unfold free_steps; lia.
Qed.
End Segments.
End QbTP.

Module Qa3M.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition levy (f:funname):nat:=
if bool_decide(f=strlit "op_dispatch") then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"rlp_item"] then 1%nat else O.
Definition reserve (f:funname) :nat:=
if bool_decide(f=strlit "merkleize") then 4%nat else
if bool_decide(f=strlit "compute_jumpdests") then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"_decode_witness_node_body"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"divmnu";"run_frames";"process_general_purpose_requests";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"] then 1%nat else O.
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
Definition sparse (l:nat)(q:prog 64):prog 64:=
match l with O=>q|Datatypes.S i=>if short_go q then prefix i (delay q) else prefix i (later_tick q) end.
Definition toll n q:=if cheap q then O else if Nat.eqb n 4 then (if calls_pair q then 2%nat else O) else n.
Fixpoint mark (n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(mark n b)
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
End Qa3M.

Module Qc5X.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import Qa3M.
Definition prgs:=List.map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) Qa3M.down.
Definition fee_step r (f:funname->N):=
let m:=alist_to_fmap (List.map(fun p=>(fst p,seg f r (snd p) 0))prgs) in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r (n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r (fees r k) end.
Definition fee9:=fees 9 14.
Definition entry_ok (f:funname->N) (p:funname * crepLang.prog 64):=
andb (N.leb (seg f 9 (snd p) 0) (f(fst p))) (N.leb (cycles f 9 (snd p)) 9).
Lemma checked_table:List.forallb (entry_ok fee9) prgs=true /\ fee9 (strlit "main")<=9.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate9 : table_rate fee9 9 (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qa3M.down)).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP Qa3M.down name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L.
pose proof (proj1 checked_table) as T.
rewrite List.forallb_forall in T.
specialize (T (name,crep_arith.simp_prog body) (List.in_map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) _ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End Qc5X.

Module QbZT.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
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
End QbZT.

Module QdKs.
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

Import QaC6.

Import QaEe.
Import Qbn8 QbgR QbiN QbiO QbiP Qblz.
Local Open Scope fmap_scope.
Import QbcX QbiL.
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
End QdKs.

Module QbZU.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QdKs.
Import QbZT.
Definition join (x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with
| crepLang.Dec n e q=>crepLang.Dec n e (erase q)
| crepLang.Seq x y=>join (erase x) (erase y)
| crepLang.If e x y=>crepLang.If e (erase x) (erase y)
| crepLang.While e q=>crepLang.While e (erase q)
| crepLang.Call(Some(v,Some(k,q))) f es=>crepLang.Call(Some(v,Some(k,erase q))) f es
| _=>p end.
End QbZU.

Module Qb64.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import QbZT.
Import QbZU QbgR.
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
{ intros N;destruct p;try reflexivity;try solve[exfalso;apply N;assumption]. destruct p1;try reflexivity;destruct p2;try reflexivity;exfalso;apply N;assumption. }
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
End Qb64.

Module QcrZ.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import QbZT.
Import QbZU QbgR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb64 QbiN QbiO QbiP.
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
intros P Q r t k Run Good Nt Le;cbn [erase grade_layer free_layer];unfold branch_price.
rewrite crepSem.evaluate_eqn in Run|-*;cbn [crepSem.evaluate_body] in Run|-*;rewrite eval_stripped.
destruct(eval s e)as[[w]|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l & L & E & D);exists l;repeat split;try assumption;lia.
- destruct(Q r t k Run Good Nt Le)as(l & L & E & D);exists l;repeat split;try assumption;lia.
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
End QcrZ.

Module QcIw.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import QbZT.
Import QbZU QbgR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb64 QbiN QbiO QbiP.
Local Open Scope fmap_scope.
Import QcrZ.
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
End QcIw.

Module QdKt.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import QbZT.
Import QbZU QbgR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb64 QcrZ QcIw Qblz QbiN QbiO QbiP.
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
End QdKt.

Module QdKu.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import QbZT.
Import QbZU QbgR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb64 QcrZ QcIw Qblz QbiN QbiO QbiP.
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
End QdKu.

Module QdKv.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL QbOg QbTP.
Import QbZT.
Import QbZU QbgR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb64 QcrZ QcIw Qblz QbiN QbiO QbiP.
Local Open Scope fmap_scope.
Import QdKt QdKu.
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
End QdKv.

Module Qc5Y.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbcX QbiL.
Import Qa3M.
Import Qc5X Qb64 QcrV QdKv.
Import QbOg QbTP QbZU.
Definition local_initial input mem:=crepSem.set_code(alist_to_fmap Qa3M.down)(guest_crep_initial input mem).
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
Lemma priced_clean:map_body erase(map_body crep_arith.simp_prog Qa3M.down)=
map_body crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl (map_body crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque Qa3M.down FrontendCrep.crep guest_crep_initial alist_to_fmap FMAP_MAP2.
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
assert(C:code_body erase(code_body crep_arith.simp_prog(alist_to_fmap Qa3M.down))=
code_body crep_arith.simp_prog (crepSem.code(guest_crep_initial input mem))).
{ rewrite guest_crep_code,!code_body_map,priced_clean;reflexivity. }
unfold local_initial. apply strip_generic. exact C.
Qed.
Theorem local_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (local_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> r<>Some crepSem.TimeOut -> guest_entry_grade input mem k<=9*(k-crepSem.clock u).
Proof.
intros E ok Nt. set (s:=crepSem.set_clock k (local_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (free_steps_bound fee9 9 _ rate9 (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)) as B.
assert (C:crepSem.code (priced_crep_state s)=FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qa3M.down)).
{ reflexivity. }
specialize (B C (N.le_0_l _) run ok).
assert (Z:seg fee9 9 (crepLang.Call (a:=64) None (strlit "main") []) 0 = 0).
{ change (0+(fee9 (strlit "main")-9)=0). rewrite N.add_0_l;apply N.sub_0_le;exact (proj2 Qc5X.checked_table). }
rewrite Z,N.add_0_l in B. destruct(erase_grade _ _ _ _ run ok Nt)as(l&_&_&Bound).
change (crepSem.clock(priced_crep_state s)) with k in Bound;unfold s in Bound;rewrite local_initial_strip in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End Qc5Y.

Module Qc5Z.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaGF QbsH Qb4j.
Import QcrR Qc5P QcrU QbcX QbiL QcrV.
Import Qc5W Qc5Y.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import Qo0.
Import Qbe0 QcrT QcIv.
Definition local_runs cap:=forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out ->
exists q v, crepSem.evaluate(crepLang.Call None (strlit "main") [],
crepSem.set_clock (SUC cap) (local_initial input installed_pan_memory))=(q,v) /\
q<>Some crepSem.Error /\ q<>Some crepSem.TimeOut.
Import Qbe0 QcrT QcIv.
Lemma charged_inputs cap :covered_clock cap -> local_runs cap -> loop_inputs (10*SUC cap).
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
Import QS9 Qa9N.
Import GasLimit.
Import Submission.
Import Qo0.
End Qc5Z.

Module QbEX.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import Qa3M Qbgc.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>statement_steps p end.
Fixpoint straight (p:prog 64):bool:=match p with
|panLang.Break|While _ _=>false
|Seq x y|If _ x y=>straight x && straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call (Some(_,Some(_,(_,h)))) _ _=>straight h
|_=>true end.
Definition is_t (x:prog 64):=match x with panLang.Tick=>true|_=>false end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows (b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=
let own:=Z.of_N(bare p) in
match p with
|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min (if is_t x then 200+fst(fst l) else fst(fst l)) (snd(fst l)+fst(fst r)),
own+snd(fst l)+snd(fst r),own+Z.min (snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec _ _ _ q=>let z:=flows b allow q in (own+Z.min 0(fst(fst z)),own+snd(fst z),own+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b) in
(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with
|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h)))) in (a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,500)
|None=>(g,500,d) end
|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in
(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,500)
|panLang.Return _=>(own,500,own)
|panLang.Raise _ _=>(own,500,500)
|_=>(own,own,500) end.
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
Fixpoint updated b (n:nat):funname->credits:=match n with O=>(fun f=>(Qbgc.guest_allow f,Qbgc.guest_allow f))|Datatypes.S i=>improve b (updated b i) end.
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
End QbEX.

Module QbTQ.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered (x:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(args,(p,sh))):=x in (args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint plain (p:prog 64):bool:=match p with
|Tick=>false
|Seq x y|If _ x y=>plain x && plain y
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q|Call(Some(_,Some(_,(_,q)))) _ _=>plain q
|_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name (vs:list(v 64)) p ls sh:
lookup_code orig_table name vs=Some(p,(ls,sh)) ->
plain p=true /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite <-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn [altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros [= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;exact(H _ A).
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
End QbTQ.

Module QbZV.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QbTQ.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted (s:state 64 F) k:=set_clock k(set_code shadow_table s).
Definition advances n p (s:state 64 F):=forall r t k,plain p=true -> code s=orig_table ->
evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->6*clock s<=k ->
exists l,6*clock t<=l /\ evaluate(mark n p,painted s k)=(r,painted t l) /\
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
End QbZV.

Module QdKw.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QbTQ QbZV.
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
+ destruct(paid_prefix n (later_tick p) s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(late_run _ _ _ _ _ _ E G N).
Qed.
End Marked.
End QdKw.
