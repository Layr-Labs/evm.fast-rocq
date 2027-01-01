From Candidate Require Import ProofBatch0086 ProofBatch0096 ProofBatch0101 ProofBatch0060 ProofBatch0002 ProofBatch0126 ProofBatch0127 ProofBatch0125 ProofBatch0063 ProofBatch0047 ProofBatch0078 ProofBatch0035 ProofBatch0023 ProofBatch0088 ProofBatch0090 ProofBatch0102 ProofBatch0069 ProofBatch0034 ProofBatch0046 ProofBatch0053 ProofBatch0055 ProofBatch0045 ProofBatch0089 ProofBatch0087 ProofBatch0057 ProofBatch0040 ProofBatch0119 ProofBatch0156 ProofBatch0054 ProofBatch0010 ProofBatch0021 ProofBatch0036 ProofBatch0056 ProofBatch0084 ProofBatch0066 ProofBatch0037 ProofBatch0098 ProofBatch0099 ProofBatch0100 ProofBatch0111 ProofBatch0065 ProofBatch0124 ProofBatch0044 ProofBatch0143 ProofBatch0109 ProofBatch0064 ProofBatch0103 ProofBatch0012 ProofBatch0025 ProofBatch0059 ProofBatch0003 ProofBatch0157 ProofBatch0095 ProofBatch0058 ProofBatch0018 ProofBatch0000 ProofBatch0004 ProofBatch0097 ProofBatch0080 ProofBatch0006 ProofBatch0085 ProofBatch0122 ProofBatch0121 ProofBatch0067 ProofBatch0014 ProofBatch0001 ProofBatch0062 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0013 ProofBatch0011 ProofBatch0009 ProofBatch0072 ProofBatch0026 ProofBatch0106 ProofBatch0022 ProofBatch0005 ProofBatch0043 ProofBatch0008 ProofBatch0075 ProofBatch0123 ProofBatch0081 ProofBatch0093 ProofBatch0131 ProofBatch0133 ProofBatch0120 ProofBatch0146 ProofBatch0138 ProofBatch0076 ProofBatch0128 ProofBatch0114 ProofBatch0104 ProofBatch0077 ProofBatch0118 ProofBatch0129 ProofBatch0092 ProofBatch0019 ProofBatch0132 ProofBatch0083 ProofBatch0051 ProofBatch0073 ProofBatch0052 ProofBatch0091 ProofBatch0082 ProofBatch0028 ProofBatch0061 ProofBatch0154 ProofBatch0016 ProofBatch0015 ProofBatch0017 ProofBatch0134 ProofBatch0116 ProofBatch0041 ProofBatch0113 ProofBatch0074 ProofBatch0142 ProofBatch0070 ProofBatch0068 ProofBatch0029 ProofBatch0049 ProofBatch0020 ProofBatch0117 ProofBatch0038 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0139 ProofBatch0130 ProofBatch0137 ProofBatch0115 ProofBatch0135 ProofBatch0140 ProofBatch0141 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0145 ProofBatch0150 ProofBatch0151 ProofBatch0155 ProofBatch0094 ProofBatch0105 ProofBatch0112 ProofBatch0144 ProofBatch0031 ProofBatch0136 ProofBatch0079 ProofBatch0152 ProofBatch0071.
From Galette.HOL.src.n_bit Require byte words alignment bitstring.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette Require Classical Base.
From InitE.Guest Require HostMemory Ast GasLimit Basic.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_globals pan_to_crep pan_to_word.
From Galette.cakeml.pancake.semantics Require panProps panSem pan_commonProps crepSem crepProps loopSem loopProps.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel SourceDeclarations BaselineCompiler SourceOrder SourceFacts MachineConfigCorrect MachineInterference BackendConfigFacts BaselineArtifactLayout.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_simpProof pan_structsProof pan_to_crepProof pan_to_targetProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Stdlib Require Relations ZArith List Setoid NArith Bool Lia FMapPositive.
From Galette.HOL.src.coretypes Require option pair.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require backend_common stackLang wordLang word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang stack_alloc stack_rawcall data_to_word lab_filter lab_to_target word_to_word wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordConvs wordSem stackSem stackProps labSem targetSem labProps backendProps targetProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Compilation Require WordPipeline FrontendCrep FrontendLoops FrontendWords CompilerConfig Stack RawCalls StackAllocation StackRemoval StackNames FrontendSimplify FrontendStructs FrontendGlobals Target Complete Sections ConcreteCertificate Frontend.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_to_labProof stack_rawcallProof word_gcFunctions lab_filterProof backendProof word_simpProof data_to_word_gcProof.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.semantics.proofs Require semanticsProps evaluateProps.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From InitE.Target Require Configuration ReducedTypes RegisterNameFacts ReducedEncoderCases.
From Stdlib.Sorting Require Permutation.
Module QdNW.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu QdC Qlf QjE Qau QG7 QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QbK QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QKz QJM QcF Qxj QDr.
Import SiteTracker Qpf Qs5 QzY QCT.
Import Qar QKO Qh6.
Import QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QIV QD4 QIQ QKZ QbM QxL QJ Qab QzS Qba.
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
Import Qao QQ Qaa Qk5 Qkm QjN QzQ Qhh Qqp Qjr QBw.
Import QzQ Qhh Qqp Qjr QTT QdNV QdNM QBw Qyb QdMy QdNK QdNL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiQ en msg ->Yl en msg 96=panSem.Word n ->Yl en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YhrT en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Ykmm en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiW z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->YZ z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiQ z m ->Yl z m 96=panSem.Word size ->Yl z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Yfj z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yl p m i=Yl z m i).
{ intros i I;unfold Yl;apply Upper;rewrite Yo by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yfzh p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymv g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok Ybl g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdNW.
Module QdNX.
Import byte.
Import QFW QD5 QpN Qdu QBp QwY Qbs QHh QHj QEk QH6 QzU Qmq QKr QKs QKj QKt QFH QGf QJM Qxj QDr Qaq Qpf Qs5 QzY.
Import QCT QKO MessageFields.
Import Qa6 QFV Qyp QKp QGM Qy3 QIV QD4 QIQ QKZ QxL QzS QKI QjN Qqp QTT QiP QLT QaM Qgn Qss QE5 QEE Qfo Qpx QFZ QyJ QFy Qk5.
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
Import Qqd Qq5 QlN Qsl Qsk Qr2 Qsm QvL Qsp QwV Qse QoM QlH QoJ Qrr QoV Qq8 QoQ Qaj QqQ Qok Qlr Qnt QhQ Qha QoF Qrb Qp1 QjB Qqn QpH Qq3 Qou QnY QoI Qo1 Qrz Qjw Qao.
Import SiteTracker QdL Qcu QaX.
Import Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn QT Qag Qcf QiS Qjf Qn3 QmG Qol QbJ QbM QaH Qac Qm3 Qjz Qnr QY Qnw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qtf Qfa Qmx QcF Qlm.
Import QvD QwK QwF IRBackCapBuilderShift.
Import QgO Qh6 Qv6 QdA Qas.
Import QaF FrameIterationWork Qah QQ Qbz Qiv Qai.
Import QJ Qab Qwk Qsc QfY Qfp QpV QN QG Qlf Qau Qvv QjE Qt3 QPc QEZ Qly Qck Qkl QbW Qkm.
Import QBw Qyb.
Open Scope N_scope.
Import ListNotations.
Import QSZ QdMy QdNW QdNS.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
  Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s -> (forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeB x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yfq h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yklh b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yaa _ _ _ _ L)as Ry.
pose proof(YbD _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybl)as ->.
{ rewrite(Qcf.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybl g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybl,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywc input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(Ydw(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymv g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdE4(quiet_op b)y vs Ybl ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeV input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdNX.
Module QdNY.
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
Import Qqd QdA Qh2 QbW QdU Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq Qac QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qkj Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qh2 Qhn.
Import QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qac Qm3 Qjz Qnr QY Qnw Qaw QbW QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QN QG Qla.
Import Qlf Qau Qvv QqA QdD QjE Qt3 Qfo Qrt Qdf QyE QAY Qyb.
Open Scope N_scope.
Import Qem Qf3 QQB QdMy QdNM QdNT QaF QcYh QSZ QdNS QdNX.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->fst(evaluate(Yz,s))=None -> (forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->reached Yz s(Yh(Yax(quiet_op b)))h ->Yj h=Yj s ->pairs_ok(Yh(Yax(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(Yyz s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(YeB x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(YidN input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdNY.
Module QdNZ.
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
Import QT QN QU Qa1 Qam Qax Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6 QB5.
Import MessageFields.
Import alignment.
Import QRj QkN Qa59.
  Definition Ykmn:=List.skipn 3 YapF.
Example code_store_suffix:after_stores 10 YaeK=Seq(Store(message_slot 104)(local_arg "code_address")) (write_fields Ykmn YaeL).
Proof. reflexivity. Qed.
Theorem Ykmo {F} (s t:state 64 F)m parent gas bank n transfer ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->YapN s gas bank ->Ya s(strlit "code_address")n ->Ya s(strlit "transfer")transfer ->evaluate(YaeK,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\Yl t m 104=panSem.Word n/\Yl t m 136=panSem.Word transfer.
Proof.
intros M P(Sc&G&B&V&tr&stat&dis&Tr&St&Dis)N Tr' E;unfold Ya in Tr';rewrite Tr in Tr';injection Tr' as<-.
destruct(YapQ 10 _ _ _ _ E)as(u&Loc&Run).
rewrite code_store_suffix in Run;destruct(YcV _ _ _ _ _ _ Run)as(v&Store&More).
destruct(local_store_frame u v m(strlit "code_address")n 104 ltac:(unfold Ya;rewrite Loc;exact M)ltac:(unfold Ya;rewrite Loc;exact N)Store)as(Lv&Cell&Other).
assert(Sv:scalar_inputs v)by(unfold scalar_inputs,Ya;rewrite Lv,Loc;exact Sc).
destruct(YapI Ykmn _ _ _ m ret ltac:(unfold Ya;rewrite Lv,Loc;exact M)Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12)More)as(z&Lz&Keep&End).
assert(L:locals z=locals s)by congruence.
destruct(YaeP z t m parent tr stat dis ret)as(d&Old&Result&Depth&Flag&Last);try solve[unfold Ya;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold Yl;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Theorem Ykmp {F} (s t:state 64 F)fp sp gas bank n transfer ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapN s gas bank ->Ya s(strlit "code_address")n ->Ya s(strlit "transfer")transfer ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\Yl t m 104=panSem.Word n/\Yl t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(YTn _ _ _ Read)as([parent] & ->).
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&V&Look&New&Fields& ->).
injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[code set_var set_locals]in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(YapO st u fp sp val C Sp Fp Order New)as(m& -> &_)end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(Ykmo st z m parent gas bank n transfer ret eq_refl eq_refl(YapP s u parent m gas bank Args)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T)Fields)end.
Qed.
End QdNZ.
Module QdNa.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qlf QjE Qau QBp QwY Qjf Qbs Qss QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp QFH QGf QJM QcF Qxj QDr.
Import Qaq SiteTracker Qpf Qs5 QzY QCT.
Import Qar QvP QKO Qh6.
Import QaM MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ Qky QIV QD4 QIQ QKZ QbM Qac QxL Qai QJ Qab QzS QY QG.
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
Import Qao QQ QKI Qn2 Qkm QjN QBw.
Import QTT QBw Qyb QdMy QdNK QdNL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaJ QiP QfT QlJ Qbo Qav Qci Qky Qyp QKp QvP QdMa QdNM QdNZ.
  Local Abbreviation creation_calls:=(Ylk[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]Yc4=Some Y7F/\ excludes_site(Ylk[strlit "start_child"])(fun _=>true)(before_mark message_mark Yc4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaF message_mark YmW)(functions guestAst)=true/\ forallb(YaF message_mark YjX)(functions guestAst)=true/\excludes_site message_mark YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbU g c x ->YN c(strlit "start_child")args ->exists m,reached YbU g Yc4 m/\lreach Yc4 m c x.
Proof.
intros L Here.
pose proof(Yu8[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yu8[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbU gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeE _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YZJ _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yhs gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeE _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YZJ _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YggC=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YggC extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YbU g0 ->lower<=clock x ->lreach YbU g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yl x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Ylk[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yc4 _ g c x Cut Free(Yu8[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y7F in Lv.
destruct(Ygc _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YKJ(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:YZ v).
{ refine(Yli message_mark start v Y7F lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Ykmp en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YWV in Tail.
destruct(YeE _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YfU(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdNa.
Module QdNb.
Import byte.
Import QFW QlN QD5 Qqd Qq5 QpN Qdu Qav Qbc QdC Qlf QjE Qau QBp QwY Qjf Qbs Qss.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QHh QHj QEk Qas QiS QH6 QzU Qmq QKr QKs QKj QKt Qfp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV Qyp QKp QGM Qy3 QdA QZ QT QU QIV QD4 QIQ QKZ Qao QxL QJ Qab QzS QY QN QFH QGf QJM QcF Qxj QDr Qaf QjN Qkm Qam.
Import SiteTracker Qpf Qs5 QzY QCT QbM.
Import QvP QKO QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yh3:=(Yh guestFn_frame_start).
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT QU Qav QdC Qaf QJ QN.
Import QBw Qa2j QacV.
Local Opaque evaluate Yi guestAst.
Import QdMy Qjz QacV Qbc.
Local Opaque evaluate Yi guestAst.
Import QdNK QU Qam QvP QgO QdNO QaM Qbo.
Local Opaque evaluate Yi guestAst.
  Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YvB Yk8.
Definition ca_body:=match Yk8 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Ylk[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)after_msg) /\ Yk8=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\ ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\ prefix_target dispatch_site[strlit "msg"]after_msg=Some Yk8/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\ forallb(YaF dispatch_site below)(functions guestAst)=true/\ reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(YdD _(@Yb3 F 3)p Pure u t r(YJ _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YJ _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yl en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeE _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YfU _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YmH _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdJ en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yu8[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Yk8 s c x ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YkmS _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Yk8(eq(msg+n2w 104)%w)C _(reached_trans _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YmH _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybg v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeE _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YE4 _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YfU _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YfU _ _ _ _ _ _ In Here No).
Qed.
End QdNb.
Module QdNc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QbfP QlV QcOP QCA QxG QcN0.
Import QCT QHh QHj QEk QdA Qb3 QT Qag Qcf QiS QbK Qbj QbM Qmq QKr QKs QKj QKt Qfp Qs5 Qae.
Import Qss QgL QwQ Qbff Qez Qas QZ Qhh QU QD4 QcLZ Qxy QaF Qaa Qao Qah QaE Qte Qsr QQ QcOQ Qac Qai QJ QbX Qab QH6 QcR6 QcR7 QzU Q4h QcVr QcOR QzS QY QN Qkl QG Qay Qar Qlf QjE Qau QcVs.
Import QbfB QbfC SiteTracker QjN Qkm QvP QdMa QKI QdMq QdMr QKO QdMs QdMt QdMu QdMv QdMw QgO Qh6 QDr QcF QzY Qpf QJM.
Open Scope N_scope.
Import ListNotations.
Import Qbg6 QdMx QdMy QdNK QdNL QdNb.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywv w msg ->QJ.entry_call w(strlit "start_child")Yfxg p ls rt -> (exists m,Ya w(strlit "cm")m/\Yl w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yit w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6l w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YiP en0).
assert(Frame:Yj s=Yj w)by reflexivity.
assert(Seed:Yi9j s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YoH w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yci w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDj w s msg Frame Seed Launch)as Start.
destruct(YXa s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yu8 _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YfU _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-   clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YgM s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y9Q en0 z).
{ apply YggI;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YgM,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YgM Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiW z(strlit "csnap"::YfT)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YiP;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4m s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ykld input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhJ e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ykle bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yklg bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfq s ev rec(proj1(proj1(YhJ e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yklf cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YZA input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yl;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Lz))as At.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcf.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoH z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Lz)).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yo by lia;lia]. }
assert(ReadZ:Yct bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yci s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(Yfc z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Yda cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YIX cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YZB key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YiP,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yl entry m 104=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yl;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yl en1 q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya8 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yo by lia;lia.
Qed.
End TrackCache.
End QdNc.
Module QdNd.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qss QXM QgL Qyp QFa QI2 QZ QcMT Qfs Qte Qsr Qpx QbX QcOd QcR3 QcVk Q4h QcVn Qmq Q6p QjE Qau Qqd QnK Qan Qa4 Qao QaE Qbq QaR QaH Qac Qaj Qq5 QlN Qsl Qsk Qr2 Qsm QhQ Qha QY QjB QT QvL Qsp QfJ QwV Qv6.
Import QdA Qas QdU QaF FrameIterationWork QbE Qah QQ Qbz Qiv Qai QJ Qab Qwk Qsc QfY Qfp QpV QeC QN QG Qp7 Qar.
Import QdJ Qaf QIP QzU Qc0 Qlf Qkh Qa0 QkJ QcOF Qky Qxy QzS Q2E Qay SiteTracker QcF QdMd QdMg QdMo QdMp QdMx Qlm QgO Qh6.
Open Scope N_scope.
Import ListNotations.
Import QbM Qt3 QdMy QdNa QdNc Qaw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section TrackCache.
Context(cacheTag:Ygj).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya6 start ws ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->Yj e=Yj a ->evaluate(Yz,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yl a ev 168=Yl a msg 152 ->Yky a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb8 a tx -> (forall spec,List.In spec tx_rows ->Ygy a tx spec) ->Yda cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(YfG d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](YfG d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yaa _ _ _ _ L)as Rc.
assert(b=YbU)as ->.
{ rewrite(Qcf.entry_body caller _ _ _ _ _(YJ _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbD _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YZO d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(YklQ root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(YklZ input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(YklM cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Ysc cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(Yd5 a pre en bs tx Eq Spre))].
refine(conj(YhJ e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(YfE pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YiV a pre en _ _ _ _ _ _ Pass(Ypp pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbU en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(Yaa _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qaw.Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=Yfxg)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1 D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdNd.
Module QdNe.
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
Import Qqd QdA Qb3 Qh2 QdU QmN Qao QbN QbE Qbz QhM Qiv Qo9 Qer Qq5 QlN Qsl Qsk Qr2 Qsm Qlq Qfp Qla Qki.
Import QvL Qsp.
Import QfJ Qeh Qdf QdD Qh6 Qlm QwV Qse QoM QlH Qf1 QoJ.
Import BBCopy.
Import Qab Qrr QoV Qq8 QoQ.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QaQ QN QG Qa3 Qco.
Import Qqn QpH QcO QfY Qq3 Qou Qah Qhn Qbq QT QaK QnY QoI Qo1 Qrz Qjw Qig.
Import Qao.
Import SiteTracker.
Import QdL Qcu QaX Qh8 Qco QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qa4 Qnd Qkj Qgk Qfs Ql8 Qa3 QmI Qbq QaR QjW Qh2 Qhn.
Import QZ QT QiS Qjf QaG Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr Qnw Qaw QpO QgU.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs QuA Qki Qtf Qfa Qmx QcF Qlm QcK QeH QvD QwK.
Import QwF IRBackCapBuilderShift Qh6.
Import Qv6.
Import QdA Qb3 Qas QdU Qcl QaF FrameIterationWork QbN QbE Qah QQ Qbz Qiv Qai QJ Qab Qer Qwk Qsc QfY Qf1 Qfp QpV Qud QkQ QaQ QN QG Qla Qp7.
Import Qlf Qau Qvv QkJ QqA QdD QjE Qt3.
Open Scope N_scope.
Import QdMy QdNd.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YlR start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaH x ev rec tail ->YjA bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(YfG d)h ->Yj h=Yj s ->pairs_ok(YfG d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaH x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yae s ev)by(change(Yae(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfA bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yg6 start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(YiH x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YkW s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YlQ s)by exact(Ylh x s Begin Core0).
assert(Links:Yaw s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yjz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaH s ev rec tail).
{ unfold YaH;rewrite Eg;exact(conj Ev(conj Cur(YhF x s ev rec _ Em Spill))). }
assert(Reads:Yb2 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgF s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yhl x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcH s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcH(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YCK s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity).
pose proof(YvQ start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Ywt input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybt s ev 168)as C1;pose proof(Ybt s msg 152)as C2.
assert(Same:Yl s ev 168=Yl s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yky s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YyR s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnZ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yq1;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdNe.
Module QdNf.
Import Qse QoM QlH QoJ.
Import BBCopy.
Import QY Qab Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa4 QaG QaR QaH QJ QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QjB QcB QN QG Qa3.
Import Qqn QpH QcO QfY Qq3 Qou Qhn Qep Qbq QT QnY QoI Qo1 Qrz Qjw Qig.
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
Import Qao.
Import SiteTracker.
Import Qf2 Qbz QdL Qcu QaX Qh8 QjJ QcB Qj0 QcO QiW Qr3 Qig QqR QqI QqF QqG.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qkj QaF Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn Qep.
Import QZ QT Qcf QiS Qjf QaG Qn3 QmG Qol QbM QaH Qm3 Qjz Qnr QJ Qab QY Qnw QpO QN QgU QG.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import QrU Qr4 QrS Qqs.
Import panSem.
Import QuA Qtf Qfa Qmx Qav QcF Qlm QcK QcL QgY.
Import QaF FrameIterationWork Qny.
Import QvD QwK QvM Qvm.
Open Scope N_scope.
Import QwF Qh6.
Import Qep Qem Qf3 Qa3 Qfo Qvm QvM Qny SiteTracker QBw QgO QSZ Quk IRBackCapBuilderShift Qp7.
Import Qa6g QIH QdMy QdMz QdN0 QdNU QdNY QdNe.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yj s=Yj x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdK s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Yklk x ev credit Act Pot)as Low.
split;[apply(YsK x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybn,Yl in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ Ynt Ykll))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yax(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ Ynt Ykll))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=YfG d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds Ynt)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
  Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_alt_bn128_pairing_check"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Yth(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YR=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yf3 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YR h ->evaluate(YR,h)=(None,t) ->pairs_ok YR h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yf3 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(Ybk _ _ _(Yad _ _ covered_ground_holds(Yad _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(Ysz start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(YgR start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YnS(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YR h Yl1 e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(YgR h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Yklj f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YWT 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YxA 3 _ _ _ _ At)(YDG 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YxA 3 _ _ _ _ He))as V.
exact V.
Qed.
End QdNf.
Module QdNg.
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
Import Qa4R Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
  Section Cost.
Context {a:N} {c F:Type}.
Implicit Types(p q:wordLang.prog a) (s:wordSem.state a(N*c)F).
Definition escape(r:option(wordSem.result a)) :N:=match r with Some(wordSem.Exception _ _) =>1|_=>0 end.
Definition charged R b p s:=budget R b p s+escape(fst(wordSem.evaluate(p,s))).
Lemma Ykmq ac s:YuT 0 ac(wordLang.Tick,s).
Proof.
goal_intro. wev Hev. cbn[comp]in Hcomp. injection Hcomp as<- <- <-.
pose proof H as HS0. sr_destr HS0.
exists 0. rewrite set_clock_add0,ev_tick, <- Hclock.
destruct(wordSem.clock s=? 0)eqn:Ec;injection Hev as<- <-.
- eexists;eexists;split; [lia|]. split; [reflexivity|]. cbn[option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state,empty_env. ws_fields. stk_fields. split; [symmetry;exact Hffi2|exact Hclock].
- eexists;eexists;split; [lia|]. split; [reflexivity|]. cbn[option_map]. rewrite bd_neq_false.
apply state_rel_dec_clock,H.
Qed.
Lemma raised ac n s R:YuT(charged R 0(wordLang.Raise n)s)ac(wordLang.Raise n,s).
Proof.
destruct(wordSem.evaluate(wordLang.Raise n,s))as[z u]eqn:E.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls[run[good _]]. congruence. }
eapply widen with(b:=1); [|apply Yalk;reflexivity].
unfold charged. rewrite E. wev E.
destruct(wordSem.get_var n s); [|injection E as<- _;contradiction].
destruct(wordSem.jump_exc s)as[[v[x y]]|];injection E as<- _; [cbn[fst escape];lia|contradiction].
Qed.
Lemma Ykmr R b d ac p q s:YuT(charged R b p s)ac(p,s) -> (forall u,wordSem.evaluate(p,s)=(None,u) ->YuT(charged R d q u)ac(q,u)) ->YuT(charged R(b+d) (wordLang.Seq p q)s)ac(wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact(sequence_simulation ac p q s _(charged R d q)first next)].
unfold Yall,charged,budget. rewrite wev_seq. destruct(wordSem.evaluate(p,s))as[r u]eqn:E.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as le1.
destruct r as[r|];cbn[fst snd escape].
- rewrite bool_decide_eq_false_2 by discriminate;cbn[fst snd escape];lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct(wordSem.evaluate(q,u))as[z v]eqn:D. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D))as le2.
replace(wordSem.clock s-wordSem.clock v)with((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Ykms R b d ac cmp r ri p q s:YuT(charged R b p s)ac(p,s) ->YuT(charged R d q s)ac(q,s) ->YuT(charged R(N.max b d) (wordLang.If cmp r ri p q)s)ac(wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact(branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold Yalm,charged,budget. rewrite(wordSem.evaluate_eqn(wordLang.If cmp r ri p q)s).
cbn[wordSem.evaluate_body]. destruct(wordSem.get_var r s)as[x|]; [|apply N.le_0_l].
destruct(wordSem.get_var_imm ri s)as[y|]; [|apply N.le_0_l].
destruct(wordSem.word_cmp cmp x y)as[[|]|]; [lia|lia|apply N.le_0_l].
Qed.
Lemma Ykmt R b ac names p en s:b<=R -> (forall x,wordSem.cut_state(names,LN)s=Some x ->YuT(charged R b p x)ac(p,x)) -> (forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->wordSem.cont_loop r=true ->wordSem.clock u<>0 ->YuT(charged R b(wordLang.Loop names p en) (wordSem.dec_clock u))ac(wordLang.Loop names p en,wordSem.dec_clock u)) ->YuT(charged R b(wordLang.Loop names p en)s)ac(wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact(loop_step ac names p en s(charged R b p) (charged R b(wordLang.Loop names p en))body again)].
unfold Yaln,charged,budget. rewrite(wev_loop names p en s).
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X; [|apply N.le_0_l].
pose proof(proj1(wcut_state_fields _ _ _ X))as Xc. rewrite Xc.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ U))as Uc. rewrite Xc in Uc.
destruct(wordSem.cont_loop r)eqn:Loop.
- assert(A:escape r=0)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity). rewrite A. destruct(wordSem.clock u=?0)eqn:H.
+unfold wordSem.flush_state;cbn[fst snd escape];ws_fields;lia.
+apply N.eqb_neq in H.
destruct(wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u))as[z v]eqn:V. cbn[fst snd escape].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ V))as Vc.
unfold wordSem.dec_clock in Vc|- *;ws_fields.
replace(wordSem.clock s-wordSem.clock v)with((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v))by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r;lia.
- rewrite N.add_0_r. destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:Br; [apply bool_decide_spec in Br;subst r|destruct r as[[| | | | | | |]|];reflexivity].
destruct(wordSem.cut_state(en,LN)u)as[v|]eqn:V; [|reflexivity].
cbn[fst snd escape]. rewrite(proj1(wcut_state_fields _ _ _ V));reflexivity.
Qed.
End Cost.
End QdNg.
Module QdNh.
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
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QdNg.
Import code.
  Section Segments.
Context {a:N}.
  Definition premium(dest:option N) :=match dest with|Some n=>if n=?66 then 2 else 0|None=>2 end.
Definition Ykmu(p:wordLang.prog a) :=match p with wordLang.Tick=>true|_=>false end.
Fixpoint Yne(p:wordLang.prog a) :=match p with|wordLang.Seq l r=>combine(fun b d=>if Ykmu l then b+d-2 else b+d) (Yne l) (Yne r) |wordLang.If _ _ _ l r=>combine N.max(Yne l) (Yne r) |wordLang.Loop _ body _=>match Yne body with Some b=>if b<=?1 then Some b else None|None=>None end|wordLang.Call None d _ None=>Some(premium d) |wordLang.Call None _ _(Some _)=>None|wordLang.Call(Some(_,(_, (ret,_))))d _ h=>combine(fun x y=>premium d+N.max x y) (Yne ret) (match h with Some(_, (q,_))=>Yne q|None=>Some 0 end) |wordLang.Tick|wordLang.Raise _=>Some 0|_=>Yali p end.
Definition program_rate(ds:list(N*(N*wordLang.prog a))) :=List.fold_right(fun f acc=>combine(fun b=>N.max(b-premium(Some(fst f)))) (Yne(snd(snd f)))acc) (Some 1)ds.
Definition priced_code(code0:num_map(N*wordLang.prog a))rate:=forall idx ns p,lookup idx code0=Some(ns,p) ->exists b,Yne p=Some b/\ b<=rate+premium(Some idx).
Lemma program_rate_sound ds rate:program_rate ds=Some rate ->priced_code(fromAList ds)rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
induction ds as[|[i[m q]]ds IH]in rate,computed,L|-*; [contradiction|].
change(combine(fun b=>N.max(b-premium(Some i))) (Yne q) (program_rate ds)=Some rate)in computed.
destruct(Yne q)as[x|]eqn:X,(program_rate ds)as[y|]eqn:Y;try discriminate computed.
injection computed as<-. destruct L as[E|L].
- injection E as<- _<-;eexists;split; [exact X|]. unfold premium;lia.
- destruct(IH _ eq_refl L)as[b[B le]];exists b;split; [exact B|lia].
Qed.
Lemma priced_no_install p:forall b,Yne p=Some b ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p b B;destruct p;cbn[Yne Yali]in B;unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate B;try exact Logic.I;try discriminate.
- destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];cbn[combine]in B;try discriminate.
all:try unfold combine in B;repeat match type of B with context[match Yne ?q with _=>_ end]=>destruct(Yne q)eqn:? end;try discriminate.
all:repeat split;try discriminate;first[eapply IH;eassumption|exact Logic.I].
- unfold combine in B;destruct(Yne p1)eqn:X,(Yne p2)eqn:Y;try discriminate.
split; [eapply IH;exact X|eapply IH;exact Y].
- unfold combine in B;destruct(Yne p1)eqn:X,(Yne p2)eqn:Y;try discriminate.
split; [eapply IH;exact X|eapply IH;exact Y].
- destruct(Yne p)eqn:X;try discriminate. eapply IH;exact X.
Qed.
End Segments.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F).
Lemma continuation_price ret dest args h b r u q y:Yne(wordLang.Call ret dest args h)=Some b ->YI5 ret h r u=Some(q,y) ->exists d,Yne q=Some d/\ premium dest+d<=b.
Proof.
destruct ret as[[vs[live[p labels]]]|]; [|destruct h;simpl;discriminate].
destruct h as[[v[handler labels']]|];cbn[Yne YI5];unfold combine;destruct(Yne p)eqn:P;try discriminate.
all:repeat match goal with|- context[match Yne ?t with _=>_ end] =>destruct(Yne t)eqn:? end;try discriminate.
all:intros E;injection E as<-;destruct r as[[| | | | | | |]|];try discriminate;repeat match goal with|- context[match wordSem.pop_env ?st with _=>_ end]=>destruct(wordSem.pop_env st)end;try discriminate;intros E;injection E as<- <-;eexists;split;first[eassumption|lia].
Qed.
Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Lemma priced_code_preserved R b(p:wordLang.prog a)s r u:priced_code(wordSem.code s)R ->Yne p=Some b ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code;split; [exact run|].
split; [eapply priced_no_install;exact price|]. intros i n q found.
destruct(table i n q found)as[d[D _]];eapply priced_no_install;exact D.
Qed.
Lemma child_credit ret dest args h s p x:call_child ret dest args h s=Some(p,x) ->exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ premium(Some idx)<=premium dest.
Proof.
intros C. destruct(Yalq _ _ _ _ _ _ _ C)as(_&_&i&n&L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _=? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as<- _. exists d,m;split; [exact E|lia].
+injection C as<- _. exists d,m;split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. destruct(_=?_);lia.
Qed.
Lemma Ykmv ret dest args h b:Yne(wordLang.Call ret dest args h:wordLang.prog a)=Some b ->premium dest<=b.
Proof.
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler labs]]|];cbn[Yne combine];try unfold combine;repeat match goal with|- context[match Yne ?p with _=>_ end]=>destruct(Yne p)end;try discriminate;intros E;injection E as<-;lia.
Qed.
Lemma Ykmw ac R b ret dest args h s: (forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->YuT(budget R(R+premium dest)p x)ac(p,x)) -> (forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->wordSem.evaluate(p,x)=(r,u) ->YI5 ret h r u=Some(q,y) ->YuT(budget R b q y)ac(q,y)) ->YuT(budget R(premium dest+b) (wordLang.Call ret dest args h)s)ac(wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct(wordSem.clock s=?0)eqn:zero.
{ apply N.eqb_eq in zero. eapply widen; [apply(N.le_0_l)|].
change(YuT(0+0)ac(wordLang.Call ret dest args h,s)).
apply Yalt;intros;contradiction. }
apply N.eqb_neq in zero. destruct(call_child ret dest args h s)as[[p x]|]eqn:C.
2:{ eapply widen; [apply N.le_0_l|]. change(YuT(0+0)ac(wordLang.Call ret dest args h,s)).
apply Yalt;intros;congruence. }
destruct(wordSem.evaluate(p,x))as[r u]eqn:E.
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs n bs' n' sp ls[run[good _]]. congruence. }
pose proof(Yals _ _ _ _ _ _ _ _ _ _ _ C zero E D ok)as path.
pose proof(proj1(proj2(Yalq _ _ _ _ _ _ _ C)))as Xc.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(B:forall q y,call_child ret dest args h s=Some(q,y) ->wordSem.clock s<>0 ->YuT(budget R(R+premium dest)p x)ac(q,y)).
{ intros q y found nz. rewrite C in found;injection found as<- <-. exact(body p x eq_refl nz). }
destruct(YI5 ret h r u)as[[q y]|]eqn:K.
- pose proof(proj2(Yalr _ _ _ _ _ _ K))as Yc.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ path))as Vc.
eapply widen with(b:=budget R(R+premium dest)p x+budget R b q y).
+unfold budget. rewrite E,D,path;cbn[snd]. rewrite Xc,Yc.
replace(wordSem.clock s-wordSem.clock v)with(1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v))by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r;lia.
+apply Yalt; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found;injection found as<- <-. rewrite E in run;injection run as<- <-.
rewrite K in next;injection next as<- <-. exact(cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with(b:=budget R(R+premium dest)p x+0).
+unfold budget. rewrite E,D;cbn[snd]. rewrite Xc.
replace(wordSem.clock s-wordSem.clock u)with(1+((wordSem.clock s-1)-wordSem.clock u))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia.
+apply Yalt; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found;injection found as<- <-. rewrite E in run;injection run as<- <-. congruence.
Qed.
Lemma charged_call ac R b ret dest args h s: (forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->YuT(budget R(R+premium dest)p x)ac(p,x)) -> (forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->wordSem.evaluate(p,x)=(r,u) ->YI5 ret h r u=Some(q,y) ->YuT(charged R b q y)ac(q,y)) ->YuT(charged R(premium dest+b) (wordLang.Call ret dest args h)s)ac(wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls[run[good _]]. congruence. }
eapply widen with(b:=budget R(premium dest+ (b+escape z)) (wordLang.Call ret dest args h)s).
- unfold charged,budget. rewrite D;cbn[fst];lia.
- apply Ykmw; [exact body|]. intros p x r u q y C nz E K.
pose proof(Yals _ _ _ _ _ _ _ _ _ _ _ C nz E D ok)as path. rewrite K in path.
eapply widen; [|exact(cont p x r u q y C nz E K)].
unfold charged,budget. rewrite path;cbn[fst];lia.
Qed.
Lemma reserve R b cap ac p s:b<cap ->YuT(charged R b p s)ac(p,s) ->YuT(budget R cap p s)ac(p,s).
Proof.
intros lt. apply widen. unfold charged,budget.
destruct(fst(wordSem.evaluate(p,s)))as[[| | | | | | |]|];cbn[escape];lia.
Qed.
  Lemma Ykmx R d ac q s:2<=R -> (forall u,wordSem.evaluate(wordLang.Tick,s)=(None,u) ->YuT(charged R d q u)ac(q,u)) ->YuT(charged R(d-2) (wordLang.Seq wordLang.Tick q)s)ac(wordLang.Seq wordLang.Tick q,s).
Proof.
intros pos next. eapply widen; [|exact(sequence_simulation ac wordLang.Tick q s _(charged R d q) (Ykmq ac s)next)].
unfold Yall,charged,budget. rewrite wev_seq.
rewrite(wordSem.evaluate_eqn wordLang.Tick);cbn[wordSem.evaluate_body].
destruct(wordSem.clock s=?0)eqn:T.
- apply N.le_0_l.
- apply N.eqb_neq in T. rewrite bool_decide_eq_true_2 by reflexivity.
destruct(wordSem.evaluate(q,wordSem.dec_clock s))as[z v]eqn:E.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as C.
change(wordSem.clock v<=wordSem.clock s-1)in C.
cbn[fst snd]. change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1).
replace(wordSem.clock s-wordSem.clock v)with(1+(wordSem.clock s-1-wordSem.clock v))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r. lia.
Qed.
Lemma Ykmy ds n: @program_rate a ds=Some n ->1<=n.
Proof.
induction ds as[|[i[m p]]ds IH]in n|-*.
- cbn;intros[= <-];lia.
- cbn[program_rate List.fold_right snd fst];fold(program_rate ds). unfold combine.
destruct(Yne p), (program_rate ds);try discriminate. intros[= <-]. specialize(IH _ eq_refl);lia.
Qed.
Theorem segment_simulation ac rate cap(positive:2<=rate) :forall p s b,wordSem.clock s<=cap ->priced_code(wordSem.code s) (rate-1) ->Yne p=Some b ->YuT(charged rate b p s)ac(p,s).
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st0 base S table price;try solve[eapply widen with(b:=base); [unfold charged,budget;etransitivity; [apply N.le_add_r|apply N.le_add_r]|apply Yalk;exact price] |injection price as<-;apply raised|eapply widen; [apply N.le_0_l|apply Ykmq]].
- pose proof(Ykmv _ _ _ _ _ price)as cover.
match type of cover with premium ?dest<=_=>replace base with(premium dest+ (base-premium dest))by lia end.
apply charged_call.
+intros q x C nz. destruct(Yalq _ _ _ _ _ _ _ C)as(code&clk&idx&n&found).
destruct(child_credit _ _ _ _ _ _ _ C)as(j&m&L&P).
destruct(table _ _ _ L)as(d&D&le).
eapply reserve with(b:=d).
*lia.
*eapply(lower(wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D].
+intros p x r u q y C nz E K. destruct(Yalq _ _ _ _ _ _ _ C)as(code&clk&idx&n&found).
destruct(table _ _ _ found)as(d&D&le). destruct(continuation_price _ _ _ _ _ _ _ _ _ price K)as(e&Q&bound).
destruct(Yalr _ _ _ _ _ _ K)as[Yc Yk]. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(T:priced_code(wordSem.code x) (rate-1))by now rewrite code.
pose proof(priced_code_preserved _ _ _ _ _ _ T D E)as Ucode.
eapply widen with(b:=charged rate e q y); [unfold charged,budget;lia|].
eapply(lower(wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q].
- cbn[Yne]in price. unfold combine in price.
destruct(Yne p1)as[b|]eqn:B,(Yne p2)as[d|]eqn:D;try discriminate.
injection price as<-. destruct(Ykmu p1)eqn:T.
{ assert(Eq:p1=wordLang.Tick)by(destruct p1;try discriminate;reflexivity).
subst p1. injection B as<-. apply Ykmx;[exact positive|].
intros u E. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;[lia|now rewrite(priced_code_preserved _ 0 wordLang.Tick _ _ _ table eq_refl E)|reflexivity]. }
apply Ykmr.
+apply IHp1;try assumption;auto;lia.
+intros u E. pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)). apply IHp2;try exact eq_refl;try lia.
now rewrite(priced_code_preserved _ _ _ _ _ _ table B E).
- cbn[Yne]in price. unfold combine in price.
destruct(Yne p1)as[b|]eqn:B,(Yne p2)as[d|]eqn:D;try discriminate.
injection price as<-. apply Ykms; [apply IHp1|apply IHp2];try assumption;try reflexivity;lia.
- assert(L:Yne p=Some base/\ base<=1).
{ cbn[Yne]in price. destruct(Yne p);try discriminate.
destruct(_<=?_)eqn:Z;try discriminate. injection price as<-;split;[reflexivity|now apply N.leb_le]. }
destruct L as[P L]. apply Ykmt; [lia| |].
+intros x C. apply IHp; [rewrite(proj1(wcut_state_fields _ _ _ C));exact S|now rewrite(cut_code _ _ _ C)|exact P].
+intros x r u C E again nz. pose proof(proj1(wcut_state_fields _ _ _ C))as clk.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Uc.
assert(T:priced_code(wordSem.code x) (rate-1))by now rewrite(cut_code _ _ _ C).
pose proof(priced_code_preserved _ base p _ _ _ T P E)as Ucode.
apply(lower(wordSem.clock(wordSem.dec_clock u))); [unfold wordSem.dec_clock;ws_fields;lia|apply N.le_refl|change(priced_code(wordSem.code u) (rate-1));now rewrite Ucode|exact price].
Qed.
Corollary entry_simulation ac ds rate dest args s:program_rate ds=Some rate ->premium dest=0 ->wordSem.code s=fromAList ds ->YuT((rate+1)*wordSem.clock s)ac(wordLang.Call None dest args None,s).
Proof.
intros score zero table. pose proof(Ykmy _ _ score). eapply widen with(b:=budget(rate+1)0(wordLang.Call None dest args None)s).
- unfold budget;rewrite N.add_0_l;apply N.mul_le_mono_l;lia.
- apply Yalu.
+intros q x C nz. destruct(Yalq _ _ _ _ _ _ _ C)as(code0&clk&idx&n&found).
destruct(child_credit _ _ _ _ _ _ _ C)as(j&m&L&P). rewrite table in L. destruct(program_rate_sound ds rate score _ _ _ L)as(d&D&le).
apply(reserve _ d); [lia|].
apply(segment_simulation ac(rate+1) (wordSem.clock x)ltac:(lia)); [lia| |exact D].
rewrite code0,table,N.add_sub. exact(program_rate_sound ds rate score).
+intros p x r u q y C nz E K. discriminate K.
Qed.
End Soundness.
Example optimized_rate:program_rate WordPipeline.optimized=Some 1.
Proof. vm_compute. reflexivity. Qed.
End QdNh.
Module QdNi.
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
Import QdNh.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry:forall ds rate ac start(s:wordSem.state a(N*c)ffi_t)k res s1(t:stackSem.state a c ffi_t)lens,program_rate ds=Some rate ->premium(Some start)=0 ->wordSem.code s=fromAList ds ->wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\ res<>SOME wordSem.Error/\ state_rel ac k 0 0 s t lens 0 ->exists ck(t1:stackSem.state a c ffi_t)res1,ck<=(rate+1)*wordSem.clock s/\ evaluate(Call NONE(inl start)NONE,set_clock(clock t+ck)t) = (res1,t1) /\ (n2w 1:word a) <>n2w 0/\ (n2w 2:word a) <>n2w 0/\ if ⌜OPTION_MAP compile_result res=res1⌝ then wordSem.ffi s1=ffi t1/\ wordSem.clock s1=clock t1 else res1=SOME(Halt(Word(n2w 2))) /\ isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\ the(wordSem.stack_limit s1+1) (wordSem.stack_max s1) >wordSem.stack_limit s1.
Proof.
intros ds rate ac start s k res s1 t lens price zero code(Hev&Hres&H).
pose proof H as HS. sr_destr HS.
destruct(entry_simulation ac ds rate(SOME start) [0]s price zero code k 0 0 res s1 t Nil(LENGTH(bitmaps t))Nil(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck&t1&res1&bound&Ev&HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck,t1,res1. split; [exact bound|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res=res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];first[exact HR|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR) |exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR)) |destruct HR as(l0&l&HR0&_);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.
End Run.
End QdNi.
Module QdNj.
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
Import Qa4c ExactAllocation.
Import Qa4f Qa3y Qa4g AllocationInit Qa4h.
Import Qa4i.
    Definition Ykmz {c} (allocated:wordSem.state 64 c HostMemory)out events n:=exists k r u,k<=n/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u) /\ YWv r out/\ events=io_events(wordSem.ffi u).
Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmz allocated out events n ->exists fuel wr v,fuel<=3*n/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\ YWv wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(QdNi.priced_entry WordPipeline.optimized 1 ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens QdNh.optimized_rate eq_refl eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))as(extra&v&z&cost&exec&nz1&nz2&post).
change(extra<=2*k)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.
Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmz allocated out events n ->exists fuel wr v,fuel<=6*n/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\ YWv wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(Yalv t k _ u codeT run ok)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmz allocated out events n ->exists fuel wr v,fuel<=6*n/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\ YWv wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(Yam0 rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem renamed_run_word {c} co rename_oracle bm space nregs lens(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in let removed:=stack_namesProof.make_init YQD(fromAList StackRemoval.removed)rename_oracle s in let before:=stack_removeProof.make_init_any YIz YDX bm space oracle false(asm.addr_offset ac)YzR(fromAList StackAllocation.allocated)removed in let t:=guest_raw_input co before in stack_removeProof.discharge_these false(asm.addr_offset ac)YIz YDX YzR bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->code s=fromAList StackNames.renamed ->compile_oracle s=(I ## (stack_names.compile YQD ## I)) ∘ rename_oracle -> ~use_alloc s -> ~use_store s -> ~use_stack s ->state_rel.state_rel ac nregs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmz allocated out events n ->exists fuel wr v,fuel<=6*n+1/\ stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YWv wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YVx(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YVx raw).
{ apply Yam4;[apply Yam2,guest_allocation_entries|exact empty|apply stack_removeProof.make_init_any_stack_limit|eapply Yam5;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YVx(regs raw)raw=before).
{ apply Yam3; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|unfold YVx;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YVx(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QdNj.
Module QdNk.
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
    End QdNk.
Module QdNl.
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
Import Qa3i.
Import ZArith.
  Record price:=mk_price {
p_next:option Z;p_return:option Z;p_raise:option Z;p_halt:option Z;p_break:list(option Z);p_continue:list(option Z) }.
Definition level(l:list(option Z)) (k:N) :option Z:=List.nth(N.to_nat k)l None.
Definition charge {a} (P:price) (r:option(result a)) :option Z:=match r with|None=>p_next P|Some(Result _)=>p_return P|Some(Exception _)=>p_raise P|Some(stackSem.Halt _) |Some(FinalFFI _)=>p_halt P|Some(stackSem.Break k)=>level(p_break P)k|Some(stackSem.Continue k)=>level(p_continue P)k|Some TimeOut|Some Error=>None end.
Definition nothing:=mk_price None None None None[] [].
Definition Ykn0 z:=mk_price(Some z)None None None[] [].
Definition zmax(x y:option Z) :=match x,y with|Some a,Some b=>Some(Z.max a b) |Some a,None|None,Some a=>Some a|None,None=>None end.
Fixpoint lmax(x y:list(option Z)) :=match x,y with|a::x,b::y=>zmax a b::lmax x y| [],l|l,[]=>l end.
Definition pmax P Q:=mk_price(zmax(p_next P) (p_next Q)) (zmax(p_return P) (p_return Q)) (zmax(p_raise P) (p_raise Q)) (zmax(p_halt P) (p_halt Q)) (lmax(p_break P) (p_break Q)) (lmax(p_continue P) (p_continue Q)).
Definition zshift(d:Z) :=option_map(Z.add d).
Definition pshift d P:=mk_price(zshift d(p_next P)) (zshift d(p_return P)) (zshift d(p_raise P)) (zshift d(p_halt P)) (List.map(zshift d) (p_break P)) (List.map(zshift d) (p_continue P)).
Definition Ykn1 P:=mk_price None(p_return P) (p_raise P) (p_halt P) (p_break P) (p_continue P).
  Definition pthen P Q:=match p_next P with|Some d=>pmax(Ykn1 P) (pshift d Q) |None=>P end.
Section Credit.
Context {a:N} {c ffi_t:Type}.
Definition spent(s u:stackSem.state a c ffi_t) :Z:=Z.of_N(clock s)-Z.of_N(clock u).
  Definition credited(R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) :Prop:=forall(t:bool)r s2 n l cs bs t1,evaluate x=(r,s2) ->r<>SOME Error ->r<>SOME TimeOut ->state_rel(snd x)t1 ->call_args(fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->code_installed(pc t1) (append(FST(flatten t(fst x)n l cs bs))) (labSem.code t1) ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++[0]) ->exists b ck t2,charge P r=Some b/\ (Z.of_N ck<=b+R*spent(snd x)s2)%Z/\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1 t2 ck(append(FST(flatten t(fst x)n l cs bs)))n cs bs.
  Definition signature:=N ->option price.
Definition body_ok R(sig:signature) (s:stackSem.state a c ffi_t)p:=forall i,lookup i(code s)=Some p ->exists P,sig i=Some P/\ credited R P(p,s).
End Credit.
  Definition zle(x y:option Z) :=match x,y with|None,_=>True|Some a,Some b=>(a<=b)%Z|Some _,None=>False end.
Definition ple(P Q:price) :=zle(p_next P) (p_next Q) /\ zle(p_return P) (p_return Q) /\ zle(p_raise P) (p_raise Q) /\ zle(p_halt P) (p_halt Q) /\ (forall k,zle(level(p_break P)k) (level(p_break Q)k)) /\ (forall k,zle(level(p_continue P)k) (level(p_continue Q)k)).
Lemma Ykn2 {a} P Q(r:option(result a))b:ple P Q ->charge P r=Some b ->exists d,charge Q r=Some d/\ (b<=d)%Z.
Proof.
intros(N1&T&S1&H&B&K)E.
assert(go:forall x y,zle x y ->x=Some b ->exists d,y=Some d/\ (b<=d)%Z)by(intros x y L ->;destruct y as[d|]; [exists d;auto|contradiction]).
destruct r as[[]|];cbn[charge]in E|-*;try discriminate E;eauto.
Qed.
Lemma Ykn3 {a c F} R P Q(x:prog a*stackSem.state a c F) :ple P Q ->credited R P x ->credited R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B C D E G I)as(b&ck&t2&X&Y&Z0).
destruct(Ykn2 _ _ _ _ L X)as(d&X' &le). exists d,ck,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
  Lemma Ykn4 {a c F} R(P:price)d(x:prog a*stackSem.state a c F) : (0<=R)%Z ->Yajt d x -> (forall r s2,evaluate x=(r,s2) ->r<>Some Error ->r<>Some TimeOut ->exists b,charge P r=Some b/\ (Z.of_N d<=b)%Z) ->credited R P x.
Proof.
intros pos H cover t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B D E G I)as(ck&t2&le&rest).
destruct(cover r s2 A B C)as(b&Eb&big). exists b,ck,t2.
split;[exact Eb|split;[|exact rest]].
pose proof(evaluate_clock _ _ _ _(eq_trans(f_equal evaluate(eq_sym(surjective_pairing x)))A))as M.
unfold spent. nia.
Qed.
End QdNl.
Module QdNm.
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
Import Qa3i.
Import ZArith.
Import QdNl.
  Definition Ykn5 z:=mk_price None(Some z)None None[] [].
Definition Ykn6 z:=mk_price None None(Some z)None[] [].
Definition Ykn7 z:=mk_price None None None(Some z) [] [].
Definition Ykn8(k:N)z:=List.repeat(@None Z) (N.to_nat k) ++ [Some z].
Definition Ykn9 k z:=mk_price None None None None(Ykn8 k z) [].
Definition YknA k z:=mk_price None None None None[] (Ykn8 k z).
Definition YknB d P:=mk_price(zshift d(p_next P)) (p_return P) (p_raise P) (p_halt P) (p_break P) (p_continue P).
  Fixpoint noret {a} (p:prog a) :bool:=match p with|stackLang.Halt _|Raise _|Return _|stackLang.Break _|stackLang.Continue _|RawCall _|Call None _ _=>true|Seq x y=>noret x||noret y|If _ _ _ x y=>noret x&&noret y|Call(Some(q,_))_ None=>noret q|Call(Some(q,_))_(Some(h,_))=>noret q&&noret h|_=>false end%bool.
  Definition YknC {a} (x y:prog a)P Q:=if(is_Skip x&&is_Skip y)%bool then pmax P Q else pmax(pshift 1 P) (pshift 1(if(is_Skip x||is_Skip y||noret x||noret y)%bool then Q else YknB 1 Q)).
  Definition loop_rule(R:Z)B:option price:=let ok:=match zmax(p_next B) (level(p_continue B)0)with Some d=>(d<=?R)%Z|None=>true end in if ok then Some(mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B) (List.tl(p_break B)) (List.tl(p_continue B)))else None.
  Definition YknD(R:Z)F:=mk_price None(zshift(-R) (p_return F)) (zshift(-R) (p_raise F)) (zshift(-R) (p_halt F)) [] [].
Definition YknE R F:=pmax(Ykn0 1) (YknD R F).
Definition after(d:option Z)Q:=match d with Some z=>pshift z Q|None=>nothing end.
Definition YknF(R:Z)F Q(H:option price) :=let E:=zshift(1-R)in let ends:=mk_price None None(match H with None=>E(p_raise F) |Some _=>None end) (E(p_halt F)) [] []in pmax ends(match H with|None=>after(E(p_return F))Q|Some K=>pmax(after(E(p_return F)) (YknB 1 Q)) (after(E(p_raise F))K)end).
  Record table:=mk_table { whole:N ->option price;raw:N ->option price;any:option price }.
Definition target(T:table) (d:(N+N)%type) :=match d with inl i=>whole T i|inr _=>any T end.
Definition bind {A B} (x:option A) (f:A->option B) :=match x with Some a=>f a|None=>None end.
Fixpoint cost {a} (R:Z) (T:table) (p:prog a) :option price:=match p with|Skip=>Some(Ykn0 0) |stackLang.Inst _|stackLang.LocValue _ _ _|CodeBufferWrite _ _=>Some(Ykn0 1) |Tick=>Some(Ykn0(-R)) |ShMemOp _ _ _=>Some(mk_price(Some(-R)%Z)None None(Some 0%Z) [] []) |FFI _ _ _ _ _ _=>Some(mk_price(Some 2%Z)None None(Some 2%Z) [] []) |stackLang.Halt _=>Some(Ykn7 1) |Return _=>Some(Ykn5 1) |Raise _=>Some(Ykn6 1) |stackLang.Break k=>Some(Ykn9 k 1) |stackLang.Continue k=>Some(YknA k 0) |Seq x y=>bind(cost R T x) (fun P=>bind(cost R T y) (fun Q=>Some(pthen P Q))) |If _ _ _ x y=>bind(cost R T x) (fun P=>bind(cost R T y) (fun Q=>Some(YknC x y P Q))) |Loop x=>bind(cost R T x) (loop_rule R) |Call None d None=>bind(target T d) (fun F=>Some(YknD R F)) |Call None _(Some _)=>None|RawCall i=>bind(raw T i) (fun F=>Some(YknD R F)) |JumpLower _ _ i=>bind(whole T i) (fun F=>Some(YknE R F)) |Call(Some(q,_))d h=>bind(target T d) (fun F=>bind(cost R T q) (fun Q=>match h with None=>Some(YknF R F Q None) |Some(k,_)=>bind(cost R T k) (fun K=>Some(YknF R F Q(Some K)))end)) |_=>None end.
  Definition covers {a} R T i(p:prog a) := (exists C P,cost R T p=Some C/\ whole T i=Some P/\ ple C P/\ (forall A,any T=Some A ->ple P A)) /\ (forall x y F,p=Seq x y ->raw T i=Some F ->exists C,cost R T y=Some C/\ ple C F).
Definition credited_state {a c F} R T(s:stackSem.state a c F) := (forall i p,lookup i(code s)=Some p ->covers R T i p) /\ (forall n,FST(SND(compile_oracle s n))=[]).
End QdNm.
Module QdNn.
Import ZArith NArith List Bool Lia.
Import Base.
Import stackLang stack_to_lab.
Import QdNl QdNm.
Import ListNotations.
Open Scope Z_scope.
  Lemma zle_refl x:zle x x.
Proof. destruct x;cbn; [lia|exact I]. Qed.
Lemma zle_trans x y z:zle x y ->zle y z ->zle x z.
Proof. destruct x,y,z;cbn;try tauto;lia. Qed.
  Lemma level_tl x k:level(List.tl x)k=level x(N.succ k).
Proof.
unfold level;rewrite N2Nat.inj_succ;destruct x; [destruct(N.to_nat k)|];reflexivity.
Qed.
  Lemma ple_refl P:ple P P.
Proof. repeat split;intros;apply zle_refl. Qed.
Lemma ple_trans P Q S:ple P Q ->ple Q S ->ple P S.
Proof.
intros(A&B&C&D&E&F) (A' &B' &C' &D' &E' &F').
repeat split;intros;eapply zle_trans;eauto.
Qed.
    Definition ole(x y:option price) :=match x,y with|None,None=>True|Some P,Some Q=>ple P Q|_,_=>False end.
  Lemma bind_some {A B} (x:option A) (f:A->option B)b:bind x f=Some b ->exists a,x=Some a/\ f a=Some b.
Proof. destruct x as[a|];cbn; [exists a;auto|discriminate]. Qed.
Ltac exact_cost:=intros D E;exists D;split; [exact E|apply ple_refl].
End QdNn.
Module QdNo.
Import ZArith NArith List Bool Lia FMapPositive.
Import Base.
Import alist sptree.
Import stackLang.
Import QdNl QdNm QdNn.
Import ListNotations.
Open Scope Z_scope.
  Definition zleb(x y:option Z) :=match x,y with|None,_=>true|Some a,Some b=>a<=?b|Some _,None=>false end.
Fixpoint lleb(x y:list(option Z)) :=match x,y with| [],_=>true|a::x,[]=>zleb a None&&lleb x[] |a::x,b::y=>zleb a b&&lleb x y end%bool.
Definition pleb P Q:= (zleb(p_next P) (p_next Q) &&zleb(p_return P) (p_return Q) &&zleb(p_raise P) (p_raise Q) &&zleb(p_halt P) (p_halt Q) &&lleb(p_break P) (p_break Q) &&lleb(p_continue P) (p_continue Q))%bool.
Lemma YknG x y:zleb x y=true<->zle x y.
Proof.
destruct x,y;cbn;try(split; [intros _;exact I|reflexivity]); [apply Z.leb_le|].
split; [discriminate|contradiction].
Qed.
Lemma YknH x y:lleb x y=true<->forall k,zle(level x k) (level y k).
Proof.
assert(nat_form:lleb x y=true<->forall n,zle(List.nth n x None) (List.nth n y None)).
{ induction x as[|a x IH]in y|-*.
- split; [|reflexivity];intros _ n;destruct n;exact I.
- destruct y as[|b y];cbn[lleb];rewrite andb_true_iff,YknG,IH;split.
+intros(A&B)n;destruct n as[|n]; [exact A|].
specialize(B n);destruct n;exact B.
+intros H;split; [exact(H 0%nat)|];intros n;specialize(H(S n));destruct n;exact H.
+intros(A&B)n;destruct n as[|n]; [exact A|exact(B n)].
+intros H;split; [exact(H 0%nat)|];intros n;exact(H(S n)). }
rewrite nat_form;unfold level;split;intros H n; [apply H|].
specialize(H(N.of_nat n));rewrite Nat2N.id in H;exact H.
Qed.
Lemma YknI P Q:pleb P Q=true<->ple P Q.
Proof. unfold pleb,ple;rewrite !andb_true_iff, !YknG, !YknH;tauto. Qed.
Lemma YknJ P Q:pleb P Q=true ->ple P Q.
Proof. apply YknI. Qed.
  Definition row:= (N*price*option price)%type.
Record table_data:=mk_data { rows:list row;any_price:option price }.
  Definition body r x h:=mk_price None r x h[] [].
Definition index:=PositiveMap.t(price*option price).
Definition YknK(l:list row) :index:=List.fold_right(fun '(i,P,F)m=>PositiveMap.add(N.succ_pos i) (P,F)m) (PositiveMap.empty _)l.
Definition YknL(d:table_data) :table:=let m:=YknK(rows d)in mk_table(fun i=>match PositiveMap.find(N.succ_pos i)m with Some(P,_)=>Some P|None=>None end) (fun i=>match PositiveMap.find(N.succ_pos i)m with Some(_,F)=>F|None=>None end) (any_price d).
  Definition below(x y:option price) :=match x,y with Some C,Some P=>pleb C P|_,_=>false end.
Definition YknM(x y:option price) :=match x,y with|Some P,Some A=>pleb P A|Some _,None=>true|None,_=>false end.
Definition YknN {a} R T(F:option price) (p:prog a) :=match F,p with|Some F,Seq _ y=>below(cost R T y) (Some F) |_,_=>true end.
Definition check_one {a} R T(f:N*prog a) :bool:=let '(i,p) :=f in(below(cost R T p) (whole T i) &&YknM(whole T i) (any T) &&YknN R T(raw T i)p)%bool.
Definition check_table {a} R(d:table_data) (ds:list(N*prog a)) :bool:=let T:=YknL d in List.forallb(check_one R T)ds.
Lemma YknO x y:below x y=true ->exists C P,x=Some C/\ y=Some P/\ ple C P.
Proof.
destruct x as[C|],y as[P|];cbn;try discriminate.
intros H;exists C,P;auto using YknJ.
Qed.
      Section Tests.
Let t:prog 64:=Tick.
Let sk:prog 64:=Skip.
Let loop:prog 64:=Loop(Seq t(stackLang.Continue 0)).
Let far:prog 64:=Loop(Loop(stackLang.Break 1)).
Let f0:prog 64:=Seq(stackLang.LocValue 1 2 3) (Return 0).
Let f1:prog 64:=Seq t(Call(Some(sk,(0,(1,1)))) (inl 0)None)%N.
Let f2:prog 64:=Seq f1(RawCall 0)%N.
Let f3:prog 64:=Call None(inr 5)%N None.
Let ds:= [(0,f0);(1,Seq f1(Return 0));(2,f2);(3,f3)]%N.
Let ret z:=body(Some z)None None.
Let good:=mk_data[(0%N,ret 2,Some(ret 1));(1%N,ret(-6),None);(2%N,ret(-11),None);(3%N,ret 3,None)] (Some(ret 8)).
  Let bad l A:=check_table 5(mk_data l A)ds.
Example loops:cost 5(YknL good)loop=Some nothing/\ cost(-6) (YknL good)loop=None/\ cost 5(YknL good)far=Some(Ykn0 1).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Tests.
End QdNo.
Module QdNp.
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
Import Qa3i QdNl QdNm.
Import ZArith.
Open Scope N_scope.
  Lemma level_lmax x y k:level(lmax x y)k=zmax(level x k) (level y k).
Proof.
unfold level. generalize(N.to_nat k);clear k;intros k. revert y k.
induction x as[|u x IH];intros[|v y] [|k];cbn;try reflexivity;try(destruct u;reflexivity);try(destruct v;reflexivity);try apply IH.
all:match goal with|- context[List.nth ?i ?m None]=>destruct(List.nth i m None);reflexivity end.
Qed.
Lemma YknP d x k:level(List.map(zshift d)x)k=zshift d(level x k).
Proof.
unfold level. generalize(N.to_nat k);clear k;intros k. revert k.
induction x as[|u x IH];intros[|k];cbn;try reflexivity. apply IH.
Qed.
Lemma YknQ k z:level(Ykn8 k z)k=Some z.
Proof. unfold level,Ykn8. induction(N.to_nat k); [reflexivity|exact IHn]. Qed.
Lemma charge_pmax {a} P Q(r:option(result a)) :charge(pmax P Q)r=zmax(charge P r) (charge Q r).
Proof. destruct r as[[]|];try reflexivity;apply level_lmax. Qed.
Lemma charge_pshift {a} d P(r:option(result a)) :charge(pshift d P)r=zshift d(charge P r).
Proof. destruct r as[[]|];try reflexivity;apply YknP. Qed.
Lemma zmax_left x y b:x=Some b ->exists d,zmax x y=Some d/\ (b<=d)%Z.
Proof. intros ->. destruct y as[e|];eexists; (split; [reflexivity|lia]). Qed.
Lemma zmax_right x y b:y=Some b ->exists d,zmax x y=Some d/\ (b<=d)%Z.
Proof. intros ->. destruct x as[e|];eexists; (split; [reflexivity|lia]). Qed.
Lemma YknR {a} P Q(r:option(result a))b:charge P r=Some b ->exists d,charge(pmax P Q)r=Some d/\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_left. Qed.
Lemma YknS {a} P Q(r:option(result a))b:charge Q r=Some b ->exists d,charge(pmax P Q)r=Some d/\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_right. Qed.
Lemma YknT {a} P(x:result a) :charge(Ykn1 P) (Some x)=charge P(Some x).
Proof. destruct x;reflexivity. Qed.
Lemma YknU {a} z P(r:option(result a))b:charge P r=Some b ->charge(YknB z P)r=Some(match r with None=>z+b|Some _=>b end)%Z.
Proof. destruct r as[[]|];cbn;intros E;rewrite ?E;try reflexivity;exact E. Qed.
Lemma YknV {a} P Q(x:result a)b:charge P(Some x)=Some b ->exists d,charge(pthen P Q) (Some x)=Some d/\ (b<=d)%Z.
Proof.
intros E. unfold pthen. destruct(p_next P); [|exists b;split; [exact E|lia]].
apply YknR. rewrite YknT. exact E.
Qed.
Lemma YknW {a} P Q(r:option(result a))b e:p_next P=Some b ->charge Q r=Some e ->exists d,charge(pthen P Q)r=Some d/\ (b+e<=d)%Z.
Proof.
intros E F. unfold pthen. rewrite E. apply YknS. rewrite charge_pshift,F. reflexivity.
Qed.
Lemma YknX {a} (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge P r=Some b ->exists d,charge(YknC x y P Q)r=Some d/\ (1+b<=d)%Z.
Proof. intros S E. unfold YknC. rewrite S. apply YknR. rewrite charge_pshift,E. reflexivity. Qed.
Lemma YknY {a} (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge Q r=Some b ->exists d,charge(YknC x y P Q)r=Some d/\ (1+b<=d)%Z/\ ((is_Skip x||is_Skip y||noret x||noret y)%bool=false ->r=None -> (2+b<=d)%Z).
Proof.
intros S E. unfold YknC. rewrite S.
destruct(is_Skip x||is_Skip y||noret x||noret y)%bool.
- destruct(YknS(pshift 1 P) (pshift 1 Q)r(1+b))as(d&D&le); [rewrite charge_pshift,E;reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct(YknS(pshift 1 P) (pshift 1(YknB 1 Q))r(1+match r with None=>1+b|Some _=>b end))as(d&D&le); [rewrite charge_pshift,(YknU _ _ _ _ E);reflexivity|].
exists d. split; [exact D|]. split; [destruct r;lia|intros _ ->;lia].
Qed.
  Theorem YknZ {a} (p:prog a) :forall t n l cs bs,FST(SND(flatten t p n l cs bs))=noret p.
Proof.
induction p as[ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]using prog_nested_ind;intros t n l cs bs;cbn[flatten noret].
- destruct ret as[[p1[lr[l1 l2]]]|]; [|reflexivity]. specialize(Hr p1 _ eq_refl).
specialize(Hr false n l cs bs). destruct(flatten false p1 n l cs bs)as[xs[nr1 m1]].
cbn in Hr. destruct h as[[p2[k1 k2]]|]; [|exact Hr].
specialize(Hh p2 _ eq_refl false n m1 cs bs). destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]].
cbn in Hh|- *. rewrite Hr,Hh. reflexivity.
- specialize(IH1 false n l cs bs). destruct(flatten false p1 n l cs bs)as[xs[nr1 m1]].
specialize(IH2 false n m1 cs bs). destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]].
cbn in IH1,IH2. subst. destruct t;reflexivity.
- specialize(IH1 false n l cs bs). destruct(flatten false p1 n l cs bs)as[xs[nr1 m1]].
specialize(IH2 false n m1 cs bs). destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]].
cbn in IH1,IH2. destruct(is_Skip p1)eqn:S1.
{ apply is_Skip_true in S1. subst p1. cbn[noret]. destruct(is_Skip p2);reflexivity. }
destruct(is_Skip p2)eqn:S2.
{ apply is_Skip_true in S2. subst p2. cbn[noret]. rewrite Bool.andb_false_r. reflexivity. }
subst. destruct(noret p1),(noret p2);reflexivity.
- destruct(flatten false p n(l+2) (l::cs) (l+1::bs))as[xs[nr1 m1]]. reflexivity.
- destruct p;try reflexivity;contradiction Hp.
Qed.
End QdNp.
Module QdNq.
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
Import Qa3i QdNl QdNm QdNp.
Import ZArith.
Open Scope N_scope.
Section Blocks.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
  Ltac outcomes:=let r:=fresh "r" in let u:=fresh "u" in let E:=fresh "E" in intros r u E ? ?;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- <-;try congruence.
Lemma credited_Skip R s: (0<=R)%Z ->credited R(Ykn0 0) (Skip,s).
Proof.
intros pos. apply(Ykn4 R _ 0); [exact pos|apply flat_Skip|]. outcomes.
all:exists 0%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Inst R i s: (0<=R)%Z ->credited R(Ykn0 1) (stackLang.Inst i,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_Inst|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_LocValue R r l1 l2 s: (0<=R)%Z ->credited R(Ykn0 1) (stackLang.LocValue r l1 l2,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_LocValue|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_CodeBufferWrite R r1 r2 s: (0<=R)%Z ->credited R(Ykn0 1) (CodeBufferWrite r1 r2,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_CodeBufferWrite|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_FFI R i p1 l1 p2 l2 ret s: (0<=R)%Z ->credited R(mk_price(Some 2%Z)None None(Some 2%Z) [] []) (FFI i p1 l1 p2 l2 ret,s).
Proof.
intros pos. apply(Ykn4 R _ 2); [exact pos|apply flat_FFI|]. outcomes.
all:exists 2%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Halt R v s: (0<=R)%Z ->credited R(Ykn7 1) (stackLang.Halt v,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_Halt|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Return R v s: (0<=R)%Z ->credited R(Ykn5 1) (Return v,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_Return|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Raise R v s: (0<=R)%Z ->credited R(Ykn6 1) (Raise v,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_Raise|]. outcomes.
all:exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Break R k s: (0<=R)%Z ->credited R(Ykn9 k 1) (stackLang.Break k,s).
Proof.
intros pos. apply(Ykn4 R _ 1); [exact pos|apply flat_Break|]. outcomes.
all:exists 1%Z; (split; [apply YknQ|lia]).
Qed.
Lemma credited_Continue R k s: (0<=R)%Z ->credited R(YknA k 0) (stackLang.Continue k,s).
Proof.
intros pos. apply(Ykn4 R _ 0); [exact pos|apply flat_Continue|]. outcomes.
all:exists 0%Z; (split; [apply YknQ|lia]).
Qed.
  Lemma credited_Tick R s:credited R(Ykn0(-R)) (Tick,s).
Proof.
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc. pose proof(sr_failed _ _ Hs)as Hf.
destruct(clock s=? 0)eqn:Ec;injection He as<- <-; [congruence|].
apply N.eqb_neq in Ec. exists(-R)%Z,0, (inc_pc(labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent;cbn[clock dec_clock set_clock];replace(Z.of_N(clock s)-Z.of_N(clock s-1))%Z with 1%Z by lia;lia|].
split; [intros nz;exfalso;apply nz;reflexivity|]. unfold fc_post.
cbn[halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- intros ck1. rewrite(lev_inst _ asm.Skip[]0); [|cbn;lia|eassumption].
cbn[asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
change(labSem.set_clock(labSem.clock(inc_pc(labSem.dec_clock t1)) +ck1) (inc_pc(labSem.dec_clock t1)))with(labSem.set_clock(labSem.clock t1 - 1+ck1) (inc_pc t1)).
f_equal. f_equal. lia.
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),state_rel_dec_clock,Hs.
Qed.
  Lemma credited_ShMemOp R op r0 ad0 s: (0<=R)%Z ->credited R(mk_price(Some(-R)%Z)None None(Some 0%Z) [] []) (ShMemOp op r0 ad0,s).
Proof.
intros pos t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
pose proof(evaluate_clock _ _ _ _ He)as less. destruct ad0 as[ad w]. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite word_exp_addr in He.
destruct(FLOOKUP(regs s)ad)as[[v|]|]eqn:Ead;try(injection He as<- <-;congruence).
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s=? 0)eqn:Ec0; [injection He as<- <-;congruence|].
apply N.eqb_neq in Ec0. pose proof(shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr)as Hok.
unfold shm_ok in Hok. destruct r as[x|].
- destruct x;try contradiction. destruct Hok as[Hsh Hf].
exists 0%Z,0,t1. split; [reflexivity|]. split; [unfold spent;nia|]. split; [intros _;lia|]. cbn[fc_post halt_view]. split.
+rewrite N.add_0_r,lset_clock_same. rewrite(lev_shm _ op r0(Addr ad w) []0); [|lia|eassumption].
rewrite Hsh. reflexivity.
+rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as(f&l' &t' &Hsh&Hsr&Hpc&Hcd&Hck&R1&R2&R3&R4&R5).
assert(Hc2:labSem.clock t'=clock s2)by exact(sr_clock _ _ Hsr).
exists(-R)%Z,0, (set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')).
split; [reflexivity|]. split; [unfold spent;replace(Z.of_N(clock s)-Z.of_N(clock s2))%Z with 1%Z by lia;lia|].
split; [intros bad;contradiction bad;reflexivity|].
cbn[fc_post halt_view OPTION_MAP]. post_split;try assumption.
+intros ck1. rewrite(lev_shm _ op r0(Addr ad w) []0); [|cbn;lia|eassumption].
rewrite share_mem_op_set_clock,Hsh. cbn beta iota. rewrite lset_io_clock.
cbn[io_fp_regs io_regs labSem.set_clock].
change(labSem.clock(set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')))with(labSem.clock t').
f_equal. f_equal. lia.
+cbn. rewrite Hcd. apply isPREFIX_REFL.
+split; [|exact Hsr]. cbn[pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.
Definition leaf(p:prog a) :bool:=match p with|Skip|stackLang.Inst _|stackLang.LocValue _ _ _|CodeBufferWrite _ _|Tick|ShMemOp _ _ _|FFI _ _ _ _ _ _|stackLang.Halt _|Return _|Raise _|stackLang.Break _|stackLang.Continue _=>true|_=>false end.
Theorem Ykna R T p P s: (0<=R)%Z ->leaf p=true ->cost R T p=Some P ->credited R P(p,s).
Proof.
intros pos L E. destruct p;cbn[leaf]in L;try discriminate L;cbn[cost]in E;injection E as<-;first[apply credited_Skip|apply credited_Inst|apply credited_LocValue|apply credited_CodeBufferWrite|apply credited_Tick|apply credited_ShMemOp|apply credited_FFI|apply credited_Halt|apply credited_Return|apply credited_Raise|apply credited_Break|apply credited_Continue];exact pos.
Qed.
End Blocks.
End QdNq.
Module QdNr.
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
Import Qa3i QdNl QdNm QdNp.
Import ZArith.
Open Scope N_scope.
Section Sequence.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Theorem Yknb R P Q c1 c2 s:credited R P(c1,s) -> (forall u,evaluate(c1,s)=(None,u) ->credited R Q(c2,u)) ->credited R(pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He.
destruct(evaluate(c1,s))as[res1 s1]eqn:E1.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[flatten]in Hci.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
assert(Hci1:code_installed(pc t1) (append xs) (labSem.code t1) /\ code_installed(pc t1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\ LENGTH(FILTER(negb ∘ is_Label) (append(FST(if t then(Append(Append xs(List[Label n 1 0]))ys, (nr1||nr2,m2))else(Append xs ys, (nr1||nr2,m2)))))) =LENGTH(FILTER(negb ∘ is_Label) (append xs)) +LENGTH(FILTER(negb ∘ is_Label) (append ys))).
{ destruct t;cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;apply code_installed_append_imp in Hci as[Hx Hy]; (split; [exact Hx|]); [cbn[code_installed is_Label]in Hy;destruct Hy as[_ Hy]|]; (split; [exact Hy|]);rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|];reflexivity. }
destruct Hci1 as(Hx&Hy&Hlen).
destruct res1 as[x|].
- injection He as<- <-.
destruct(first false(SOME x)s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&remain&Hp).
destruct(YknV P Q x b1 price1)as(d&price&le).
exists d,ck,t2. split; [exact price|]. split; [cbn[snd]in B;lia|]. split; [exact remain|]. cbn[fst snd]in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct(first false NONE s1 n l cs bs t1 E1 ltac:(discriminate)ltac:(discriminate)Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&remain&Hp1).
cbn[fst snd]in Hp1. rewrite F1 in Hp1. cbn[FST fst]in Hp1. pose proof Hp1 as Hp1'.
cbn[fc_post halt_view OPTION_MAP]in Hp1'.
destruct Hp1' as(_&F1' &F2' &F3' &F4' &F5' &Hpre&Hpc&Hs1).
assert(Hci2:code_installed(pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact(code_installed_isPREFIX _ _ _ _(conj Hy Hpre)). }
assert(Hev2:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t2))) (cs++bs++ [0])).
{ exact(every_is_some_loc_to_pc_prefix n _ _ _(conj Hev Hpre)). }
rewrite<- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct(second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn[fst snd];rewrite F2;exact Hci2)Hev2)as(b2&ck' &t3&price2&B2&remain2&Hp2).
cbn[fst snd]in Hp2. rewrite F2 in Hp2. cbn[FST fst]in Hp2.
destruct(YknW P Q r b1 b2 price1 price2)as(d&price&le).
exists d, (ck+ck'),t3. split; [exact price|]. split; [cbn[snd]in B,B2;unfold spent in*;lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn[fst flatten]. rewrite F1,F2. exact Hlen.
Qed.
End Sequence.
End QdNr.
Module QdNs.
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
Import Qa3i QdNl QdNm QdNp.
Import ZArith.
Open Scope N_scope.
Section Conditional.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Lemma skip_price R P p s t1 n cs bs:credited R P(p,s) ->state_rel s t1 ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++ [0]) ->is_Skip p=true ->exists e,p_next P=Some e/\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct(H false None s n 0 cs bs t1(evaluate_Skip s)ltac:(discriminate)ltac:(discriminate)Hs eq_refl Logic.I Hev)as(e&ck&t2&E&le&_). exists e. split; [exact E|]. unfold spent in le. cbn[snd]in le. lia.
Qed.
Theorem Yknc R P Q cmp r1 ri c1 c2 s:credited R P(c1,s) ->credited R Q(c2,s) ->credited R(YknC c1 c2 P Q) (If cmp r1 ri c1 c2,s).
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
pose proof(YknZ c1 false n l cs bs)as flag1. rewrite F1 in flag1. cbn[FST SND fst snd]in flag1.
pose proof(YknZ c2 false n m1 cs bs)as flag2. rewrite F2 in flag2. cbn[FST SND fst snd]in flag2.
pose proof(skip_price R P c1 s t1 n cs bs first Hs Hev)as skip1.
pose proof(skip_price R Q c2 s t1 n cs bs second Hs Hev)as skip2.
assert(IH1:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append xs) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c1,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(YknC c1 c2 P Q)r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z/\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1' t2 ck(append xs)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(first false r s2 n l cs bs t1' Hev1 Hr Hto Hs' ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca1)ltac:(cbn[fst];rewrite F1;exact Hc')Hv')as(e&ck&t2&price&bound&remaining&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F1 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct(YknX c1 c2 P Q r e both price)as(d&D&le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert(IH2:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append ys) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c2,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(YknC c1 c2 P Q)r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z/\ ((is_Skip c1||is_Skip c2||noret c1||noret c2)%bool=false ->r=None -> (2+Z.of_N ck<=d+R*spent s s2)%Z) /\ (halt_view r<>None ->clock s2<=labSem.clock t2) /\ fc_post r s2 t1' t2 ck(append ys)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs' ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca2)ltac:(cbn[fst];rewrite F2;exact Hc')Hv')as(e&ck&t2&price&bound&remaining&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F2 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as[->_];discriminate|]. auto. }
destruct(YknY c1 c2 P Q r e both price)as(d&D&le&more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y;specialize(more X Y);lia|]. auto. }
clear first second.
destruct(is_Skip c1)eqn:S1, (is_Skip c2)eqn:S2;cbn[andb FST fst]in Hci|- *.
-   apply is_Skip_true in S1,S2;subst c1 c2.
destruct b;rewrite evaluate_Skip in He;injection He as<- <-.
all:destruct(skip1 eq_refl)as(e1&X1&Y1), (skip2 eq_refl)as(e2&X2&Y2).
all:exists(Z.max e1 e2),0,t1;split; [cbn;rewrite X1,X2;reflexivity|];split; [unfold spent;lia|];split; [intros bad;contradiction bad;reflexivity|];rewrite append_List;exact(post_refl _ _ _ _ _ Hs).
-   apply is_Skip_true in S1;subst c1.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip1 eq_refl)as(e&X&Y).
destruct(YknX(a:=a)Skip c2 P Q None e S2 X)as(d&D&le).
exists d, (1+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1). split; [exact D|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|].
eapply post_jump_sub.
*eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
*apply post_refl,state_rel_with_pc,Hs.
*len_tac.
+destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
*eapply jc_not_taken; [eassumption|exact Ecmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
-   apply is_Skip_true in S2;subst c2.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
*eapply jc_not_taken; [eassumption|exact Encmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip2 eq_refl)as(e&X&Y).
destruct(YknY(a:=a)c1 Skip P Q None e ltac:(rewrite S1;reflexivity)X)as(d&D&le&_).
exists d, (1+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1). split; [exact D|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|].
eapply post_jump_sub.
*eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
*apply post_refl,state_rel_with_pc,Hs.
*len_tac.
-   pose proof(@no_ret_correct a c ffi_t false c1 n l cs bs)as NR1. rewrite F1 in NR1. cbn[FST SND fst snd]in NR1.
pose proof(@no_ret_correct a c ffi_t false c2 n m1 cs bs)as NR2. rewrite F2 in NR2. cbn[FST SND fst snd]in NR2.
destruct nr1; [|destruct nr2];cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;ci_split.
+destruct b.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR1 eq_refl s);rewrite He in NR1;discriminate).
destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply(post_lines _ _ _ _ _(append xs) (append xs++Label n m2 0::append ys)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
*destruct(IH2(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR2 eq_refl s);rewrite He in NR2;discriminate).
destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply(post_lines _ _ _ _ _(append ys) (append ys++Label n m2 0::append xs)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)) +1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&remaining&Hp).
exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&remaining&Hp).
destruct r as[r'|].
-- exists d, (1+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++eapply jc_not_taken; [eassumption|exact Ecmp].
++apply(post_lines _ _ _ _ _(append ys) (append ys++LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0])); [discriminate|exact Hp].
++cbn[pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn[fc_post halt_view OPTION_MAP]in Hp'.
destruct Hp' as(_&_&_&_&_&_&Hpre&Hpc&Hs2).
cbn[pc upd_pc set_pc]in Hpc. cbn[labSem.code upd_pc set_pc]in Hpre.
match goal with|Hj:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n(m2+1)))_ _ _),Hl:loc_to_pc n(m2+1)_=SOME ?E|- _=>pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre))as Hj';pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hl Hpre))as Hl';exists d, (1+ (ck+ (1+0))), (upd_pc E t2)end.
split; [apply price;reflexivity|]. split; [specialize(more ltac:(rewrite<- flag1, <- flag2;reflexivity)eq_refl);lia|]. split; [intros bad;contradiction bad;reflexivity|].
set(JT:=LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0]).
eapply(post_jump_sub _ _ _ _ _ _(append ys++JT)).
++eapply jc_not_taken; [eassumption|exact Ecmp].
++eapply(post_trans _ _ _ _ _ _ _ _(append ys)JT(append ys++JT)); [exact Hp| |].
**eapply(post_jump_sub _ _ _ _ _ _[]JT).
--- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply post_refl,state_rel_with_pc,Hs2.
--- rewrite Hpc. subst JT. len_tac.
**rewrite LENGTH_FILTER_app. reflexivity.
++subst JT. cbn[pc upd_pc set_pc]. len_tac.
Qed.
End Conditional.
End QdNs.
Module QdNt.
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
Import Qa3i.
Import ZArith.
Import QdNm QdNl.
Section CreditedLoop.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
  Lemma loop_round R B P(res:option(result a))d:loop_rule R B=Some P ->cont_loop res=true ->charge B res=Some d -> (d<=R)%Z.
Proof.
unfold loop_rule. intros rule more E. apply cont_loop_IMP in more.
destruct(p_next B)as[x|]eqn:X, (level(p_continue B)0)as[y|]eqn:Y;cbn[zmax]in rule;match type of rule with| (if(?q<=?R)%Z then _ else _)=_=>destruct(Z.leb_spec q R); [clear rule|discriminate rule] |_=>idtac end;destruct more as[->| ->];cbn[charge]in E;rewrite ?X, ?Y in E;try discriminate E;injection E as<-;lia.
Qed.
Lemma level_tl l k:k<>0 ->level(List.tl l) (k-1)=level l k.
Proof.
intros nz. unfold level. replace(N.to_nat k)with(Datatypes.S(N.to_nat(k-1)))by lia.
destruct l; [destruct(N.to_nat(k-1));reflexivity|reflexivity].
Qed.
  Lemma loop_exit R B P(res:option(result a)) :loop_rule R B=Some P ->cont_loop res=false ->charge P(exit_loop res)=charge B res.
Proof.
intros rule stop.
assert(E:P=mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B) (List.tl(p_break B)) (List.tl(p_continue B)))by(unfold loop_rule in rule;cbv zeta in rule;match type of rule with(if ?q then _ else _)=_=>destruct q end;congruence).
subst P. clear rule. destruct res as[x|]; [|discriminate stop].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in stop|-*;try reflexivity.
- destruct(N.eqb_spec k 0)as[->|nz]; [reflexivity|]. exact(level_tl _ _ nz).
- apply N.eqb_neq in stop. exact(level_tl _ _ stop).
Qed.
  Lemma Yknd R B P c1 s:loop_rule R B=Some P ->credited R B(c1,s) -> (forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->credited R P(Loop c1,dec_clock u)) ->credited R P(Loop c1,s).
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
assert(Hci_all:True ->code_installed(pc t1) (Label n l 0::append xs++ [LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0]) (labSem.code t1))by(intros _;exact Hci).
ci_split.
match goal with|H1:loc_to_pc n l _=SOME ?P1,H2:loc_to_pc n(l+1)_=SOME ?P2|- _=>rename H1 into Ll;rename H2 into Ll1 end.
assert(Hev1:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) ((l::cs) ++ ((l+1) ::bs) ++ [0])).
{ unfold is_true in*. rewrite EVERY_Forall in Hev|- *. cbn[app]. constructor; [rewrite Ll;reflexivity|].
apply Forall_app in Hev as[Hc Hbs]. apply Forall_app;split; [exact Hc|].
constructor; [rewrite Ll1;reflexivity|exact Hbs]. }
destruct(body_price false res s1 n(l+2) (l::cs) ((l+1) ::bs)t1 E1 ltac:(intros ->;destruct(cont_loop(SOME Error))eqn:X; [discriminate X|];injection He as<- <-;exact(Hr eq_refl))ltac:(intros ->;cbn[cont_loop exit_loop]in He;injection He as<- <-;exact(Ht eq_refl))Hs Hca ltac:(cbn[fst];rewrite F1;ci_at)Hev1)as(d&ck&t2&paid&bound&remain&Hp). cbn[snd]in bound.
cbn[fst]in Hp. rewrite F1 in Hp. cbn[FST fst]in Hp.
match goal with|H:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n l))_ _ _) |- _=>rename H into Hjmp end.
destruct(cont_loop res)eqn:Ecl.
-   assert(J: (forall ck1,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck+ck1)t1) =labSem.evaluate(labSem.set_clock(labSem.clock t2+ck1)t2)) /\ len_reg t2=len_reg t1/\ ptr_reg t2=ptr_reg t1/\ len2_reg t2=len2_reg t1/\ ptr2_reg t2=ptr2_reg t1/\ link_reg t2=link_reg t1/\ isPREFIX(labSem.code t1) (labSem.code t2) /\ state_rel s1 t2/\ asm_fetch_aux(pc t2) (labSem.code t2) =SOME(LabAsm(Jump(Lab n l)) (n2w 0) []0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as[->| ->].
- cbn[fc_post halt_view OPTION_MAP]in Hp. destruct Hp as(A&B&C&D&E&F&G&Hpc&Hs1).
repeat(split; [assumption|]).
rewrite Hpc. exact(afa_isPREFIX _ _ _ _(conj Hjmp G)).
- cbn[fc_post halt_view OPTION_MAP result_view]in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as(A&B&C&D&E&F&G&Hs1&Hj). cbn[code_installed is_Label]in Hj.
repeat(split; [assumption|]). exact(proj1 Hj). }
destruct J as(Hev2&R1&R2&R3&R4&R5&Hpre&Hs1&Hj).
pose proof(sr_clock _ _ Hs1)as Hc2.
destruct(clock s1=? 0)eqn:Ec0.
+injection He as<- <-. exfalso;exact(Ht eq_refl).
+apply N.eqb_neq in Ec0.
specialize(IH res s1 eq_refl Ecl Ec0).
pose proof(loop_round _ _ _ _ _ rule Ecl paid)as cheap.
set(t1' :=upd_pc(pc t1) (labSem.dec_clock t2)).
assert(Hs1' :state_rel(dec_clock s1)t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hs1).
assert(Ll' :loc_to_pc n l(labSem.code t2) =SOME(pc t1))by exact(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll Hpre)).
destruct(IH false r s2 n l cs bs t1' He Hr Ht Hs1' ltac:(cbn[fst call_args];subst t1';cbn[upd_pc set_pc labSem.dec_clock labSem.set_clock ptr_reg len_reg ptr2_reg len2_reg link_reg];rewrite R1,R2,R3,R4,R5;exact Hca)ltac:(cbn[fst flatten];rewrite F1;cbn[FST fst];rewrite ?append_Append, ?append_List;rewrite<- ?app_assoc;cbn[app];subst t1';cbn[pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];exact(code_installed_isPREFIX _ _ _ _(conj(Hci_all Logic.I)Hpre)))ltac:(subst t1';exact(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev Hpre))))as(e&ck3&t3&paid3&bound3&remain3&Hp3).
cbn[fst flatten]in Hp3. rewrite F1 in Hp3. cbn[FST fst]in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite<- ?app_assoc in Hp3. cbn[app]in Hp3.
exists e, (ck+ck3),t3. split; [exact paid3|]. split; [clear - cheap bound bound3 Ec0;cbn[fst snd]in bound3;unfold spent in*;change(clock(dec_clock s1))with(clock s1-1)in bound3;rewrite N2Z.inj_sub in bound3 by lia;rewrite N2Z.inj_add;change(Z.of_N 1)with 1%Z in bound3;lia|]. split; [exact remain3|].
apply(post_step _ _ _ t1' _ _ _ _(Label n l 0::append xs++ [LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0])_ _ _); [|exact Hp3| | | | | | |].
*intros K. rewrite Hev2. subst t1'. apply(jump_taken0 t2 n l(n2w 0) []0); [lia|exact Hj|exact Ll'].
*exact R1.
*exact R2.
*exact R3.
*exact R4.
*exact R5.
*exact Hpre.
*reflexivity.
-   injection He as<- <-.
pose proof(eq_trans(loop_exit _ _ _ _ rule Ecl)paid)as due.
destruct res as[x|]; [|discriminate Ecl].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in Ecl,due|- *.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+destruct(k=? 0)eqn:Ek.
*apply N.eqb_eq in Ek;subst k. exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|].
cbn[fc_post halt_view OPTION_MAP result_view]in Hp|- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as(A&B&C&D&E&F&G&_&Hw).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll1 G))as Ll1'.
destruct(Hw _ Ll1')as[Hw1 Hw2].
post_split;try assumption. split; [|exact Hw2]. rewrite<- Hw1. len_tac.
*exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+apply N.eqb_neq in Ecl.
exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. split; [first[exact remain|intros bad;contradiction bad;reflexivity]|]. apply(fun H1 H2 H3 H4=>post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exfalso;exact(Hr eq_refl).
Qed.
  End CreditedLoop.
End QdNt.
Module QdNu.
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
Import Qa3i QdNl QdNm.
Import ZArith.
  Lemma Ykne {a} R F(r:option(result a)) :bad_fun_return r=false ->charge(YknE R F)r=charge(YknD R F)r.
Proof.
assert(none:forall x,zmax None x=x)by(intros[x|];reflexivity).
destruct r as[[]|];intros E;try discriminate E;try reflexivity;apply none.
Qed.
Lemma Yknf {a} R F(r:option(result a))b:bad_fun_return r=false ->charge F r=Some b ->charge(YknD R F)r=Some(-R+b)%Z.
Proof. destruct r as[[]|];cbn;try discriminate;intros _ ->;reflexivity. Qed.
Section TailCalls.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Lemma Ykng s u:clock s<>0 ->spent s u=(1+spent(dec_clock s)u)%Z.
Proof. intros nz. unfold spent. change(clock(dec_clock s))with(clock s-1). lia. Qed.
Lemma Yknh R F s res s' t1 t1' (L L':list(line a))n cs bs n' cs' bs' :bad_fun_return res=false ->clock s<>0 -> (forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+0+K)t1) =labSem.evaluate(labSem.set_clock(labSem.clock t1' +K)t1')) ->len_reg t1'=len_reg t1 ->ptr_reg t1'=ptr_reg t1 ->len2_reg t1'=len2_reg t1 ->ptr2_reg t1'=ptr2_reg t1 ->link_reg t1'=link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') -> (exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s)s')%Z/\ (halt_view res<>None ->clock s'<=labSem.clock t2) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->exists b ck t2,charge(YknD R F)res=Some b/\ (Z.of_N ck<=b+R*spent s s')%Z/\ (halt_view res<>None ->clock s'<=labSem.clock t2) /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre(b&ck&t2&Ch&bound&remain&Hp).
destruct(Yajw ck res s' t1 t1' 0 L L' n cs bs n' cs' bs' Hb Hstep E1 E2 E3 E4 E5 Hpre)as(ck' &t3&le&rest).
{ exists ck,t2. split;[lia|split;[exact remain|exact Hp]]. }
exists(-R+b)%Z,ck',t3. split;[exact(Yknf _ _ _ _ Hb Ch)|]. split;[|exact rest].
rewrite(Ykng _ _ nz),Z.mul_add_distr_l. lia.
Qed.
Theorem credited_Call_none R dest F s: (forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(YknD R F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(prog a* (N*N)) =NONE)))with false in He by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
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
apply(Yknh R F s _ _ t1 t1' _(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))_ _ _ loc[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+intros K. rewrite N.add_0_r. apply Hstep.
+specialize(IH _ eq_refl Ec0). exact(IH true res s' loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0 ltac:(subst t1';cbn;rewrite Hl;reflexivity)).
Qed.
Theorem credited_RawCall R i F s: (forall x y,lookup i(code s)=Some(Seq x y) ->clock s<>0 ->credited R F(y,dec_clock s)) ->credited R(YknD R F) (RawCall i,s).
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
apply(Yknh R F s _ _ t1 t1' _(append ys)_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+intros K. rewrite N.add_0_r. subst t1'.
apply(jump_taken0 _ i 1(n2w 0) []0); [lia|eassumption|exact Hl1].
+specialize(IH _ _ eq_refl Ec0). destruct(IH false res s' i m1[] []t1' Ep Hr Hto ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hcab ltac:(cbn[fst];rewrite F2;exact Hcy)ltac:(subst t1';cbn;rewrite Hl0;reflexivity))as(b&ck&t2&Ch&bound&remain&Hp).
cbn[fst]in Hp. rewrite F2 in Hp. exists b,ck,t2;auto.
Qed.
Theorem credited_JumpLower R r1 r2 i F s: (forall p,lookup i(code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(YknE R F) (JumpLower r1 r2 i,s).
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
rewrite(Ykne R F res Eb).
apply(Yknh R F s _ _ t1 t1' _(append(FST(flatten true prog0 i(stack_alloc.next_lab prog0 2) [] [])))_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
*intros K. rewrite N.add_0_r. subst t1'.
apply(jc_taken0 _ Lower r1(Reg r2)i 0(n2w 0) []0); [lia|eassumption| |exact Hl0].
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
*specialize(IH _ eq_refl Ec0). exact(IH true res s' i(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0 ltac:(subst t1';cbn;rewrite Hl0;reflexivity)).
- injection He as<- <-.
exists 1%Z, (1+0), (upd_pc(pc t1+1)t1). split; [reflexivity|]. split; [unfold spent;lia|]. split; [intros bad;contradiction bad;reflexivity|]. eapply post_jump_sub.
+eapply jc_not_taken; [eassumption|]. cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
+apply post_refl,state_rel_with_pc,Hs.
+cbn. lia.
Qed.
End TailCalls.
End QdNu.
Module QdNv.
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
Import Qa3i QdNl QdNm.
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
Lemma Ykni d l k:level(List.map(zshift d)l)k=zshift d(level l k).
Proof. unfold level. exact(List.map_nth(zshift d)l None(N.to_nat k)). Qed.
Lemma charge_pmax {a} P Q(r:option(result a)) :charge(pmax P Q)r=zmax(charge P r) (charge Q r).
Proof. destruct r as[[]|];cbn[charge pmax p_next p_return p_raise p_halt p_break p_continue];try reflexivity;apply level_lmax. Qed.
Lemma charge_pshift {a} d P(r:option(result a)) :charge(pshift d P)r=zshift d(charge P r).
Proof. destruct r as[[]|];cbn[charge pshift p_next p_return p_raise p_halt p_break p_continue];try reflexivity;apply Ykni. Qed.
Lemma zmax_left x y b:x=Some b ->exists e,zmax x y=Some e/\ (b<=e)%Z.
Proof. intros ->. destruct y as[d|]; [exists(Z.max b d)|exists b];split;try reflexivity;lia. Qed.
Lemma zmax_right x y b:y=Some b ->exists e,zmax x y=Some e/\ (b<=e)%Z.
Proof. intros ->. destruct x as[d|]; [exists(Z.max d b)|exists b];split;try reflexivity;lia. Qed.
Lemma Yknj {a} R F Q(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(YknF R F Q None)r=Some e/\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold YknF. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite charge_pmax,charge_pshift,EQ. apply zmax_right. reflexivity.
Qed.
  Definition Yknk {a} (r:option(result a)) :Z:=match r with None=>1|Some _=>0 end.
Lemma Yknl {a} R F Q K(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(YknF R F Q(Some K))r=Some e/\ (1-R+b+d+Yknk r<=e)%Z.
Proof.
intros EF EQ. unfold YknF. cbv zeta. rewrite EF. cbn[zshift option_map after].
assert(EN:charge(YknB 1 Q)r=Some(Yknk r+d)%Z).
{ destruct r as[x|]; [destruct x;cbn[charge YknB Yknk p_return p_raise p_halt p_break p_continue]in*;rewrite ?Z.add_0_l;exact EQ|].
cbn[charge YknB Yknk p_next]in*. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift,EN.
match goal with|- context[zmax ?u(zmax(zshift ?x(Some ?y)) ?v)] =>destruct(zmax_left(zshift x(Some y))v _ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Yknm {a} R F Q K(r:option(result a))b d:p_raise F=Some b ->charge K r=Some d ->exists e,charge(YknF R F Q(Some K))r=Some e/\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold YknF. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite !charge_pmax, !charge_pshift,EQ.
match goal with|- context[zmax ?u(zmax ?v(zshift ?x(Some d)))] =>destruct(zmax_right v(zshift x(Some d))_ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Yknn {a} R F Q(w:word_loc a)b:p_raise F=Some b ->exists e,charge(YknF R F Q None) (Some(Exception w))=Some e/\ (1-R+b<=e)%Z.
Proof. intros EF. unfold YknF. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn[charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma Ykno {a} R F Q H(r:option(result a))b:halt_view r<>None ->charge F r=Some b ->r<>Some TimeOut ->exists e,charge(YknF R F Q H)r=Some e/\ (1-R+b<=e)%Z.
Proof.
intros view EF T. unfold YknF. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as[[]|];try congruence;try(contradiction view;reflexivity);cbn[charge p_halt]in EF|-*;rewrite EF;reflexivity.
Qed.
Section AmortizedFlatten.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Lemma Yknp(s s1 u z:stackSem.state a c ffi_t) :clock s<>0 ->clock s1=clock s-1 ->spent s z=(1+spent s1 u+spent u z)%Z.
Proof. unfold spent. lia. Qed.
  Theorem Yknq ret_handler lr l1 l2 dest handler R F Q HK s: (handler=None<->HK=None) -> (forall p,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) -> (forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Result(Loc l1 l2)),u) ->credited R Q(ret_handler,u)) -> (forall h k1 k2 K,handler=Some(h,(k1,k2)) ->HK=Some K ->forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Exception(Loc k1 k2)),u) ->credited R K(h,u)) ->credited R(YknF R F Q HK) (Call(Some(ret_handler,(lr,(l1,l2))))dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca Hcah].
apply Bool.andb_true_iff in Hca as[Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn[fst flatten]in Hci|- *.
destruct(flatten false ret_handler n l cs bs)as[xs[nr1 m1]]eqn:F1.
assert(Hci_pre:True ->code_installed(pc t1) ([LabAsm(labLang.LocValue(link_reg t1) (Lab l1 l2)) (n2w 0) []0;compile_jump dest;Label l1 l2 0]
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
destruct(call_jump s' ta dest(regs s')prog0 Hsa ltac:(subst ta;cbn;lia) (fun _ _=>eq_refl)Ef' ltac:(subst ta;cbn[pc inc_pc set_pc upd_reg labSem.set_regs labSem.code];eassumption))as(loc&pc0&El&Hl0&Hstep).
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
assert(total:forall z,spent s z=(1+spent(dec_clock s')sP+spent sP z)%Z)by(intros z;apply Yknp; [exact Ec0|reflexivity]).
assert(HPa:res<>SOME Error ->res<>SOME TimeOut ->exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s')sP)%Z/\ (halt_view res<>None ->clock sP<=labSem.clock t2) /\ fc_post res sP t1' t2 ck(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))loc[] []).
{ intros Hre Hrt. specialize(callee _ eq_refl Ec0). fold s' in callee.
exact(callee true res sP loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hre Hrt Hs1' ltac:(subst t1' ta;exact Hca0)ltac:(subst t1' ta;exact Hcp0)ltac:(subst t1' ta;cbn;rewrite Hl0t;reflexivity)). }
assert(T:len_reg t1' =len_reg t1/\ ptr_reg t1' =ptr_reg t1/\ len2_reg t1' =len2_reg t1/\ ptr2_reg t1' =ptr2_reg t1/\ link_reg t1' =link_reg t1/\ labSem.code t1' =labSem.code t1)by(subst t1' ta;repeat split).
destruct T as(T1&T2&T3&T4&T5&T6).
  assert(Hhd:forall p2 k1 k2 ys nr2 m2,handler=SOME(p2, (k1,k2)) ->flatten false p2 n m1 cs bs= (ys, (nr2,m2)) ->asm_fetch_aux(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (labSem.code t1) =SOME(LabAsm(Jump(Lab n m2)) (n2w 0) []0) /\ loc_to_pc k1 k2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) /\ code_installed(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) (append ys) (labSem.code t1) /\ loc_to_pc n m2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 ->F2. clear -HciAll F2. rewrite F2 in HciAll. cbn[FST fst]in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite<- ?app_assoc in HciAll. cbn[app]in HciAll.
ci_split. repeat split;assumption. }
change(evaluate(prog0,dec_clock(set_var(link_reg t1) (Loc l1 l2)s)))with(evaluate(prog0,dec_clock s'))in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as[x|]; [|injection He as<- <-;congruence].
destruct x as[w|w|k|k|w| |f|].
-   destruct(negb(bool_decide(w=Loc l1 l2)))eqn:Ew; [injection He as<- <-;congruence|].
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
destruct(normal false r s2 n l cs bs tP He Hr Ht HsP ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcar)ltac:(cbn[fst];rewrite F1;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj H1 HpreP))) (every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bR&ckR&tR&chargeR&boundR&remainR&HpR).
cbn[fst]in HpR. rewrite F1 in HpR. cbn[FST fst]in HpR.
cbn[snd]in boundR. rewrite total.
destruct handler as[[p2[k1 k2]]|].
+destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
destruct(Yknl R F Q K r bP bR chargeP chargeR)as(e&chargeE&big).
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
cbn[FST fst]. rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
set(TAIL:=LabAsm(Jump(Lab n m2)) (n2w 0) []0::Label k1 k2 0::append ys++ [Label n m2 0]).
destruct r as[r'|].
*exists e, ((1+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Yknk]in*;lia|]. split; [exact remainR|].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- apply(post_lines _ _ _ _ _(append xs)); [discriminate|exact HpR].
-- rewrite<- HpcP. subst TAIL. len_tac.
*pose proof HpR as HpR'. cbn[fc_post halt_view OPTION_MAP]in HpR'.
destruct HpR' as(_&_&_&_&_&_&HpreR&HpcR&HsR).
pose proof(isPREFIX_trans' _ _ _ HpreP HpreR)as Hpre1R.
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre1R))as Hj'.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlm Hpre1R))as Hlm'.
exists e, ((1+ckP) + (ckR+ (1+0))), (upd_pc(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))tR). split; [exact chargeE|]. split; [cbn[Yknk]in*;lia|]. split; [intros bad;contradiction bad;reflexivity|].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- eapply(post_trans _ _ _ _ _ _ _ _(append xs)TAIL(append xs++TAIL)); [exact HpR| |].
++eapply(post_jump_sub _ _ _ _ _ _[]TAIL).
**eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
**apply post_refl,state_rel_with_pc,HsR.
**rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite<- HpcP. len_tac.
+destruct HK as[K|]; [discriminate(proj1 same eq_refl)|].
destruct(Yknj R F Q r bP bR chargeP chargeR)as(e&chargeE&big).
exists e, ((1+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Yknk]in*;lia|]. split; [exact remainR|]. cbn[FST fst]. rewrite ?append_Append, ?append_List. cbn[app].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append xs)_ _ _ HsimP HpR);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
-   destruct handler as[[p2[k1 k2]]|].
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
destruct(exceptional false r s2 n m1 cs bs tP He Hr Ht HsP ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcah)ltac:(cbn[fst];rewrite F2;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj Hcy HpreP))) (every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bH&ckH&tH&chargeH&boundH&remainH&HpH).
cbn[fst]in HpH. rewrite F2 in HpH. cbn[FST fst]in HpH.
cbn[snd]in boundH. rewrite total.
destruct(Yknm R F Q K r bP bH chargeP chargeH)as(e&chargeE&big).
exists e, ((1+ckP) +ckH),tH. split; [exact chargeE|]. split; [cbn[Yknk]in*;lia|]. split; [exact remainH|]. cbn[FST fst].
rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
apply(post_step _ _ t1 tP _ _(1+ckP)_(append ys)_ _ _ HsimP HpH);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
+injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct HK as[K|]; [discriminate(proj1 same eq_refl)|]. destruct(Yknn R F Q w bP chargeP)as(e&chargeE&big).
destruct(Yajw ckP(Some(Exception w))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest None)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL) (ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct(Ykno R F Q HK(Some(stackSem.Halt w))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
destruct(Yajw ckP(Some(stackSem.Halt w))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL) (ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&remainP&HpP).
destruct(Ykno R F Q HK(Some(FinalFFI f))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
destruct(Yajw ckP(Some(FinalFFI f))sP t1 t1' 1(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL) (ex_intro _ ckP(ex_intro _ tP(conj(N.le_refl ckP) (conj remainP HpP)))))as(ck&t2&le&remain&post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total;unfold spent in*;lia|]. split; [exact remain|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
Qed.
  Theorem Yknr R q lr l1 l2 dest h F Q HK s: (forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) -> (forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R Q(q,u)) ->match h,HK with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R K(k,u) |_,_=>False end ->credited R(YknF R F Q HK) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Proof.
intros callee normal exceptional. apply Yknq.
- destruct h as[(k&k1&k2)|],HK as[K|];try contradiction exceptional;split;congruence.
- exact callee.
- intros p u E C0 V. exact(normal p _ u E C0 V).
- intros k k1 k2 K -> ->p u E C0 V. exact(exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End QdNv.
Module QdNw.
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
Import Qa3i Qa3k Qa3l Qa3m Qa3n QdNq QdNr QdNs QdNt QdNu QdNv QdNm QdNl.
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
  Lemma Ykns p s r u:evaluate(p,s)=(r,u) ->credited_state R T s ->credited_state R T u.
Proof.
intros E[C O]. destruct(evaluate_code_bitmaps p s r u E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(C n q L)|].
apply in_map_iff in M as(x& <- &M);apply In_GENLIST_iff in M as(i&bound& ->).
cbn in L;rewrite O in L;discriminate.
- intro i;rewrite Eo;unfold shift_seq;apply O.
Qed.
  Lemma Yknt s i p F:credited_state R T s ->lookup i(code s)=Some p ->whole T i=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros[K _]L W. destruct(K i p L)as[(C&P&E&W' &le&_)_].
rewrite W in W';injection W' as<-. exists C;auto.
Qed.
Lemma Yknu s i p F:credited_state R T s ->lookup i(code s)=Some p ->any T=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros[K _]L W. destruct(K i p L)as[(C&P&E&W' &le&up)_].
exists C;split;[exact E|exact(ple_trans _ _ _ le(up F W))].
Qed.
Lemma Yknv s i x y F:credited_state R T s ->lookup i(code s)=Some(Seq x y) ->raw T i=Some F ->exists C,cost R T y=Some C/\ ple C F.
Proof. intros[K _]L W. exact(proj2(K i _ L)x y F eq_refl W). Qed.
Lemma Yknw s(regs:fmap N(word_loc a)) (dest:(N+N)%type)p F:credited_state R T s ->find_code dest regs(code s)=Some p ->target T dest=Some F ->exists C,cost R T p=Some C/\ ple C F.
Proof.
intros K. destruct dest as[i|reg];cbn[find_code target]; [apply Yknt;exact K|].
destruct(FLOOKUP regs reg)as[[|loc k]|];try discriminate.
destruct(k=?0); [apply Yknu;exact K|discriminate].
Qed.
End CoveredState.
Section Induction.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(R:Z) (T:table).
Hypothesis pos: (0<=R)%Z.
Definition compound(p:prog a) :bool:=match p with|Seq _ _|If _ _ _ _ _|Loop _|Call _ _ _|RawCall _|JumpLower _ _ _=>true|_=>false end.
Hypothesis leaf:forall p s P,compound p=false ->cost R T p=Some P ->credited R P(p,s).
Hypothesis seq:forall c1 c2 P Q s,credited R P(c1,s) -> (forall u,evaluate(c1,s)=(None,u) ->credited R Q(c2,u)) ->credited R(pthen P Q) (Seq c1 c2,s).
Hypothesis cond:forall cmp r1 ri c1 c2 P Q s,credited R P(c1,s) ->credited R Q(c2,s) ->credited R(YknC c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop:forall c1 B P s,loop_rule R B=Some P ->credited R B(c1,s) -> (forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->credited R P(Loop c1,dec_clock u)) ->credited R P(Loop c1,s).
Hypothesis tail:forall dest F s, (forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(YknD R F) (Call None dest None,s).
Hypothesis rawc:forall dest F s, (forall x y,lookup dest(code s)=Some(Seq x y) ->clock s<>0 ->credited R F(y,dec_clock s)) ->credited R(YknD R F) (RawCall dest,s).
Hypothesis lower:forall r1 r2 dest F s, (forall p,lookup dest(code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock s)) ->credited R(YknE R F) (JumpLower r1 r2 dest,s).
Hypothesis call:forall q lr l1 l2 dest h F Q H s, (forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))) -> (forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R Q(q,u)) ->match h,H with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R K(k,u) |_,_=>False end ->credited R(YknF R F Q H) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Theorem Yknx:forall(x:prog a*stackSem.state a c ffi_t)C,cost R T(fst x)=Some C ->credited_state R T(snd x) ->credited R C x.
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros C E K;cbn[fst snd]in*.
assert(short:forall(q:prog a) (u:stackSem.state a c ffi_t)D,clock u<=clock s -> (psize q<psize p)%nat ->cost R T q=Some D ->credited_state R T u ->credited R D(q,u)).
{ intros q u D le S. apply(IH(q,u)). destruct(N.eq_dec(clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert(early:forall(q:prog a) (u:stackSem.state a c ffi_t)D F,clock u<clock s ->cost R T q=Some D ->ple D F ->credited_state R T u ->credited R F(q,u)).
{ intros q u D F lt D' le U. apply(Ykn3 R D F); [exact le|]. apply(IH(q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p;try(apply leaf; [reflexivity|exact E]).
all:cbn[cost]in E.
- match type of E with context[target T ?d]=>set(dest:=d)in*end.
destruct o as[[q[lr[l1 l2]]]|].
+apply bind_some in E as(F&EF&E). apply bind_some in E as(Q&EQ&E).
assert(after_call:forall(p:prog a)res(u:stackSem.state a c ffi_t) (q':prog a)D,cost R T q'=Some D ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->credited R D(q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply Ykns;[exact Ev|exact K]].
pose proof(evaluate_clock _ _ _ _ Ev)as le;cbn[set_var set_regs dec_clock set_clock clock]in le;lia. }
assert(body:forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->credited R F(p,dec_clock(set_var lr(Loc l1 l2)s))).
{ intros p L nz. destruct(Yknw _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early; [cbn[set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as[[h[k1 k2]]|].
*apply bind_some in E as(H&EH&E). injection E as<-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
*injection E as<-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+destruct o0; [discriminate E|]. apply bind_some in E as(F&EF&E). injection E as<-. apply tail.
intros p L nz. destruct(Yknw _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply seq.
+eapply short; [lia|cbn;lia|exact EP|exact K].
+intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply Ykns;eassumption].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply cond;eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as(B&EB&E). apply(loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof(evaluate_clock _ _ _ _ Ev);cbn[dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change(credited_state R T u);eapply Ykns;eassumption.
- apply bind_some in E as(F&EF&E). injection E as<-. apply lower.
intros p L nz. destruct(Yknt _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(F&EF&E). injection E as<-. apply rawc.
intros x y L nz. destruct(Yknv _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End Induction.
  Theorem cost_sound {a c ffi_t} R T: (0<=R)%Z ->forall(x:prog a*stackSem.state a c ffi_t)C,cost R T(fst x)=Some C ->credited_state R T(snd x) ->credited R C x.
Proof.
intro pos. apply Yknx.
- intros p s P N E. apply(Ykna R T); [exact pos| |exact E].
destruct p;try reflexivity;try discriminate N;discriminate E.
- intros;apply Yknb;assumption.
- intros;apply Yknc;assumption.
- intros c1 B P s;apply Yknd.
- intros;apply credited_Call_none;assumption.
- intros;apply credited_RawCall;assumption.
- intros;apply credited_JumpLower;assumption.
- intros;apply Yknr;assumption.
Qed.
End QdNw.
Module QdNx.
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
Import Qa3i QdNl QdNm QdNw.
Import ZArith.
  Definition entry_ok(R:N) (T:table) (start stub B:N) :bool:=match whole T start with|None=>false|Some P=>(match p_halt P with None=>true|Some h=>(h<=?Z.of_N B+Z.of_N R+1)%Z end&&match p_return P with None=>true|Some b=>match whole T stub with None=>false|Some Q=>match p_halt Q with None=>true|Some d=>(b+d<=?Z.of_N B+Z.of_N R+1)%Z end end end)%bool end.
Section Entry.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Variable(R:N) (T:table).
Hypothesis sound:forall p s C,credited_state(Z.of_N R)T s ->cost(Z.of_N R)T p=Some C ->credited(Z.of_N R)C(p,s).
End Entry.
End QdNx.
Module QdNy.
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
Import Qa3i QdNl QdNm QdNw QdNo QdNx.
Import ZArith FMapPositive.
  Lemma Ykny d i P:whole(YknL d)i=Some P ->exists F,List.In(i,P,F) (rows d).
Proof.
unfold YknL,YknK;cbn[whole]. induction(rows d)as[|[[j Q]G]l IH];cbn[List.fold_right].
- rewrite PositiveMap.gempty. discriminate.
- destruct(N.eq_dec i j)as[->|ne].
+rewrite PositiveMap.gss. intros E. injection E as<-. exists G. left. reflexivity.
+rewrite PositiveMap.gso by(intros E;apply ne;apply(f_equal N.pos)in E;rewrite !N.succ_pos_spec in E;lia).
intros E. destruct(IH E)as[F M]. exists F. right. exact M.
Qed.
Section EntryAll.
Context {a:N} {c ffi_t:Type}.
Variable(R:N) (d:table_data).
Lemma sound p(s:stackSem.state a c ffi_t)C:credited_state(Z.of_N R) (YknL d)s ->cost(Z.of_N R) (YknL d)p=Some C ->credited(Z.of_N R)C(p,s).
Proof. intros K E. exact(cost_sound(Z.of_N R) (YknL d) (N2Z.is_nonneg R) (p,s)C E K). Qed.
  End EntryAll.
  End QdNy.
Module QdNz.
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
Import QdNo QdNy.
Import ZArith.
Local Opaque StackNames.renamed.
    End QdNz.
Module QdO0.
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
Import Qa4a.
Import stackSem.
Import ExactAllocation.
Import AllocationInit.
  Definition Yknz:=6.
  End QdO0.
Module QdO1.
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
Import Qa4F.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post) |crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1|crepLang.While e q=>comparison_cost e+2+post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>1+(fee name+post-rate) |Some(_,Some(_,h))=>3+(fee name+N.max post(seg h post)-rate)end|crepLang.Return es=>comparisons es|crepLang.Raise _|crepLang.Break _|crepLang.Continue _=>0|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q 0) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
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
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YBX due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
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
all:destruct k as[[rts[[tag h]|]]|];cbn[YBX]in*.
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
- unfold Yal1. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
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
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YJn];try solve[injection E as<- <-;cbn[due];lia].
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
End QdO1.
Module QdO2.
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
Import Qa4K QdO1.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))FrontendCrep.crep.
Definition fee_step r(f:funname->N):=let m:=alist_to_fmap(List.map(fun p=>(fst p,seg f r(snd p)0))prgs)in fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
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
Theorem guest_entry_grade_bound input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YEZ input mem))=(r,u) ->r<>Some crepSem.Error ->guest_entry_grade input mem k<=38*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YEZ input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YKb s)=(r,YKb u))in run.
pose proof(crep_steps_bound fee38 38 _ rate38(crepLang.Call None(strlit "main") []) (YKb s)r(YKb u))as B.
assert(C:crepSem.code(YKb s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold YKb;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YEZ input mem)).
rewrite YalM;reflexivity. }
specialize(B C(N.le_0_l _)run ok).
assert(Z:seg fee38 38(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee38(strlit "main")-38)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QdO2.
Module QdO3.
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
Import Qa4G Qa4H QG Qa4I.
Local Opaque structured simplified guestAst sourceDeclarations.
  Definition Yko0 input out C:=forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->evaluate(entry_call,set_clock k s0)=(res,t) ->YWi res out ->k<=C+clock t.
Theorem Yko1 input out events cap:Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists c0 res ct,evaluate_decls(set_structs[] (sourceInitialState input))structured=Some c0/\ evaluate(entry_call,set_clock cap c0)=(res,ct) /\ YWi res out/\ events=io_events(ffi ct).
Proof.
intros price original. destruct(QG.Ya1p input out events cap original price)as(ctx&s0&r&t&C&D&E&O&obs). rewrite guest_ast_structs_empty in C;injection C as<-.
destruct(Yal4 input s0 _ _ _ D E ltac:(intros ->;exact O))as(c0&ct&decls&run&clk&same).
exists c0,r,ct;repeat split;try assumption;now rewrite same.
Qed.
Theorem Yko2 input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists ctx s r t,decs_stcnames[]FrontendGlobals.globals=Some ctx/\ evaluate_decls(set_structs ctx(YalD input mem ls))FrontendGlobals.globals=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YWi r out/\ events=io_events(ffi t).
Proof.
intros M price src. destruct(Yko1 input out events cap price src)as(c0&r&ct&D&E&O&obs).
pose proof(YalG input mem ls cap M ltac:(rewrite src;discriminate))as walk.
assert(priced:Yal6 cap(sourceInitialState input) (strlit "main")structured=Some(r,events)).
{ unfold Yal6;rewrite Yal3,D. unfold Yal5;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YalH _ _ _ _ _ _ priced)as(ctx&s&t&C&A&R&same).
exists ctx,s,r,t;repeat split;try assumption;symmetry;exact same.
Qed.
End QdO3.
Module QdO4.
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
Import Qa4I Qa4J QdO3.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Theorem Yko3 input mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (YEZ input mem))=(res,u) /\ YalJ res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price src. destruct(Yko2 input mem FEMPTY out events cap M price src)as(ctx&st&r&final&C&D&E&O&obs).
destruct(YalL(SUC cap) (YalD input mem FEMPTY) (YEZ input mem)FrontendGlobals.globals(strlit "main")ctx st r final out)as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- rewrite<-globals_eq;apply pan_globalsProof.ALL_DISTINCT_compile_top,YalF.
- reflexivity.
- rewrite YalM,YalI;reflexivity.
- reflexivity.
- reflexivity.
- rewrite<-globals_eq;apply pan_globalsProof.compile_top_localised.
- rewrite<-globals_eq;apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact YalN.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End QdO4.
Module QdO5.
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
Import Qa4K QdO3 QdO4.
Theorem loop_run_at_clock input mem target_mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEZ input mem)) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap in exists ck r u,ck<=guest_entry_grade input mem k/\ evaluate(loopLang.Call None(Some first_name) []None,YalR input mem(k+ck)target_mem)=(r,u) /\ YalS r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yko3 input mem out events cap source_mem priced src)as(r&u&E&O&obs).
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YEZ input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YKb s)=(r,YKb u))in simp.
set(t:=YalR input mem k target_mem).
assert(R:rels(YKb s)t YalO LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(code_rel2 YalO(crepSem.code(YEZ input mem)) (fromAList(compile_prog(ISA riscv_config)FrontendCrep.crep))).
rewrite YalM,loops_eq;exact YalQ.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,YalP in run.
exists ck,(nc_res r),final;split; [exact B|]. split; [exact run|].
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End QdO5.
Module QdO6.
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
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.
Import Qa42 QmJ.
Import LabPrice Qa1q Qa1s.
Local Opaque YSQ Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
  Definition Yko4 input ms(B:N) :Prop:=exists n out ms' io,n<=B/\ targetSem.evaluate(machineConfig baselineSubmission) (sourceFfi input)n ms=(Halt out,(ms',io)).
Lemma Yko5 input ms B C:B<=C ->Yko4 input ms B ->Yko4 input ms C.
Proof. intros L(n&out&m&io&bound&run);exists n,out,m,io;split;[lia|exact run]. Qed.
Theorem Yko6 B: (forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->Yko4 input ms B) ->Certificate baselineSubmission infinity ->Certificate(YWt baselineSubmission(23077+B)) (finite(23077+B)).
Proof.
intros halts baseline. apply YaNq;[exact baseline|].
intros input G out events E Cov ms Rel. destruct(halts input G out events E Cov ms Rel)as(n&o&m&io&bound&run).
pose proof(targetProps.evaluate_clock_le _ _ _ _ _ _ _ _ run ltac:(discriminate)bound)as done_.
unfold Ya00;rewrite done_;discriminate.
Qed.
  End QdO6.
Module QdO7.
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
Import Qa45.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import QmJ.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdO6.
  Definition renamed_run input ms out fuel:Prop:=exists wr v,stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))= (OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YWv wr out.
Definition covered_starts(P:_ ->_ ->_ ->Prop) :Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->P input ms out.
Definition renamed_run_budget limit:Prop:=covered_starts(fun input ms out=>exists fuel,fuel<=limit/\ renamed_run input ms out fuel).
  Definition native_rate x y:Prop:=forall input ms out fuel,target_state_rel riscvTarget bootstrapEndpoint ms ->renamed_run input ms out fuel ->Yko4 input ms(x*fuel+y).
Theorem certificate_at_native_rate x y limit:native_rate x y ->renamed_run_budget limit ->Certificate(YWt baselineSubmission(23077+(x*limit+y))) (finite(23077+(x*limit+y))).
Proof.
intros rate runs. apply Yko6;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct(runs input gas out events src covered ms R)as(fuel&bound&run).
apply(Yko5 input ms(x*fuel+y));[|exact(rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.
  End QdO7.
Module QdO8.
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
Import Qa4K QdNP.
Definition normalized_rate(ds:list(funname* (list N*crepLang.prog 64))) :=List.fold_right(fun f acc=>let p:=crep_arith.simp_prog(snd(snd f))in N.max(N.max(segment_cost p - premium(fst f)) (loop_rate p))acc)0 ds.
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
Theorem guest_entry_grade_bound input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YEZ input mem))=(r,u) ->r<>Some crepSem.Error ->guest_entry_grade input mem k<=103*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YEZ input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YKb s)=(r,YKb u))in run.
pose proof(normalized_rate_sound FrontendCrep.crep)as table.
rewrite guest_loop_rate_value in table.
eapply(crep_steps_bound _ _ table(crepLang.Call None(strlit "main") []) (YKb s)r(YKb u)); [|apply N.le_0_l|exact run|exact ok].
unfold YKb;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YEZ input mem)).
rewrite YalM;reflexivity.
Qed.
End QdO8.
Module QdO9.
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
Import Qa4o Qa4p QmJ.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdNj.
Import QdO7 QdO0.
  Definition word_inputs n:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->Ykmz(compiled_word_start input ms)out events n.
  Definition Yko7 f n:=f*n+1.
  Definition Yko8 f:Prop:=forall n,word_inputs n ->renamed_run_budget(Yko7 f n).
Theorem word_renamed_runs:Yko8 Yknz.
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k&r&u&bound&E&outcome&trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=Yknz*n+1/\ stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YWv wr out/\ events=io_events(stackSem.ffi v)).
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
  Definition Yko9 f x y n:=23077+(x*Yko7 f n+y).
Theorem YkoA f x y n:Yko8 f ->native_rate x y ->word_inputs n ->Certificate(YWt baselineSubmission(Yko9 f x y n)) (finite(Yko9 f x y n)).
Proof. intros front rate cost. exact(certificate_at_native_rate x y(Yko7 f n)rate(front n cost)). Qed.
    End QdO9.
Module QdOA.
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
Import Qa3i QdNl.
  Definition work(a:N) := (asm_or_cbw a+asm_with_lab a)%type.
Definition YkoB {a} (l:line a) :option(work a) :=match l with|Label _ _ _=>None|Asm x _ _=>Some(inl x) |LabAsm y _ _ _=>Some(inr y)end.
Definition YkoC {a} (cost:work a->N) (l:line a) :N:=match YkoB l with Some x=>cost x|None=>0 end.
Section Weight.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s t u:labSem.state a c ffi_t).
  Definition YS1 s:option(labSem.state a c ffi_t) :=if labSem.clock s=? 0 then None else match labSem.evaluate_body(fun t=>(targetSem.TimeOut,t))s with| (targetSem.TimeOut,t)=>Some t|_=>None end.
Fixpoint weight_f(n:nat)s:N:=match n with|O=>0|Datatypes.S n=>if labSem.clock s=? 0 then 0 else match asm_fetch s with None=>0|Some l=>YkoC cost l+match YS1 s with Some t=>weight_f n t|None=>0 end end end.
  Definition YJk s:=weight_f(Datatypes.S(N.to_nat(labSem.clock s)))s.
Ltac body_cases:=repeat match goal with| |- context[match ?x with _=>_ end] =>lazymatch x with context[match _ with _=>_ end] =>fail|_=>idtac end;let E:=fresh "E" in destruct x eqn:E;cbn beta iota zeta end.
  Lemma YkoD s u:YS1 s=Some u ->labSem.evaluate s=labSem.evaluate u.
Proof.
intro H. rewrite labSem.evaluate_def. change(labSem.evaluate_body labSem.evaluate s=labSem.evaluate u).
unfold YS1 in H. destruct(labSem.clock s=? 0)eqn:Z0; [discriminate H|].
unfold labSem.evaluate_body in*. rewrite Z0 in*. revert H. body_cases;intro H;first[discriminate H|injection H as<-;reflexivity].
Qed.
Lemma YkoE s u:YS1 s=Some u ->labSem.clock s<>0/\ labSem.clock u=labSem.clock s-1.
Proof.
intro H. unfold YS1 in H. destruct(labSem.clock s=? 0)eqn:Z0; [discriminate H|].
split; [apply N.eqb_neq;exact Z0|].
unfold labSem.evaluate_body in H. rewrite Z0 in H. revert H. body_cases;intro H;first[discriminate H|injection H as<-];try match goal with E:share_mem_op _ _ _ _=Some(FFI_return _ _,_) |- _=>apply share_mem_op_clock in E;cbn;rewrite E;reflexivity end;cbn[labSem.clock inc_pc labSem.dec_clock upd_pc upd_reg set_pc labSem.set_clock labSem.set_regs labSem.set_code_buffer];rewrite ?asm_inst_clock;reflexivity.
Qed.
  Lemma YkoF:forall n m s, (N.to_nat(labSem.clock s)<n)%nat -> (N.to_nat(labSem.clock s)<m)%nat ->weight_f n s=weight_f m s.
Proof.
induction n as[|n IH];intros m s A B; [lia|]. destruct m as[|m]; [lia|]. cbn[weight_f].
destruct(labSem.clock s=? 0); [reflexivity|]. destruct(asm_fetch s)as[l|]; [|reflexivity].
destruct(YS1 s)as[t|]eqn:E; [|reflexivity].
apply YkoE in E as[nz C]. rewrite(IH m t); [reflexivity|lia|lia].
Qed.
Lemma YkoG s:YJk s=if labSem.clock s=? 0 then 0 else match asm_fetch s with None=>0|Some l=>YkoC cost l+match YS1 s with Some t=>YJk t|None=>0 end end.
Proof.
unfold YJk at 1. cbn[weight_f]. destruct(labSem.clock s=? 0); [reflexivity|].
destruct(asm_fetch s)as[l|]; [|reflexivity]. destruct(YS1 s)as[t|]eqn:E; [|reflexivity].
apply YkoE in E as[nz C]. unfold YJk. f_equal. apply YkoF;lia.
Qed.
Lemma YkoH s u l:asm_fetch s=Some l ->YS1 s=Some u ->YJk s=YkoC cost l+YJk u.
Proof.
intros F N0. rewrite YkoG,F,N0. destruct(YkoE _ _ N0)as[nz _].
rewrite(proj2(N.eqb_neq _ _)nz). reflexivity.
Qed.
Lemma YkoI s l:asm_fetch s=Some l ->YS1 s=None ->YJk s<=YkoC cost l.
Proof. intros F N0. rewrite YkoG,F,N0. destruct(labSem.clock s=? 0);lia. Qed.
    Definition paid t1 t2(W:N) :Prop:=exists ck,forall K,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck+K)t1)=labSem.evaluate(labSem.set_clock(labSem.clock t2+K)t2) /\ YJk(labSem.set_clock(labSem.clock t1+ck+K)t1)<=W+YJk(labSem.set_clock(labSem.clock t2+K)t2).
  Definition halted t1 res t2(W:N) :Prop:=exists ck,labSem.evaluate(labSem.set_clock(labSem.clock t1+ck)t1)=(res,t2) /\ YJk(labSem.set_clock(labSem.clock t1+ck)t1)<=W.
Lemma YkoJ t:paid t t 0.
Proof. exists 0;intro K;rewrite N.add_0_r;split; [reflexivity|lia]. Qed.
Lemma paid_trans t1 t2 t3 V W:paid t1 t2 V ->paid t2 t3 W ->paid t1 t3(V+W).
Proof.
intros[c1 A] [c2 B]. exists(c1+c2);intro K.
destruct(A(c2+K))as[A1 A2], (B K)as[B1 B2].
replace(labSem.clock t1+(c1+c2)+K)with(labSem.clock t1+c1+(c2+K))by lia.
replace(labSem.clock t2+(c2+K))with(labSem.clock t2+c2+K)in A1,A2 by lia.
split; [rewrite A1;exact B1|lia].
Qed.
Lemma YkoK t1 t2 V W:V<=W ->paid t1 t2 V ->paid t1 t2 W.
Proof. intros L[ck A]. exists ck;intro K;destruct(A K);split; [assumption|lia]. Qed.
Lemma YkoL t1 t2 res t3 V W:paid t1 t2 V ->halted t2 res t3 W ->halted t1 res t3(V+W).
Proof.
intros[c1 A] (c2&B1&B2). exists(c1+c2). destruct(A c2)as[A1 A2].
rewrite N.add_assoc. split; [rewrite A1;exact B1|lia].
Qed.
    Definition one_step t(x:work a)u:Prop:= (exists l,asm_fetch t=Some l/\ YkoB l=Some x) /\ forall K,K<>0 ->YS1(labSem.set_clock K t)=Some(labSem.set_clock(K-1)u).
Lemma YkoM t x u K:one_step t x u ->K<>0 ->labSem.evaluate(labSem.set_clock K t)=labSem.evaluate(labSem.set_clock(K-1)u) /\ YJk(labSem.set_clock K t)=cost x+YJk(labSem.set_clock(K-1)u).
Proof.
intros[(l&F&X)S]nz. specialize(S K nz). split; [exact(YkoD _ _ S)|].
rewrite(YkoH(labSem.set_clock K t)_ l F S). unfold YkoC. rewrite X. reflexivity.
Qed.
  Lemma paid_step t x u:one_step t x u ->labSem.clock t<=labSem.clock u+1 ->paid t u(cost x).
Proof.
intros S le. exists(labSem.clock u+1-labSem.clock t). intro K.
replace(labSem.clock t+(labSem.clock u+1-labSem.clock t)+K)with(labSem.clock u+K+1)by lia.
destruct(YkoM t x u(labSem.clock u+K+1)S ltac:(lia))as[A B].
replace(labSem.clock u+K+1-1)with(labSem.clock u+K)in A,B by lia.
split; [exact A|rewrite B;reflexivity].
Qed.
Lemma YkoN t x u k:one_step t x u ->one_step t x(labSem.set_clock k u).
Proof. intro S;exact S. Qed.
  Lemma YkoO t x u:one_step t x u ->labSem.clock u=labSem.clock t ->paid t(labSem.dec_clock u) (cost x).
Proof.
intros S E. apply paid_step; [exact(YkoN _ _ _ _ S)|].
change(labSem.clock t<=labSem.clock u-1+1). lia.
Qed.
Ltac step_tac F:=intros;split; [eexists;split; [exact F|reflexivity]|];let K:=fresh "K" in let nz:=fresh "nz" in intros K nz;unfold YS1;change(labSem.clock(labSem.set_clock K _))with K;rewrite(proj2(N.eqb_neq _ _)nz);unfold labSem.evaluate_body;change(labSem.clock(labSem.set_clock K _))with K;rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
Lemma YkoP t i b n:asm_fetch t=Some(Asm(Asmi(asm.Inst i))b n) ->failed(asm_inst i t)=false ->one_step t(inl(Asmi(asm.Inst i))) (inc_pc(asm_inst i t)).
Proof.
intros F ok. step_tac F. cbv zeta. rewrite asm_inst_with_clock.
change(failed(labSem.set_clock K(asm_inst i t)))with(failed(asm_inst i t)). rewrite ok. reflexivity.
Qed.
Lemma YkoQ t b n:asm_fetch t=Some(Asm(Asmi(asm.Inst asm.Skip))b n) ->failed t=false ->one_step t(inl(Asmi(asm.Inst asm.Skip))) (inc_pc t).
Proof. exact(YkoP t asm.Skip b n). Qed.
Lemma YkoR t r b n l1 l2 p:asm_fetch t=Some(Asm(Asmi(JumpReg r))b n) ->read_reg r t=Loc l1 l2 ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inl(Asmi(JumpReg r))) (upd_pc p t).
Proof.
intros F R L. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t). rewrite R.
change(labSem.code(labSem.set_clock K t))with(labSem.code t). rewrite L. reflexivity.
Qed.
Lemma YkoS t r1 r2 b n w1 w2 cb:asm_fetch t=Some(Asm(Cbw r1 r2)b n) ->read_reg r1 t=Word w1 ->read_reg r2 t=Word w2 ->buffer_write(labSem.code_buffer t)w1(w2w w2)=Some cb ->one_step t(inl(Cbw r1 r2)) (inc_pc(labSem.set_code_buffer cb t)).
Proof.
intros F R1 R2 B. step_tac F. change(read_reg r1(labSem.set_clock K t))with(read_reg r1 t).
change(read_reg r2(labSem.set_clock K t))with(read_reg r2 t). rewrite R1,R2.
change(labSem.code_buffer(labSem.set_clock K t))with(labSem.code_buffer t). rewrite B. reflexivity.
Qed.
Lemma YkoT t l1 l2 w b n p:asm_fetch t=Some(LabAsm(Jump(Lab l1 l2))w b n) ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inr(Jump(Lab l1 l2))) (upd_pc p t).
Proof.
intros F L. step_tac F. cbn[get_pc_value]. change(labSem.code(labSem.set_clock K t))with(labSem.code t).
rewrite L. reflexivity.
Qed.
Lemma YkoU t cmp r ri l1 l2 w b n p:asm_fetch t=Some(LabAsm(JumpCmp cmp r ri(Lab l1 l2))w b n) ->wordSem.word_cmp cmp(read_reg r t) (reg_imm ri t)=Some true ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inr(JumpCmp cmp r ri(Lab l1 l2))) (upd_pc p t).
Proof.
intros F C L. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t).
change(reg_imm ri(labSem.set_clock K t))with(reg_imm ri t). rewrite C.
cbn[get_pc_value]. change(labSem.code(labSem.set_clock K t))with(labSem.code t). rewrite L. reflexivity.
Qed.
Lemma YkoV t cmp r ri lb w b n:asm_fetch t=Some(LabAsm(JumpCmp cmp r ri lb)w b n) ->wordSem.word_cmp cmp(read_reg r t) (reg_imm ri t)=Some false ->one_step t(inr(JumpCmp cmp r ri lb)) (inc_pc t).
Proof.
intros F C. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t).
change(reg_imm ri(labSem.set_clock K t))with(reg_imm ri t). rewrite C. reflexivity.
Qed.
Lemma YkoW t r l1 l2 w b n p:asm_fetch t=Some(LabAsm(labLang.LocValue r(Lab l1 l2))w b n) ->loc_to_pc l1 l2(labSem.code t)=Some p ->one_step t(inr(labLang.LocValue r(Lab l1 l2))) (inc_pc(upd_reg r(Loc l1 l2)t)).
Proof.
intros F L. step_tac F. cbn[get_pc_value lab_to_loc]. change(labSem.code(labSem.set_clock K t))with(labSem.code t).
rewrite L,lab_filterProof.bd_some_none. reflexivity.
Qed.
  Definition YkoX t idx(ffi':ffi_state ffi_t) (bytes:list word8) (ad:word a) (p k:N) :labSem.state a c ffi_t:=labSem.mk_state(fun r=>targetSem.get_reg_value(io_regs t 0(ExtCall idx)r) (labSem.regs t r)Word) (fun n=>io_fp_regs t 0 n) (write_bytearray ad bytes(mem t) (mem_domain t) (labSem.be t)) (mem_domain t) (shared_mem_domain t)p(labSem.be t)ffi' (shift_seq 1(io_regs t)) (cc_regs t) (shift_seq 1(io_fp_regs t)) (cc_fp_regs t) (labSem.code t) (labSem.compile t) (labSem.compile_oracle t) (labSem.code_buffer t)k(failed t) (ptr_reg t) (len_reg t) (ptr2_reg t) (len2_reg t) (link_reg t).
Section External.
Variables(t:labSem.state a c ffi_t) (idx:mlstring) (w:word a) (b:list word8) (n:N) (wl wp wl2 wp2:word a) (l1 l2:N) (bytes bytes2:list word8) (p:N).
Hypothesis F:asm_fetch t=Some(LabAsm(CallFFI idx)w b n).
Hypothesis R1:labSem.regs t(len_reg t)=Word wl.
Hypothesis R2:labSem.regs t(ptr_reg t)=Word wp.
Hypothesis R3:labSem.regs t(len2_reg t)=Word wl2.
Hypothesis R4:labSem.regs t(ptr2_reg t)=Word wp2.
Hypothesis R5:labSem.regs t(link_reg t)=Loc l1 l2.
Hypothesis B1:read_bytearray wp(w2n wl) (mem_load_byte_aux(mem t) (mem_domain t) (labSem.be t))=Some bytes.
Hypothesis B2:read_bytearray wp2(w2n wl2) (mem_load_byte_aux(mem t) (mem_domain t) (labSem.be t))=Some bytes2.
Hypothesis L:loc_to_pc l1 l2(labSem.code t)=Some p.
Lemma YkoY ffi' new k:call_FFI(labSem.ffi t) (ExtCall idx)bytes bytes2=FFI_return ffi' new ->one_step t(inr(CallFFI idx)) (YkoX t idx ffi' new wp2 p k).
Proof.
intro C. step_tac F.
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
Lemma YkoZ o:call_FFI(labSem.ffi t) (ExtCall idx)bytes bytes2=FFI_final o ->halted t(targetSem.Halt(FFI_outcome o)) (labSem.set_clock(labSem.clock t+1)t) (cost(inr(CallFFI idx))).
Proof.
intro C. exists 1. assert(nz:labSem.clock t+1<>0)by lia.
split.
- rewrite(lev_callffi(labSem.set_clock(labSem.clock t+1)t)idx w b n nz F).
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
- apply(YkoI(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YS1,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
End External.
Lemma Ykoa t op r ad b n f l u:asm_fetch t=Some(Asm(ShareMem op r ad)b n) ->share_mem_op op r ad t=Some(FFI_return f l,u) ->one_step t(inl(ShareMem op r ad)) (set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u)).
Proof. intros F S. step_tac F. rewrite share_mem_op_set_clock,S. reflexivity. Qed.
Lemma Ykob t op r ad b n o u:asm_fetch t=Some(Asm(ShareMem op r ad)b n) ->share_mem_op op r ad t=Some(FFI_final o,u) ->halted t(targetSem.Halt(FFI_outcome o)) (labSem.set_clock(labSem.clock t+1)t) (cost(inl(ShareMem op r ad))).
Proof.
intros F S. pose proof(share_mem_op_final _ _ _ _ _ _ S)as ->.
exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_shm(labSem.set_clock(labSem.clock t+1)t)op r ad b n nz F),share_mem_op_set_clock,S. reflexivity.
- apply(YkoI(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YS1,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F,share_mem_op_set_clock,S. reflexivity.
Qed.
Lemma Ykoc t w b n v:asm_fetch t=Some(LabAsm labLang.Halt w b n) ->labSem.regs t(ptr_reg t)=Word v ->halted t(halt_word_view(Word v)) (labSem.set_clock(labSem.clock t+1)t) (cost(inr labLang.Halt)).
Proof.
intros F R. exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_halt(labSem.set_clock(labSem.clock t+1)t)w b n nz F). cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R.
cbn[halt_word_view]. destruct(bool_decide _);reflexivity.
- apply(YkoI(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YS1,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. destruct(bool_decide _);reflexivity.
Qed.
  Lemma Ykod t w b n l1 l2:asm_fetch t=Some(LabAsm labLang.Halt w b n) ->labSem.regs t(ptr_reg t)=Loc l1 l2 ->halted t targetSem.Error(labSem.set_clock(labSem.clock t+1)t) (cost(inr labLang.Halt)).
Proof.
intros F R. exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_halt(labSem.set_clock(labSem.clock t+1)t)w b n nz F).
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
- apply(YkoI(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YS1,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
Qed.
End Weight.
  Section Conclusion.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
  Definition wpost(r:option(result a)) (s2:stackSem.state a c ffi_t)t1 t2(W:N) (lines:list(line a)) (n:N) (cs bs:list N) :Prop:=match halt_view r with|SOME res=>halted cost t1 res t2 W/\ labSem.ffi t2=ffi s2|NONE=>paid cost t1 t2 W/\ len_reg t2=len_reg t1/\ ptr_reg t2=ptr_reg t1/\ len2_reg t2=len2_reg t1/\ ptr2_reg t2=ptr2_reg t1/\ link_reg t2=link_reg t1/\ isPREFIX(labSem.code t1) (labSem.code t2) /\ match OPTION_MAP(fun w=>result_view w n cs bs)r with|NONE=>pc t2=pc t1+LENGTH(FILTER(negb ∘ is_Label)lines) /\ state_rel s2 t2|SOME(Vloc n1 n2) => (forall n,IS_SOME(lookup n(code s2)) ->IS_SOME(loc_to_pc n 0(labSem.code t2))) /\ forall w,loc_to_pc n1 n2(labSem.code t2) =SOME w ->w=pc t2/\ state_rel s2 t2|SOME(Vcont n1 n2) =>state_rel s2 t2/\ code_installed(pc t2) [LabAsm(Jump(Lab n1 n2)) (n2w 0) []0] (labSem.code t2) |SOME Vtimeout=>labSem.ffi t2=ffi s2/\ labSem.clock t2=0|_=>False end end.
Lemma Ykoe r s2 t1 t1' t2 V W(L L':list(line a))n cs bs:paid cost t1 t1' V ->wpost r s2 t1' t2 W L' n cs bs ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->link_reg t1' =link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') ->pc t1' +LENGTH(FILTER(negb ∘ is_Label)L') =pc t1+LENGTH(FILTER(negb ∘ is_Label)L) ->wpost r s2 t1 t2(V+W)L n cs bs.
Proof.
intros Hstep Hp E1 E2 E3 E4 E5 Hpre Hpc. unfold wpost in*. destruct(halt_view r)as[res|].
- destruct Hp as[H F]. split; [exact(YkoL _ _ _ _ _ _ _ Hstep H)|exact F].
- destruct Hp as(P&F1&F2&F3&F4&F5&Hpre' &Hm).
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))));try congruence.
+exact(paid_trans _ _ _ _ _ _ Hstep P).
+exact(isPREFIX_trans' _ _ _ Hpre Hpre').
+destruct(OPTION_MAP _ r)as[[]|];try exact Hm. destruct Hm as[Hm1 Hm2]. split; [lia|exact Hm2].
Qed.
Lemma Ykof r s1 s2 t1 t2 t3 V W(L1 L2 L:list(line a))n cs bs:wpost NONE s1 t1 t2 V L1 n cs bs ->wpost r s2 t2 t3 W L2 n cs bs ->LENGTH(FILTER(negb ∘ is_Label)L) =LENGTH(FILTER(negb ∘ is_Label)L1) +LENGTH(FILTER(negb ∘ is_Label)L2) ->wpost r s2 t1 t3(V+W)L n cs bs.
Proof.
intros H1 H2 HL. cbn[wpost halt_view OPTION_MAP]in H1.
destruct H1 as(P&F1&F2&F3&F4&F5&Hpre&Hpc&_).
apply(Ykoe _ _ _ t2 _ _ _ _ L2);try assumption;try congruence. lia.
Qed.
Lemma Ykog r s2 t1 t2 W(L L':list(line a))n cs bs:r<>NONE ->wpost r s2 t1 t2 W L n cs bs ->wpost r s2 t1 t2 W L' n cs bs.
Proof.
intros Hr Hp. unfold wpost in*. destruct(halt_view r); [exact Hp|].
destruct r as[r|]; [|congruence]. exact Hp.
Qed.
Lemma Ykoh s t n cs bs:state_rel s t ->wpost NONE s t t 0[]n cs bs.
Proof.
intros Hs. cbn[wpost halt_view OPTION_MAP].
refine(conj(YkoJ _ _) (conj _(conj _(conj _(conj _(conj _(conj _ _)))))));try reflexivity;try apply isPREFIX_REFL.
split; [cbn;lia|exact Hs].
Qed.
  Lemma Ykoi r s2 t1 p V W t2(L' L:list(line a))n cs bs:paid cost t1(upd_pc p t1)V ->wpost r s2(upd_pc p t1)t2 W L' n cs bs ->p+LENGTH(FILTER(negb ∘ is_Label)L') =pc t1+LENGTH(FILTER(negb ∘ is_Label)L) ->wpost r s2 t1 t2(V+W)L n cs bs.
Proof.
intros Hstep Hp Hpc. apply(Ykoe _ _ _ _ _ _ _ _ L' _ _ _ Hstep Hp);try reflexivity.
- apply isPREFIX_REFL.
- exact Hpc.
Qed.
End Conclusion.
  Definition wcredited {a c ffi_t} (cost:work a->N) (R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) :Prop:=forall(t:bool)r s2 n l cs bs t1,evaluate x=(r,s2) ->r<>SOME Error ->r<>SOME TimeOut ->state_rel(snd x)t1 ->call_args(fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->code_installed(pc t1) (append(FST(flatten t(fst x)n l cs bs))) (labSem.code t1) ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++[0]) ->exists b W t2,charge P r=Some b/\ (Z.of_N W<=b+R*spent(snd x)s2)%Z/\ wpost cost r s2 t1 t2 W(append(FST(flatten t(fst x)n l cs bs)))n cs bs.
Lemma Ykoj {a c F} cost R P Q(x:prog a*stackSem.state a c F) :ple P Q ->wcredited cost R P x ->wcredited cost R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B C D E G I)as(b&W&t2&X&Y&Z0).
destruct(Ykn2 _ _ _ _ L X)as(d&X' &le). exists d,W,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
End QdOA.
Module QdOB.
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
Import Qa3i QdNl QdOA.
Import ZArith.
Import QdNl QdNm.
Local Open Scope N_scope.
  Record kinds(a:N) :=mk_kinds {
k_inst:asm.inst a ->N;k_reg:N;k_cbw:N;k_share:memop ->N;k_jump:N;k_cmp:N;k_loc:N;k_ffi:N;k_halt:N }.
Arguments mk_kinds {a}. Arguments k_inst {a}. Arguments k_reg {a}. Arguments k_cbw {a}.
Arguments k_share {a}. Arguments k_jump {a}. Arguments k_cmp {a}. Arguments k_loc {a}.
Arguments k_ffi {a}. Arguments k_halt {a}.
  Definition Yqb {a} (W:kinds a) (x:work a) :N:=match x with|inl(Asmi(asm.Inst i))=>k_inst W i|inl(Asmi(JumpReg _))=>k_reg W|inl(Asmi _)=>0|inl(Cbw _ _)=>k_cbw W|inl(ShareMem op _ _)=>k_share W op|inr(Jump _)=>k_jump W|inr(JumpCmp _ _ _ _)=>k_cmp W|inr(labLang.LocValue _ _)=>k_loc W|inr(CallFFI _)=>k_ffi W|inr labLang.Halt=>k_halt W|inr _=>0 end.
Section WeightRules.
Context {a:N} (W:kinds a) (R:Z).
Definition ofw(n:N) :=Z.of_N n.
Definition Ykok(d:(N+N)%type) :=match d with inl _=>k_jump W|inr _=>k_reg W end.
Definition Ykol(x y:prog a)P Q:=if(is_Skip x&&is_Skip y)%bool then pmax P Q else pmax(pshift(ofw(k_cmp W))P) (pshift(ofw(k_cmp W)) (if(is_Skip x||is_Skip y||noret x||noret y)%bool then Q else YknB(ofw(k_jump W))Q)).
  Definition Ykom B:option price:=let ok:=match zmax(p_next B) (level(p_continue B)0)with Some d=>(d+ofw(k_jump W)<=?R)%Z|None=>true end in if ok then Some(mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B) (List.tl(p_break B)) (List.tl(p_continue B)))else None.
Definition Ykon j F:=let E:=zshift(ofw j-R)in mk_price None(E(p_return F)) (E(p_raise F)) (E(p_halt F)) [] [].
Definition Ykoo F:=pmax(Ykn0(ofw(k_cmp W))) (Ykon(k_cmp W)F).
Definition Ykop d F Q(H:option price) :=let E:=zshift(ofw(k_loc W+Ykok d)-R)in let ends:=mk_price None None(match H with None=>E(p_raise F) |Some _=>None end) (E(p_halt F)) [] []in pmax ends(match H with|None=>after(E(p_return F))Q|Some K=>pmax(after(E(p_return F)) (YknB(ofw(k_jump W))Q)) (after(E(p_raise F))K)end).
Fixpoint wcost(T:table) (p:prog a) :option price:=match p with|Skip=>Some(Ykn0 0) |stackLang.Inst i=>Some(Ykn0(ofw(k_inst W i))) |stackLang.LocValue _ _ _=>Some(Ykn0(ofw(k_loc W))) |CodeBufferWrite _ _=>Some(Ykn0(ofw(k_cbw W))) |Tick=>Some(Ykn0(ofw(k_inst W asm.Skip)-R)%Z) |ShMemOp op _ _=>Some(mk_price(Some(ofw(k_share W op)-R)%Z)None None(Some(ofw(k_share W op))) [] []) |FFI _ _ _ _ _ _=>let e:=ofw(k_loc W+k_ffi W)in Some(mk_price(Some e)None None(Some e) [] []) |stackLang.Halt _=>Some(Ykn7(ofw(k_halt W))) |Return _=>Some(Ykn5(ofw(k_reg W))) |Raise _=>Some(Ykn6(ofw(k_reg W))) |stackLang.Break k=>Some(Ykn9 k(ofw(k_jump W))) |stackLang.Continue k=>Some(YknA k 0) |Seq x y=>bind(wcost T x) (fun P=>bind(wcost T y) (fun Q=>Some(pthen P Q))) |If _ _ _ x y=>bind(wcost T x) (fun P=>bind(wcost T y) (fun Q=>Some(Ykol x y P Q))) |Loop x=>bind(wcost T x)Ykom|Call None d None=>bind(target T d) (fun F=>Some(Ykon(Ykok d)F)) |Call None _(Some _)=>None|RawCall i=>bind(raw T i) (fun F=>Some(Ykon(k_jump W)F)) |JumpLower _ _ i=>bind(whole T i) (fun F=>Some(Ykoo F)) |Call(Some(q,_))d h=>bind(target T d) (fun F=>bind(wcost T q) (fun Q=>match h with None=>Some(Ykop d F Q None) |Some(k,_)=>bind(wcost T k) (fun K=>Some(Ykop d F Q(Some K)))end)) |_=>None end.
Definition wcovers T i(p:prog a) := (exists C P,wcost T p=Some C/\ whole T i=Some P/\ ple C P/\ (forall A,any T=Some A ->ple P A)) /\ (forall x y F,p=Seq x y ->raw T i=Some F ->exists C,wcost T y=Some C/\ ple C F).
Definition Ykoq {c F} T(s:stackSem.state a c F) := (forall i p,lookup i(code s)=Some p ->wcovers T i p) /\ (forall n,FST(SND(compile_oracle s n))=[]).
End WeightRules.
  End QdOB.
Module QdOC.
Import Base.
Import words.
Import asm.
Import QdOB.
Open Scope N_scope.
  Definition Ykor(w:word 64) :N:=let n:=w2n w in if(n<? 2^11) || (2^64-2^11<=? n)then 1 else if(n<? 2^31) || (2^64-2^31<=? n)then 2 else 6.
  Definition Ykos(i:asm.inst 64) :N:=match i with|asm.Skip=>0|asm.Const _ w=>Ykor w|asm.Arith(asm.Shift ast.Ror _ _(asm.Imm _)) =>3|asm.Arith(asm.Shift ast.Ror _ _(asm.Reg _)) =>5|asm.Arith(asm.LongMul _ _ _ _) =>2|asm.Arith(asm.AddCarry _ _ _ _) |asm.Arith(asm.AddOverflow _ _ _ _) |asm.Arith(asm.SubOverflow _ _ _ _) =>6|_=>1 end.
  Definition Ykot:kinds 64:= {|k_inst:=Ykos;k_reg:=1;k_cbw:=1;k_share:=fun _=>2;k_jump:=2;k_cmp:=2;k_loc:=2;k_ffi:=2;k_halt:=3|}.
  End QdOC.
Module QdOD.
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
Import LabPrice Qa1n.
Import Qa1q.
Import Qa1s QmJ QdOA.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
  Definition need(x:work 64) (w:N) :N:=match x with|inl(ShareMem _ _ _)=>1|inl(Asmi(JumpReg _))=>N.max 1 w|inr(CallFFI _) |inr labLang.Halt=>1+w|_=>w end.
Definition installs(x:work 64) :=match x with inr Install=>true|_=>false end.
  Definition Ykou(cost:work 64->N) (source target_code:labLang.prog 64) :=forall pc line,asm_fetch_aux pc source=Some line ->exists x,YkoB line=Some x/\ need x(YaNW target_code pc)<=cost x/\ installs x=false.
  Definition Ykov(cost:work 64->N) (line:labLang.line 64) (tail:N*bool) :N*bool:=match YkoB line with|None=>(line_length line+fst tail,snd tail) |Some x=>(0,(need x((line_length line+fst tail)/4)<=?cost x) &&negb(installs x) &&snd tail)%bool end.
Definition Ykow(cost:work 64->N) (code:labLang.prog 64) :N*bool:=fold_right(fun section tail=>match section with Section_ _ lines=>fold_right(Ykov cost)tail lines end) (0,true)code.
Lemma Ykox {b} (line:labLang.line b) :is_Label line=match YkoB line with None=>true|Some _=>false end.
Proof. destruct line;reflexivity. Qed.
Lemma Ykoy cost code: (forall base,pos_val 0 base code=base+fst(Ykow cost code)) /\ (snd(Ykow cost code)=true ->forall pc line,asm_fetch_aux pc code=Some line ->exists x w,YkoB line=Some x/\ need x(w/4)<=cost x/\ installs x=false/\ forall base,pos_val(pc+1)base code=pos_val pc base code+w).
Proof.
induction code as[|[k lines]rest IH].
{ split; [intro base;change(base=base+0);lia|intros _ pc line F;discriminate F]. }
induction lines as[|line lines IHlines]; [exact IH|].
destruct IHlines as[zero step].
change(Ykow cost(Section_ k(line::lines)::rest))with(Ykov cost line(Ykow cost(Section_ k lines::rest))).
unfold Ykov. pose proof(Ykox line)as L. destruct(YkoB line)as[x|]eqn:X.
- split.
+intro base. rewrite(proj2(proj2(pos_val_def _ _ _ _ _ _))),L. change(base=base+0);lia.
+cbn[snd]. intros ok pc line' F. apply Bool.andb_true_iff in ok as[ok more].
apply Bool.andb_true_iff in ok as[le inst]. apply N.leb_le in le. apply Bool.negb_true_iff in inst.
rewrite(proj2(proj2 asm_fetch_aux_def)),L in F. destruct(N.eqb_spec pc 0)as[->|nz].
*injection F as<-. exists x,(line_length line+fst(Ykow cost(Section_ k lines::rest))).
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
Lemma Ykoz(x y:labLang.line 64) :line_similar x y ->YkoB x=YkoB y.
Proof. destruct x,y;cbn;try contradiction; [reflexivity|intros ->;reflexivity|intros ->;reflexivity]. Qed.
Theorem Ykp0 cost source target_code:code_similar source target_code ->snd(Ykow cost target_code)=true ->Ykou cost source target_code.
Proof.
intros sim ok pc line F.
pose proof(code_similar_IMP_asm_fetch_aux_line_similar pc _ _ sim)as same. rewrite F in same.
destruct same as[[bad _]|(x&y&E&Y&lines)]; [discriminate|]. injection E as<-.
destruct(proj2(Ykoy cost target_code)ok _ _ Y)as(z&w&W&le&inst&move).
exists z. split; [rewrite(Ykoz _ _ lines);exact W|]. split; [|exact inst].
unfold YaNW. rewrite move. replace(pos_val pc 0 target_code+w-pos_val pc 0 target_code)with w by lia. exact le.
Qed.
Definition Ykp1 {L} (cost:work 64->N) (l:option(labLang.prog 64*L)) :bool:=match l with Some(layout,_)=>snd(Ykow cost layout) |None=>false end.
Lemma Ykp2 {L} cost(l:option(labLang.prog 64*L))layout labs:Ykp1 cost l=true ->l=Some(layout,labs) ->snd(Ykow cost layout)=true.
Proof. intros C ->. exact C. Qed.
  Import Qa1t.
Local Opaque YaNu YaNr.
Definition Ykp3(cost:work 64->N) :bool:=Ykp1 cost YaNu.
Lemma Ykp4 cost layout labs:Ykp3 cost=true ->YaNu=Some(layout,labs) ->snd(Ykow cost layout)=true.
Proof. exact(Ykp2 cost YaNu layout labs). Qed.
End QdOD.
Module QdOE.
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
Import LabPrice Qa1n.
Import Qa1q.
Import Qa1s QmJ QdOA.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Import QdOB QdOC QdOD Qa1t.
  Theorem Ykp5:Ykp3(Yqb Ykot) =true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YaNu.
  End QdOE.
Module QdOF.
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
  Theorem Ykp6(ev:labSem.state 64 config Ffi->targetSem.machine_result*labSem.state 64 config Ffi)p code2 labs tail res s2(s1:labSem.state 64 config Ffi)m r ad bytes len:clock s1<>0 ->asm_fetch s1=SOME(Asm(ShareMem m r ad)bytes len) -> (forall s',clock s' <clock s1 ->code s' =code s1 ->ev s' = (res,s2) ->YaNZ tail p code2 labs s' res(ffi s2)) -> (match share_mem_op m r ad s1 with|SOME(FFI_final outcome,s') => (Halt(FFI_outcome outcome),s') |SOME(FFI_return _ _,s') =>ev(set_io_fp_regs(shift_seq 1(io_fp_regs s')) (set_io_regs(shift_seq 1(io_regs s'))s')) |NONE=> (Error,s1)end) = (res,s2) ->res<>Error ->YaNZ(1+tail)p code2 labs s1 res(ffi s2).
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
assert(Hbytes_ms:bytes_in_memory(get_pc mc_conf.(target)ms1) (encode cfg(Inst(Mem m r(Addr r0 off)))) (get_byte mc_conf.(target)ms1)mc_conf.(prog_addresses)).
{ apply enc_with_nop_thm in He as[nn Hb]. rewrite Hb in Hbm. apply bytes_in_memory_APPEND in Hbm as[Hbm _].
rewrite Hpc1, (sr_prog_addresses R0).
apply(bytes_in_memory_eq_mem t1 mc_conf ms1). split; [|exact Hbm].
intros a0 Ha0. apply Hmem1,Ha0. }
  assert(Hstep:forall K,K<>0 ->targetSem.evaluate mc_conf(ffi s1)K ms1=targetSem.evaluate_body(fun mc ffi ms=>targetSem.evaluate mc ffi(K - 1)ms)mc_conf(ffi s1)ms1)by(intros K HK;rewrite targetSem.evaluate_eqn, (proj2(N.eqb_neq _ _)HK);reflexivity).
assert(HnotinD:get_pc mc_conf.(target)ms1 NOTIN mc_conf.(prog_addresses)DIFF set mc_conf.(ffi_entry_pcs))by(intros[_ H2];apply H2,IN_set,MEM_In,Hmemp).
rewrite share_mem_op_split,Hgm in Hev.
destruct name.
-   unfold share_mem_load,labSem.addr in Hev.
destruct(regs s1 r0)as[w0|]eqn:Er0; [|injection Hev as<- _;contradiction].
set(v:= (w0+off)%w)in*.
assert(Hv: (get_reg mc_conf.(target)ms1 r0+off)%w=v)by(unfold v;rewrite(Hgr _ Hokr0), (Hreg _ _ Er0);reflexivity).
destruct(if w2n nb=? 0 then _ else _)eqn:Econd; [|injection Hev as<- _;contradiction].
assert(Hcond: (if decide(nb=n2w 0)then w2n v MOD(dimindex 64 DIV 8) =0 else True) /\ v IN mc_conf.(shared_addresses)).
{ rewrite(D4:mc_conf.(shared_addresses) =shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct(decide(nb=n2w 0))as[E0|E0].
- rewrite(proj2(bool_decide_spec _)E0)in Econd.
apply Bool.andb_true_iff in Econd as[E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split;assumption.
- rewrite(bool_decide_false _ E0)in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3,Econd. }
rewrite Hnb1 in Hev.
destruct(call_FFI(ffi s1) (SharedMem MappedRead) [nb] (word_to_bytes v false))as[new_ffi new_bytes|outcome]eqn:Ecall.
+set(s1' :=set_clock(clock s1 - 1) (set_pc(pc s1+1) (set_regs((r=+Word(word_of_bytes false(n2w 0)new_bytes)) (regs s1)) (set_ffi new_ffi s1))))in Hev.
set(s1'' :=set_io_fp_regs(shift_seq 1(io_fp_regs s1')) (set_io_regs(shift_seq 1(io_regs s1'))s1'))in Hev.
set(ms3:=mc_conf.(ffi_interfer)0(index, (new_bytes,ms1))).
set(pc' := (p+n2w(pos_val(pc s1)0 code2+LENGTH bytes'))%w)in*.
set(t1'' :=asmSem.set_regs(fun n=>if decide(n=r)then word_of_bytes false(n2w 0)new_bytes else asmSem.regs t1 n) (asmSem.set_pc pc' t1)).
assert(Hvalid:is_valid_mapped_read(get_pc mc_conf.(target)ms1)nb(Addr r0 off)r pc' mc_conf.(target)ms1 mc_conf.(prog_addresses))by exact(memop_read_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)pc' Hgm Hbytes_ms).
assert(Htsr3:target_state_rel mc_conf.(target)t1'' ms3).
{ assert(Htsr0:target_state_rel mc_conf.(target) (asmSem.set_pc(EL index mc_conf.(ffi_entry_pcs))t1)ms1)by(rewrite Eidx,Hpc1, <- (sr_pc R0),set_pc_same;exact Htsr).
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
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_]; [exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_]; [exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;split; [exact(proj1 Hcond)|split; [exact(proj2 Hcond)|exact Hvalid]]].
rewrite Ecall. unfold apply_oracle.
unfold s1'',s1' in E. lst_cbn. replace(1+k'-1)with k' by lia. exact E.
+injection Hev as<- <-. exists 1,ms1. split; [lia|]. rewrite(Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_]; [exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_]; [exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn].
2:{ exfalso. apply Hn. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
exact(memop_read_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)_ Hgm Hbytes_ms). }
rewrite Ecall. reflexivity.
-   unfold share_mem_store,labSem.addr in Hev.
destruct(regs s1 r)as[wr|]eqn:Er; [|injection Hev as<- _;contradiction].
destruct(regs s1 r0)as[w0|]eqn:Er0; [|injection Hev as<- _;contradiction].
set(v:= (w0+off)%w)in*.
assert(Hv: (get_reg mc_conf.(target)ms1 r0+off)%w=v)by(unfold v;rewrite(Hgr _ Hokr0), (Hreg _ _ Er0);reflexivity).
assert(Hwr:get_reg mc_conf.(target)ms1 r=wr)by(rewrite(Hgr _ Hokr);exact(Hreg _ _ Er)).
destruct(if w2n nb=? 0 then _ else _)eqn:Econd; [|injection Hev as<- _;contradiction].
assert(Hcond: (if decide(nb=n2w 0)then w2n v MOD(dimindex 64 DIV 8) =0 else True) /\ v IN mc_conf.(shared_addresses)).
{ rewrite(D4:mc_conf.(shared_addresses) =shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct(decide(nb=n2w 0))as[E0|E0].
- rewrite(proj2(bool_decide_spec _)E0)in Econd.
apply Bool.andb_true_iff in Econd as[E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split;assumption.
- rewrite(bool_decide_false _ E0)in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3,Econd. }
rewrite Hnb1, (memop_store_bytes m nb wr(sr_good_dimindex R0)Hgm)in Hev.
set(wbytes:= (if decide(nb=n2w 0)then word_to_bytes wr false else word_to_bytes_aux(w2n nb)wr false) ++word_to_bytes v false)in Hev.
assert(Hvalid:forall pc0:word 64,is_valid_mapped_write(get_pc mc_conf.(target)ms1)nb(Addr r0 off)r pc0 mc_conf.(target)ms1 mc_conf.(prog_addresses))by(intros pc0;exact(memop_write_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)pc0 Hgm Hbytes_ms)).
destruct(call_FFI(ffi s1) (SharedMem MappedWrite) [nb]wbytes)as[new_ffi new_bytes|outcome]eqn:Ecall.
+set(s1' :=inc_pc(dec_clock(set_ffi new_ffi s1)))in Hev.
set(s1'' :=set_io_fp_regs(shift_seq 1(io_fp_regs s1')) (set_io_regs(shift_seq 1(io_regs s1'))s1'))in Hev.
set(ms3:=mc_conf.(ffi_interfer)0(index, (new_bytes,ms1))).
set(pc' := (p+n2w(pos_val(pc s1)0 code2+LENGTH bytes'))%w)in*.
set(t1'' :=asmSem.set_pc pc' t1).
assert(Ecall' :call_FFI(ffi s1) (SharedMem MappedWrite) [nb] ((let w:=get_reg mc_conf.(target)ms1 r in if decide(nb=n2w 0)then word_to_bytes w false else word_to_bytes_aux(w2n nb)w false) ++word_to_bytes(get_reg mc_conf.(target)ms1 r0+off)%w false) =FFI_return new_ffi new_bytes)by(cbv zeta;rewrite Hwr,Hv;exact Ecall).
assert(Htsr3:target_state_rel mc_conf.(target)t1'' ms3).
{ assert(Htsr0:target_state_rel mc_conf.(target) (asmSem.set_pc(EL index mc_conf.(ffi_entry_pcs))t1)ms1)by(rewrite Eidx,Hpc1, <- (sr_pc R0),set_pc_same;exact Htsr).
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
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_]; [exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_]; [exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;split; [exact(proj1 Hcond)|split; [exact(proj2 Hcond)|exact(Hvalid _)]]].
rewrite Hwr. cbv zeta in Ecall'. rewrite Hwr,Hv in Ecall'. rewrite Ecall'. unfold apply_oracle.
unfold s1'',s1' in E. lst_cbn. replace(1+k'-1)with k' by lia. exact E.
+injection Hev as<- <-. exists 1,ms1. split; [lia|]. rewrite(Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(halt_pc)))as[Eh|_]; [exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1=mc_conf.(ccache_pc)))as[Ecc|_]; [exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn].
2:{ exfalso. apply Hn. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|exact(Hvalid _)]. }
rewrite Hwr. unfold wbytes in Ecall. rewrite Ecall. reflexivity.
Qed.
  Theorem Ykp7 p code2 labs tail(s1:labSem.state 64 config Ffi)m r ad bytes len f l u res(s2:labSem.state 64 config Ffi) :clock s1<>0 ->asm_fetch s1=SOME(Asm(ShareMem m r ad)bytes len) ->share_mem_op m r ad s1=Some(FFI_return f l,u) ->res<>Error ->YaNZ tail p code2 labs(set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))res(ffi s2) ->YaNZ(1+tail)p code2 labs s1 res(ffi s2).
Proof.
intros nz F S ok rest.
set(v:=set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))in*.
apply(Ykp6(fun s'=>if classical_dec(s'=v)then(res,s2)else(Error,s'))_ _ _ _ _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. destruct(classical_dec(s'=v))as[->|_]; [exact rest|]. injection E as E _. congruence.
- rewrite S. fold v. destruct(classical_dec(v=v))as[_|n]; [reflexivity|contradiction n;reflexivity].
- exact ok.
Qed.
Theorem Ykp8 p code2 labs(s1:labSem.state 64 config Ffi)m r ad bytes len o u:clock s1<>0 ->asm_fetch s1=SOME(Asm(ShareMem m r ad)bytes len) ->share_mem_op m r ad s1=Some(FFI_final o,u) ->YaNZ 1 p code2 labs s1(Halt(FFI_outcome o)) (ffi u).
Proof.
intros nz F S. apply(Ykp6(fun s'=>(Error,s'))_ _ _ 0 _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. discriminate E.
- rewrite S. reflexivity.
- discriminate.
Qed.
End SharedPrice.
End QdOF.
Module QdOG.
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
Import LabPrice Qa1m Qa1n Qa1p.
Import Qa1q.
Import Qa1s QmJ QdOA QdOF QdOD.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Ltac lab_error H R:=injection H as<- _;exfalso;apply R;reflexivity.
Section Weighted.
Context {F:Type} (cost:work 64->N).
Implicit Types(s u:labSem.state 64 config F).
Lemma Ykp9 s x u:one_step s x u ->clock s<>0 ->labSem.evaluate s=labSem.evaluate(labSem.set_clock(clock s-1)u) /\ YJk cost s=cost x+YJk cost(labSem.set_clock(clock s-1)u).
Proof.
intros S nz. pose proof(YkoM cost _ _ _(clock s)S nz)as R.
replace(labSem.set_clock(clock s)s)with s in R by(destruct s;reflexivity). exact R.
Qed.
Lemma YkpA s line x:clock s<>0 ->asm_fetch s=Some line ->YkoB line=Some x ->cost x<=YJk cost s.
Proof.
intros nz Hf X. rewrite YkoG,Hf,(proj2(N.eqb_neq _ _)nz). unfold YkoC. rewrite X. lia.
Qed.
  Theorem YkpB p target_code labs source(covered:Ykou cost source target_code) :forall s res t,labSem.code s=source ->labSem.evaluate s=(res,t) ->res<>Error ->YaNZ(YJk cost s)p target_code labs s res(ffi t).
Proof.
intros s1. remember(clock s1)as n eqn:E. revert s1 E.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s1 E res t code_ok Hev Hres.
assert(recur:forall x u v,one_step s1 x u ->v=labSem.set_clock(clock s1-1)u ->clock s1<>0 ->labSem.code u=labSem.code s1 ->YaNV(need x(YaNW target_code(pc s1)))p target_code labs s1 v ->need x(YaNW target_code(pc s1))<=cost x ->YaNZ(YJk cost s1)p target_code labs s1 res(ffi t)).
{ intros x u v S ->nz C edge le. destruct(Ykp9 _ _ _ S nz)as[A B]. rewrite B.
eapply YaNf; [apply N.add_le_mono_r;exact le|]. eapply YaNa; [exact edge|].
eapply(IH(clock s1-1)); [lia|reflexivity|exact(eq_trans C code_ok)|rewrite<- A;exact Hev|exact Hres]. }
pose proof Hev as whole_run. rewrite labSem.evaluate_def in Hev.
destruct(N.eqb_spec(clock s1)0)as[Hc0|Hc].
{ injection Hev as<- <-. intros mc a ms Et Ho R. exists 0,ms. split; [lia|].
rewrite targetSem.evaluate_eqn;reflexivity. }
destruct(asm_fetch s1)as[line|]eqn:Hf; [|lab_error Hev Hres].
assert(B:exists x,YkoB line=Some x/\ need x(YaNW target_code(pc s1))<=cost x/\ installs x=false).
{ apply covered. rewrite<- code_ok. exact Hf. }
destruct B as(work_&B&le&static).
destruct line as[k1 k2 l|b bytes len|x w bytes len]; [discriminate B|injection B as<-|injection B as<-].
- destruct b as[i|r1 r2|m r ad].
+destruct i as[i|w0|cmp0 rr ri w0|w0|r|r w0];try(lab_error Hev Hres).
*cbv zeta in Hev. destruct(failed(asm_inst i s1))eqn:Efl; [lab_error Hev Hres|].
destruct(asm_inst_consts i s1)as[_[Ccode[Cclock _]]].
eapply recur; [exact(YkoP _ _ _ _ Hf Efl)| |exact Hc|exact Ccode| |exact le].
2:{ apply(YaNX _ _ _ _ _ _ _ Hc Hf ltac:(rewrite Efl;discriminate)). }
apply state_eq_intro;try reflexivity. lst_cbn. rewrite Cclock. reflexivity.
*destruct(regs s1 r)as[w1|n1 n2]eqn:Er; [lab_error Hev Hres|].
destruct(loc_to_pc n1 n2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YkoR _ _ _ _ _ _ _ Hf Er Ex)|reflexivity|exact Hc|reflexivity| |exact le].
pose proof(YaNY p target_code labs _ _ _ _ _ _ _ Hf Er Ex)as edge.
intros mc a ms Et Ho R. destruct(edge mc a ms Et Ho R)as(c1&a1&m1&small&rest).
exists c1,a1,m1. split; [cbn[need];lia|exact rest].
+destruct(regs s1 r1)as[w1|]eqn:Er1; [|lab_error Hev Hres].
destruct(regs s1 r2)as[w2|]eqn:Er2; [|lab_error Hev Hres].
destruct(wordSem.buffer_write(code_buffer s1)w1(w2w w2))as[cb|]eqn:Cb; [|lab_error Hev Hres].
eapply recur; [exact(YkoS _ _ _ _ _ _ _ _ Hf Er1 Er2 Cb)|reflexivity|exact Hc|reflexivity| |exact le].
exact(YaNe p target_code labs _ _ _ _ _ _ _ _ Hc Hf Er1 Er2 Cb).
+cbn[need]in le. destruct(share_mem_op m r ad s1)as[[[f l|o]u]|]eqn:Es; [| |lab_error Hev Hres].
*pose proof(Ykoa _ _ _ _ _ _ _ _ _ Hf Es)as S.
destruct(lab_filterProof.share_mem_op_return_frame _ _ _ _ _ _ _ Es)as(Cc&_&_&_&Ck&_).
destruct(Ykp9 _ _ _ S Hc)as[_ W]. rewrite W.
eapply YaNf; [apply N.add_le_mono_r;exact le|].
apply(Ykp7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es Hres).
set(v:=set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))in*.
replace(labSem.set_clock(clock s1-1)v)with v by(apply state_eq_intro;try reflexivity;exact Ck).
eapply(IH(clock v)); [change(clock v)with(clock u);lia|reflexivity|exact(eq_trans Cc code_ok)|exact Hev|exact Hres].
*injection Hev as<- <-. eapply YaNf; [|exact(Ykp8 _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es)].
eapply N.le_trans; [exact le|]. exact(YkpA _ _ _ Hc Hf eq_refl).
- destruct x as[[l1 l2]|cmp rr ri[l1 l2]|lab|r[l1 l2]|name| |].
+cbn[get_pc_value]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YkoT _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_Jump p target_code labs _ _ _ _ _ _ _ Hc Hf Ex).
+destruct(wordSem.word_cmp cmp(regs s1 rr) (labSem.reg_imm ri s1))as[[|]|]eqn:Ec; [| |lab_error Hev Hres].
*cbn[get_pc_value]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YkoU _ _ _ _ _ _ _ _ _ _ Hf Ec Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_JumpCmp_true p target_code labs _ _ _ _ _ _ _ _ _ _ Hc Hf Ec Ex).
*eapply recur; [exact(YkoV _ _ _ _ _ _ _ _ Hf Ec)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_JumpCmp_false p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ec).
+intros mc a ms Et Ho R. exfalso. exact(cc_Call _ _ _ _ _ Hf _ _ _ _ _ _ R).
+cbn[get_pc_value lab_to_loc]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex.
*eapply recur; [exact(YkoW _ _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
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
*destruct(Ykp9 _ _ _(YkoY _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp _ _(clock s1-1)Ecall)Hc)as[A W].
rewrite W. eapply YaNf; [apply N.add_le_mono_r;exact le|].
apply(YaNc _ _ _ _ res(ffi t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp).
rewrite Ecall. cbv zeta.
eapply(IH(clock s1-1)); [lia|reflexivity|exact code_ok|exact Hev|exact Hres].
*injection Hev as<- <-. eapply YaNf; [eapply N.le_trans; [|exact(YkpA _ _ _ Hc Hf eq_refl)];exact le|].
eapply YaNf; [|apply(YaNc _ _ _ 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp)]; [lia|rewrite Ecall;auto].
+discriminate static.
+destruct(regs s1(ptr_reg s1))as[v|]eqn:Ev; [|lab_error Hev Hres].
pose proof(YaNb p target_code labs s1 _ _ _ _ Hf Ev)as endprice.
destruct(bool_decide(v=n2w 0))eqn:zero;injection Hev as<- <-; (eapply YaNf; [|exact endprice];eapply N.le_trans; [exact le|exact(YkpA _ _ _ Hc Hf eq_refl)]).
Qed.
End Weighted.
  End QdOG.
Module QdOH.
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
Import QdOA.
  Section Transfer.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s t u:state a c ffi_t).
Ltac st_cbn:=cbn[regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert shift_seq fst snd filter_skip]in*.
Ltac split_hyp H:=match type of H with|context[match ?x with _=>_ end] =>lazymatch x with|context[match _ with _=>_ end] =>fail|filter_skip ?v=>is_var v;destruct v as[|[? ?] ?] |context[option_map _ ?y] =>let E:=fresh "E" in destruct y eqn:E|_=>let E:=fresh "E" in destruct x eqn:E end end.
Ltac norm_H H:=cbn beta iota zeta in H;st_cbn;rewrite ?asm_inst_set_compile, ?asm_inst_set_compile_oracle, ?asm_inst_set_pc, ?asm_inst_set_code, ?share_mem_op_set_compile, ?share_mem_op_set_compile_oracle, ?share_mem_op_set_pc, ?share_mem_op_set_code, ?loc_to_pc_filter in H;rewrite ?option_map_SOME, ?option_map_NONE in H;rewrite ?bd_some_none, ?bd_none_none in H;cbn beta iota zeta in H;st_cbn.
Ltac rw_eqs:=repeat(match goal with|E: ?x=_|- context[?x] =>progress rewrite E end;cbn beta iota zeta;st_cbn).
Ltac norm_goal:=cbn beta iota zeta;st_cbn;rewrite ?asm_inst_with_clock, ?asm_inst_set_pc, ?share_mem_op_set_clock, ?share_mem_op_set_pc;cbn beta iota zeta;st_cbn.
Ltac frames:=rewrite ?asm_inst_code, ?asm_inst_compile, ?asm_inst_compile_oracle, ?asm_inst_pc, ?asm_inst_clock in*;repeat match goal with|E:share_mem_op _ _ _ _=SOME(FFI_return _ _, ?s') |- _=>lazymatch goal with|_:code s' =_|- _=>fail|_=>destruct(share_mem_op_return_frame _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ?)end end;repeat match goal with|F: ?p ?v=_|- context[?p ?v] =>is_var v;lazymatch p with|code=>idtac|compile=>idtac|compile_oracle=>idtac|pc=>idtac|clock=>idtac|failed=>idtac end;progress rewrite F end.
Ltac field_tac S:=first[reflexivity|assumption|lia|apply adjust_pc_all_skips;exact S|eapply loc_to_pc_adjust_pc_append;eassumption|rewrite filter_skip_append;reflexivity|apply functional_extensionality;intros;reflexivity].
Ltac al_cbn:=cbn[regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert align_dm align_sdm]in*.
Ltac split_goal:=match goal with| |- context[match ?x with _=>_ end] =>lazymatch x with|context[match _ with _=>_ end] =>fail|_=>let E:=fresh "E" in destruct x eqn:E end end.
  Section Mapped.
Variable f:state a c ffi_t->state a c ffi_t.
Hypothesis keeps_clock:forall s,clock(f s)=clock s.
Hypothesis keeps_fetch:forall s,asm_fetch(f s)=asm_fetch s.
Hypothesis keeps_next:forall s,YS1(f s)=option_map f(YS1 s).
Lemma YkpC s:YJk cost(f s)=YJk cost s.
Proof.
remember(clock s)as n eqn:E. revert s E. induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s E.
rewrite(YkoG cost(f s)),(YkoG cost s),keeps_clock,keeps_fetch,keeps_next.
destruct(clock s=? 0); [reflexivity|]. destruct(asm_fetch s)as[l|]; [|reflexivity].
destruct(YS1 s)as[t|]eqn:S; [|reflexivity]. cbn[option_map].
apply YkoE in S as[nz C]. rewrite(IH(clock t)); [reflexivity|lia|reflexivity].
Qed.
End Mapped.
Lemma YkpD s:good_dimindex a ->YS1(align_dm s)=option_map align_dm(YS1 s).
Proof.
intros Hg. unfold YS1,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
repeat(split_goal;cbn beta iota zeta;al_cbn;rewrite ?(asm_inst_align_dm _ _ Hg), ?reg_imm_align_dm, ?share_mem_op_align_dm_eq, ?mem_load_byte_aux_INTER, ?write_bytearray_INTER;al_cbn).
all:cbn[option_map];try congruence;try reflexivity.
all:try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Lemma YkpE s:good_dimindex a ->YS1(align_sdm s)=option_map align_sdm(YS1 s).
Proof.
intros Hg. unfold YS1,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
repeat(split_goal;cbn beta iota zeta;al_cbn;rewrite ?asm_inst_align_sdm, ?reg_imm_align_sdm, ?(share_mem_op_align_sdm_eq _ _ _ _ Hg);al_cbn).
all:cbn[option_map];try congruence;try reflexivity.
all:try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Theorem YkpF s:good_dimindex a ->YJk cost(align_dm(align_sdm s))=YJk cost s.
Proof.
intros Hg. rewrite(YkpC align_dm); [apply(YkpC align_sdm)|..];try(intros;reflexivity).
- intro;apply YkpE;exact Hg.
- intro;apply YkpD;exact Hg.
Qed.
  Lemma YkpG s K:clock s<>0 ->K<>0 ->YS1(set_clock K s)=option_map(set_clock(K-1)) (YS1 s).
Proof.
intros nz Knz. unfold YS1,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
rewrite(proj2(N.eqb_neq _ _)nz), (proj2(N.eqb_neq _ _)Knz).
repeat(split_goal;cbn beta iota zeta;al_cbn;rewrite ?asm_inst_with_clock, ?reg_imm_with_clock, ?share_mem_op_set_clock in*;al_cbn).
all:cbn[option_map];try congruence;try reflexivity.
all:try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Lemma YkpH s r t k:evaluate s=(r,t) ->r<>TimeOut ->YJk cost(set_clock(clock s+k)s)=YJk cost s.
Proof.
remember(clock s)as n eqn:E. revert s E. induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s ->run ok.
destruct(N.eq_dec(clock s)0)as[z|nz].
{ rewrite evaluate_def,z in run. injection run as<- _. congruence. }
rewrite(YkoG cost(set_clock(clock s+k)s)),(YkoG cost s).
change(clock(set_clock(clock s+k)s))with(clock s+k). change(asm_fetch(set_clock(clock s+k)s))with(asm_fetch s).
rewrite(proj2(N.eqb_neq _ _)nz),(proj2(N.eqb_neq(clock s+k)0))by lia.
destruct(asm_fetch s)as[l|]; [|reflexivity]. rewrite YkpG by lia.
destruct(YS1 s)as[u|]eqn:S; [|reflexivity]. cbn[option_map].
destruct(YkoE _ _ S)as[_ C]. replace(clock s+k-1)with(clock u+k)by lia.
rewrite(IH(clock u)); [reflexivity|lia|reflexivity|rewrite<- (YkoD _ _ S);exact run|exact ok].
Qed.
  Lemma YkpI:forall k s K,all_skips(pc s) (code s)k ->failed s=false ->YJk cost(set_clock K(set_pc(pc s+k)s))<=YJk cost(set_clock(K+k)s).
Proof.
intros k;induction k as[|k IH]using N.peano_ind;intros s K S ok.
{ rewrite !N.add_0_r. destruct s;apply N.le_refl. }
destruct S as[A B]. destruct(B 0 ltac:(lia))as(x&y&F0). rewrite N.add_0_r in F0.
destruct(YkoM cost s _ _(K+N.succ k) (YkoQ s x y F0 ok)ltac:(lia))as[_ W]. rewrite W.
replace(K+N.succ k-1)with(K+k)by lia.
specialize(IH(inc_pc s)K). change(pc(inc_pc s))with(pc s+1)in IH. change(code(inc_pc s))with(code s)in IH.
replace(pc s+N.succ k)with(pc s+1+k)by lia.
change(set_clock K(set_pc(pc s+1+k)s))with(set_clock K(set_pc(pc s+1+k) (inc_pc s))).
eapply N.le_trans; [apply IH; [split|exact ok]|lia].
- intros x' y'. replace(pc s+1+k)with(pc s+N.succ k)by lia. apply A.
- intros i Hi. replace(pc s+1+i)with(pc s+(i+1))by lia. apply B. lia.
Qed.
Ltac next_goal Ec:=unfold YS1,evaluate_body;st_cbn;rewrite Ec;unfold asm_fetch,get_pc_value,get_ret_Loc,reg_imm;st_cbn;repeat(norm_goal;rw_eqs;norm_goal;rewrite ?bd_some_none, ?bd_none_none;cbn beta iota zeta);reflexivity.
Lemma YkpJ s1 t1 s2 kk:state_rel s1 t1 ->all_skips(pc t1) (code t1)kk ->asm_fetch_aux(pc t1+kk) (code t1)=asm_fetch_aux(adjust_pc(pc t1) (code t1)) (filter_skip(code t1)) ->YS1 s1=Some s2 ->exists t2,YS1(set_pc(pc t1+kk)t1)=Some t2/\ state_rel s2 t2.
Proof.
intros((s1c& -> &Hc) &Hf)S E0 H. apply not_true_is_false in Hf.
unfold YS1,evaluate_body in H. st_cbn.
destruct(clock t1=? 0)eqn:Ec; [discriminate H|].
unfold asm_fetch,get_pc_value,get_ret_Loc,reg_imm in H. st_cbn.
rewrite<- E0 in H. clear E0.
rewrite<- (get_lab_after_adjust _ _ _ S)in H.
repeat(split_hyp H;norm_H H).
all:try discriminate H.
all:injection H as<-;eexists;split; [next_goal Ec|];split; [exists s1c;split; [apply state_eq_intro;st_cbn;frames;field_tac S|st_cbn;frames;first[exact Hc|reflexivity]] |st_cbn;frames;congruence].
Qed.
Lemma YkpK:forall n s1 t1,clock s1=n ->state_rel s1 t1 ->exists k,YJk cost s1<=YJk cost(set_clock(clock t1+k)t1).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s1 t1 E R.
pose proof R as R0. destruct R0 as((s1c&Es&Hc) &Hf). apply not_true_is_false in Hf.
assert(same:clock s1=clock t1)by(rewrite Es;reflexivity).
destruct(asm_fetch_aux_eq(pc t1) (code t1))as(kk&E0&S).
assert(fetch:asm_fetch s1=asm_fetch(set_pc(pc t1+kk)t1))by(rewrite Es;symmetry;exact E0).
destruct(N.eq_dec(clock t1)0)as[z|nz].
{ exists 0. rewrite YkoG,same,z. apply N.le_0_l. }
rewrite YkoG,same,(proj2(N.eqb_neq _ _)nz),fetch.
destruct(asm_fetch(set_pc(pc t1+kk)t1))as[l|]eqn:F; [|exists 0;apply N.le_0_l].
destruct(YS1 s1)as[s2|]eqn:N1.
- destruct(YkpJ _ _ _ _ R S E0 N1)as(t2&N2&R2).
destruct(YkoE _ _ N1)as[_ C1]. destruct(YkoE _ _ N2)as[_ C2].
change(clock(set_pc(pc t1+kk)t1))with(clock t1)in C2.
destruct(IH(clock s2)ltac:(lia)s2 t2 eq_refl R2)as(k&le).
exists(k+kk). rewrite N.add_assoc. eapply N.le_trans; [|apply(YkpI kk t1(clock t1+k)S Hf)].
pose proof(YkpG(set_pc(pc t1+kk)t1) (clock t1+k)nz ltac:(lia))as N3.
rewrite N2 in N3. cbn[option_map]in N3.
rewrite(YkoH cost(set_clock(clock t1+k) (set_pc(pc t1+kk)t1))_ l F N3).
replace(clock t1+k-1)with(clock t2+k)by lia. lia.
- exists kk. eapply N.le_trans; [|apply(YkpI kk t1(clock t1)S Hf)].
rewrite(YkoG cost(set_clock(clock t1) (set_pc(pc t1+kk)t1))).
change(clock(set_clock(clock t1) (set_pc(pc t1+kk)t1)))with(clock t1).
change(asm_fetch(set_clock(clock t1) (set_pc(pc t1+kk)t1)))with(asm_fetch(set_pc(pc t1+kk)t1)).
rewrite F,(proj2(N.eqb_neq _ _)nz). lia.
Qed.
  Theorem YkpL filtered original fuel r u:state_rel filtered original ->evaluate(set_clock fuel original)=(r,u) ->r<>TimeOut ->YJk cost(set_clock fuel filtered)<=YJk cost(set_clock fuel original).
Proof.
intros R run ok.
assert(R' :state_rel(set_clock fuel filtered) (set_clock fuel original)).
{ destruct R as[(cc& -> &comp)fine]. split; [exists cc;split; [reflexivity|exact comp]|exact fine]. }
destruct(YkpK _ _ _ eq_refl R')as(k&le).
rewrite(YkpH _ _ _ k run ok)in le. exact le.
Qed.
End Transfer.
End QdOH.
Module QdOI.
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
  Import Qa3z Qa40 QdOA QdOH.
Section Entry.
Context {a:N} {B C Ffi:Type}.
Theorem weighted_aligned_entry(cost:work a->N) :forall(mc_conf:machine_config a B C) (code:list(sec a)) (coracle:N ->config*list(sec a)) (c c' :config) (asm_conf:asm_config a)bytes(ms:B)cbspace(t:asm_state a)m dm sdm i(ffi:ffi_state Ffi),mc_conf_ok mc_conf/\ (no_share_mem_inst code ->compiler_oracle_ok coracle c'.(labels) (LENGTH bytes)asm_conf mc_conf.(ffi_names)) /\ good_code(asmProps.config mc_conf.(target)) (@LN(spt N))code/\ asm_conf=asmProps.config mc_conf.(target) /\ c.(labels) =LN/\ c.(pos) =0/\ lab_to_target.compile asm_conf c code=SOME(bytes,c') /\ c'.(lab_to_target.ffi_names) =SOME mc_conf.(ffi_names) /\ good_init_state mc_conf ms bytes cbspace t m dm sdm/\ MAP(fun rec=>w2n(get_pc mc_conf.(target)ms) +entry_pc rec)c'.(shmem_extra) =DROP i(MAP w2n mc_conf.(ffi_entry_pcs)) /\ mc_conf.(mmio_info) =ZIP(GENLIST(fun index=>index+i) (LENGTH c'.(shmem_extra)),MAP(fun rec=> (nbytes rec, (Addr(addr_reg rec) (n2w(addr_off rec)), (reg rec, (n2w(exit_pc rec) +get_pc mc_conf.(target)ms)%w))))c'.(shmem_extra)) /\ no_install_or_no_share_mem code mc_conf.(ffi_names) /\ mmio_pcs_min_index mc_conf.(ffi_names) =SOME i/\ cbspace+LENGTH bytes+ffi_offset* (i+3) <dimword a/\ (forall ffis,c.(lab_to_target.ffi_names) =SOME ffis ->EVERY(fun x=> ⌜exists s,x=ExtCall s⌝)ffis) ->forall ticks out u,let original:=make_init mc_conf ffi t m dm sdm ms code(lab_to_target.compile asm_conf) (get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace coracle in labSem.evaluate(labSem.set_clock ticks(align_dm(align_sdm original)))=(Halt out,u) ->exists layout labs,remove_labels(init_clock c)asm_conf 0 LN(TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\ let filtered:=make_init mc_conf ffi t m dm sdm ms(filter_skip code) (compile_lab asm_conf) (get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle)in state_rel(mc_conf,(layout,(labs,get_pc mc_conf.(target)ms)))filtered t ms/\ oracle_tie mc_conf ms filtered/\ exists v,labSem.evaluate(labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u/\ YJk cost(labSem.set_clock ticks filtered)<=YJk cost(labSem.set_clock ticks(align_dm(align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre ticks out u orig run.
destruct(YakW mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)as(layout&labs&check&machine&tie).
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
destruct(YakY _ _ _ _ _ Rel E)as(w&halt&trace). exists w. split;[exact halt|]. split;[exact trace|].
change(labSem.set_clock ticks(align_dm(align_sdm orig)))with(align_dm(align_sdm(labSem.set_clock ticks orig))).
rewrite(YkpF cost(labSem.set_clock ticks orig)dim).
exact(YkpL cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.
End Entry.
End QdOI.
Module QdOJ.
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
Import Qa1t.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.
Import Qa41 Qa42 QmJ.
Import LabPrice Qa1q Qa1s Qa44.
Local Opaque YSQ Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QdO6 QdOA QdOD QdOG QdOI.
  Theorem weighted_run_halts cost input ms ticks out u:Ykp3 cost=true ->target_state_rel riscvTarget bootstrapEndpoint ms ->labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->Yko4 input ms(YJk cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast&mem&ptr&dm&sdm&Hp&Hgis&Hshared&A2&A4&Ab&le&room&disj&B0&B1&B2&B3&B4&bits&names&meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok&mmio&size).
destruct Yake as(_&F&Sh).
assert(pos:lab_to_target.pos YSQ=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaNs(filter_skip Sections.sections)nativeCode YSQ Yakf)as P.
change(lab_to_target.pos YaNs)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YSQ,[])) (labels YSQ) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YSQ,[]))YaNs YSQ ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];split;[intros;exact oracle|];split;[exact Yakc|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact Yakf|];split;[exact F|];split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];split;[rewrite Sh;exact mmio|];split;[right;exact Yakd|];split;[exact baseline_mmio_min_index|];split;[exact size|];intros ffis Eq;discriminate Eq)ticks out u run)as(layout&labs&check&machine&tie&v&halt&trace&light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _=>set(st:=s)in*;set(p:=pc)in*;set(aa:=a)in*end.
pose proof(Ykp0 cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine)) (Ykp4 cost layout labs checked check))as covered.
destruct(YkpB cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt ltac:(discriminate)mc aa ms eq_refl(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps&ms' &B&done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End QdOJ.
Module QdOK.
Import ZArith NArith List Bool Lia.
Import Base.
Import words.
Import alist sptree.
Import stackLang.
Import QdNl QdNm QdNo QdOB.
Import ListNotations.
Open Scope Z_scope.
  Definition YkpM {a} (W:kinds a)R T(F:option price) (p:prog a) :=match F,p with|Some F,Seq _ y=>below(wcost W R T y) (Some F) |_,_=>true end.
Definition YkpN {a} (W:kinds a)R T(f:N*prog a) :bool:=let '(i,p) :=f in(below(wcost W R T p) (whole T i) &&YknM(whole T i) (any T) &&YkpM W R T(raw T i)p)%bool.
Definition YkpO {a} (W:kinds a)R(d:table_data) (ds:list(N*prog a)) :bool:=let T:=YknL d in List.forallb(YkpN W R T)ds.
Lemma YkpP {a} (W:kinds a)R T i p:YkpN W R T(i,p)=true ->wcovers W R T i p.
Proof.
cbn[YkpN];rewrite !andb_true_iff;intros((A&B) &C).
apply YknO in A as(D&P&ED&EP&le). split.
- exists D,P;repeat(split; [assumption|]). intros G EG.
rewrite EP,EG in B;exact(YknJ _ _ B).
- intros x y F ->EF;rewrite EF in C;cbn[YkpM]in C.
apply YknO in C as(K&F' &EK& [= <-] &le');exists K;auto.
Qed.
Theorem YkpQ {a} (W:kinds a)R d ds:YkpO W R d ds=true ->forall i p,lookup i(fromAList ds)=Some p ->wcovers W R(YknL d)i p.
Proof.
intros H i p E;rewrite sptree.lookup_fromAList in E;apply ALOOKUP_In in E.
apply YkpP. exact(proj1(List.forallb_forall _ _)H _ E).
Qed.
      Section Tests.
Let W:kinds 64:=mk_kinds(fun i=>match i with asm.Skip=>3|_=>10 end)%N 5 7(fun _=>11%N)2 4 6 20 9.
Let f0:prog 64:=Seq(stackLang.LocValue 1 2 3) (Return 0).
Let f1:prog 64:=Seq Tick(Call(Some(Skip,(0,(1,1)))) (inl 0)None)%N.
Let f2:prog 64:=Seq f1(RawCall 0)%N.
Let f3:prog 64:=Call None(inr 5)%N None.
Let f4:prog 64:=Seq(stackLang.Inst(asm.Const 1(n2w 0))) (Seq(Loop(If asm.Equal 1(asm.Reg 2) (stackLang.Break 0)Tick)) (Return 0)).
Let ds:= [(0,f0);(1,Seq f1(Return 0));(2,f2);(3,f3);(4,f4)]%N.
Let ret z:=body(Some z)None None.
Let tab z0 r0 z1 z2 z3 z4 A:=mk_data[(0%N,ret z0,r0);(1%N,ret z1,None);(2%N,ret z2,None); (3%N,ret z3,None);(4%N,ret z4,None)]A.
Let ok z0 r0 z1 z2 z3 z4 A:=YkpO W 20(tab z0 r0 z1 z2 z3 z4 A)ds.
    Example rounds:let T:=YknL(mk_data[]None)in let p:prog 64:=Loop(stackLang.Continue 0)in wcost W 1 T p=None/\ wcost W 2 T p=Some nothing.
Proof. vm_compute;split;reflexivity. Qed.
End Tests.
End QdOK.
Module QdOL.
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
Import Qa3i QdNl QdOA.
Section WeightedLeaves.
Context {a:N} {c ffi_t:Type} (cost:work a->N) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Lemma weigh_Skip s:wcredited cost R(Ykn0 0) (Skip,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as<- <-.
exists 0%Z,0,t1. split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|]. cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL; [apply YkoJ|].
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
+eapply Ykoc; [eassumption|exact Reg].
+sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
-   exists(labSem.set_clock(labSem.clock t1+1)t1). split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|].
cbn[wpost halt_view]. split; [|sr_destruct Hs;lab_cbn;stk_fields;exact Hffi].
match goal with F:asm_fetch_aux _ _=Some(LabAsm labLang.Halt _ _ _) |- _=>rename F into Hf end.
exact(Ykod cost t1 _ _ _ _ _ Hf Reg).
Qed.
Lemma weigh_Inst i s:wcredited cost R(Ykn0(Z.of_N(cost(inl(Asmi(asm.Inst i)))))) (stackLang.Inst i,s).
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
- apply paid_step; [eapply YkoP; [eassumption|exact Hf]|cbn;rewrite Ick;lia].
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
Lemma weigh_Tick s:wcredited cost R(Ykn0(Z.of_N(cost(inl(Asmi(asm.Inst asm.Skip))))-R)) (Tick,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc. pose proof(sr_failed _ _ Hs)as Hf.
destruct(clock s=? 0)eqn:Ec;injection He as<- <-; [congruence|].
apply N.eqb_neq in Ec.
eexists _,(cost(inl(Asmi(asm.Inst asm.Skip)))),(inc_pc(labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent;cbn[snd dec_clock set_clock clock];replace(Z.of_N(clock s)-Z.of_N(clock s-1))%Z with 1%Z by lia;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- exact(YkoO cost t1 _(inc_pc t1) (YkoQ t1 _ _ ltac:(eassumption)Hf)eq_refl).
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),state_rel_dec_clock,Hs.
Qed.
End WeightedLeaves.
End QdOL.
Module QdOM.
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
Import Qa3i QdNl QdNm QdNp QdOA QdOL QdOB QdNq.
Import ZArith.
Open Scope N_scope.
Section WeightedBlocks.
Context {a:N} {c ffi_t:Type} (cost:work a->N) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac weigh_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
  Lemma YkpR(s:stackSem.state a c ffi_t) (t1:labSem.state a c ffi_t)r lines n0 cs bs L1 L2 x:state_rel s t1 ->OPTION_MAP(fun w=>result_view w n0 cs bs)r=SOME(Vloc L1 L2) ->halt_view r=NONE -> (forall p,loc_to_pc L1 L2(labSem.code t1)=Some p ->one_step t1 x(upd_pc p t1)) ->exists t2,wpost cost r s t1 t2(cost x)lines n0 cs bs.
Proof.
intros Hs Hv Hh Hstep. unfold wpost. rewrite Hh,Hv.
destruct(loc_to_pc L1 L2(labSem.code t1))as[p|]eqn:El.
- exists(upd_pc p t1). post_split;try reflexivity;try apply isPREFIX_REFL.
+exact(paid_step cost _ _ _(Hstep p eq_refl) (N.le_add_r(labSem.clock t1)1)).
+split; [intros n1 Hn1;exact(sr_code_loc _ _ _ Hs Hn1)|].
intros w Hw. cbn[upd_pc set_pc labSem.code pc]in Hw|- *. rewrite El in Hw. injection Hw as<-.
split; [reflexivity|apply state_rel_with_pc,Hs].
- exists t1. post_split;try reflexivity;try apply isPREFIX_REFL.
+exact(YkoK cost _ _ _ _(N.le_0_l _) (YkoJ cost t1)).
+split; [intros n1 Hn1;exact(sr_code_loc _ _ _ Hs Hn1)|]. intros w Hw. rewrite El in Hw. discriminate.
Qed.
Ltac same_clock:=unfold spent;cbn[snd clock set_var set_regs set_code_buffer set_ffi set_memory];rewrite ?Z.sub_diag, ?Z.mul_0_r;lia.
Lemma weigh_Return n0 s:wcredited cost R(Ykn5(Z.of_N(cost(inl(Asmi(JumpReg n0)))))) (Return n0,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var n0 s)as[[w|l1 l2]|]eqn:Ev;injection He as<- <-;try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Er.
destruct(YkpR s t1(Some(Result(Loc l1 l2))) (append(FST(flatten t(Return n0)n l cs bs)))n cs bs l1 l2 _ Hs eq_refl eq_refl(fun p=>YkoR t1 n0 _ _ l1 l2 p ltac:(eassumption)Er))as[t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Raise n0 s:wcredited cost R(Ykn6(Z.of_N(cost(inl(Asmi(JumpReg n0)))))) (Raise n0,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var n0 s)as[[w|l1 l2]|]eqn:Ev;injection He as<- <-;try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Er.
destruct(YkpR s t1(Some(Exception(Loc l1 l2))) (append(FST(flatten t(Raise n0)n l cs bs)))n cs bs l1 l2 _ Hs eq_refl eq_refl(fun p=>YkoR t1 n0 _ _ l1 l2 p ltac:(eassumption)Er))as[t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
  Lemma weigh_Break j k s: (forall lb,cost(inr(Jump lb))=j) ->wcredited cost R(Ykn9 k(Z.of_N j)) (stackLang.Break k,s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as<- <-.
fl_norm Hci. ci_split.
destruct(YkpR s t1(Some(stackSem.Break k)) (append(FST(flatten t(stackLang.Break k)n l cs bs)))n cs bs n(find_lab k bs)_ Hs eq_refl eq_refl(fun p=>YkoT t1 n(find_lab k bs)_ _ _ p ltac:(eassumption)))as[t2 Hp].
rewrite all in Hp. exists(Z.of_N j),j,t2. split; [apply YknQ|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Continue k s:wcredited cost R(YknA k 0) (stackLang.Continue k,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as<- <-.
fl_norm Hci. exists 0%Z,0,t1. split; [apply YknQ|]. split; [same_clock|].
cbn[wpost halt_view OPTION_MAP result_view]. post_split;try reflexivity;try apply isPREFIX_REFL; [apply YkoJ|].
split; [exact Hs|exact Hci].
Qed.
Lemma weigh_LocValue v r0 l1 l2 s: (forall r lb,cost(inr(labLang.LocValue r lb))=v) ->wcredited cost R(Ykn0(Z.of_N v)) (stackLang.LocValue r0 l1 l2,s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(classical_dec _)as[Hlc|];injection He as<- <-; [|congruence].
fl_norm Hci. ci_split. destruct(loc_check_IMP_loc_to_pc s t1 l1 l2(conj Hlc Hs))as[q Hv].
exists(Z.of_N v),v,(inc_pc(upd_reg r0(Loc l1 l2)t1)). split; [reflexivity|]. split; [same_clock|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- rewrite<- (all r0(Lab l1 l2)). apply paid_step; [eapply YkoW;eassumption|cbn;lia].
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),set_var_upd_reg,Hs.
Qed.
Lemma weigh_CodeBufferWrite r1 r2 s:wcredited cost R(Ykn0(Z.of_N(cost(inl(Cbw r1 r2))))) (CodeBufferWrite r1 r2,s).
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
+apply paid_step; [exact(YkoS t1 r1 r2 _ _ w1 w2 cb ltac:(eassumption)R1 R2 Eb')|cbn;lia].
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
+rewrite<- (all r0(Addr ad w)). eapply Ykob; [eassumption|exact Hsh].
+rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as(f&l' &t' &Hsh&Hsr&Hpc&Hcd&Hck&R1&R2&R3&R4&R5).
assert(Hc2:labSem.clock t'=clock s2)by exact(sr_clock _ _ Hsr).
exists(Z.of_N h-R)%Z,h,(set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')).
split; [reflexivity|]. split; [unfold spent;cbn[snd];replace(Z.of_N(clock s)-Z.of_N(clock s2))%Z with 1%Z by lia;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try assumption.
+rewrite<- (all r0(Addr ad w)). apply paid_step; [eapply Ykoa; [eassumption|exact Hsh]|].
change(labSem.clock t1<=labSem.clock t'+1). lia.
+cbn. rewrite Hcd. apply isPREFIX_REFL.
+split; [|exact Hsr]. cbn[pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.
  Lemma weigh_FFI lv idx ptr len ptr2 len2 ret s: (forall r lb,cost(inr(labLang.LocValue r lb))=lv) ->let e:=Z.of_N(lv+cost(inr(CallFFI idx)))in wcredited cost R(mk_price(Some e)None None(Some e) [] []) (FFI idx ptr len ptr2 len2 ret,s).
Proof.
intros all e. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
cbn[call_args]in Hca. repeat(apply Bool.andb_true_iff in Hca as[Hca ?]).
repeat match goal with H:bool_decide(_=_) =true|- _=>apply bool_decide_spec in H;subst end.
pose proof Hs as Hs'. sr_destruct Hs'.
destruct(FLOOKUP(regs s) (len_reg t1))as[[w|]|]eqn:E1;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s) (ptr_reg t1))as[[w2|]|]eqn:E2;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s) (len2_reg t1))as[[w3|]|]eqn:E3;try(injection He as<- <-;congruence).
destruct(FLOOKUP(regs s) (ptr2_reg t1))as[[w4|]|]eqn:E4;try(injection He as<- <-;congruence).
destruct(read_bytearray w2(w2n w) (mem_load_byte_aux(memory s) (mdomain s) (be s)))as[bytes|]eqn:B1; [|injection He as<- <-;congruence].
destruct(read_bytearray w4(w2n w3) (mem_load_byte_aux(memory s) (mdomain s) (be s)))as[bytes2|]eqn:B2; [|injection He as<- <-;congruence].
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
{ rewrite<- (all(link_reg t1) (Lab n l)). apply paid_step; [eapply YkoW;eassumption|cbn;lia]. }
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
- set(t2:=labSem.mk_state(fun a0=>targetSem.get_reg_value(io_regs t1 0(ExtCall idx)a0) (labSem.regs ta a0)Word) (fun n=>io_fp_regs t1 0 n) (write_bytearray w4 new_bytes(memory s) (mdomain s) (be s)) (mdomain s) (shared_mem_domain t1) (pc t1+1+1) (be s)new_ffi(shift_seq 1(io_regs t1)) (cc_regs t1) (shift_seq 1(io_fp_regs t1)) (cc_fp_regs t1) (labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1) (labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1)).
assert(same:YkoX ta idx new_ffi new_bytes w4(pc t1+1+1) (labSem.clock t1)=t2).
{ unfold YkoX. change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1).
change(labSem.be ta)with(labSem.be t1). rewrite Hmem,Hmd,Hbe. reflexivity. }
exists e,(lv+cost(inr(CallFFI idx))),t2. split; [reflexivity|]. split; [subst e;same_clock|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+apply(paid_trans cost _ _ _ _ _ first). rewrite<- same.
apply paid_step; [|change(labSem.clock t1<=labSem.clock t1+1);lia].
exact(YkoY ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll new_ffi new_bytes _ Ecf).
+split; [cbn;lia|].
subst t2. unfold state_rel. lab_cbn. stk_fields.
refine(conj _(conj _(conj eq_refl(conj eq_refl(conj Hsmd(conj eq_refl(conj eq_refl(conj Hclk(conj Hcode(conj Hdom(conj Hsok(conj Hfail(conj Hl1(conj Hl2(conj Hl3(conj Hl4(conj Hlsr(conj _(conj Hcc(conj Hal(conj Hsal(conj Hcb(conj Hcomp(conj Hco(conj Hcos(conj Hus(conj Hust(conj Hua Hgd)))))))))))))))))))))))))))).
*intros k v Hk. rewrite FLOOKUP_DRESTRICT in Hk. destruct(classical_dec _)as[Hin|]; [|discriminate].
rewrite(Hio k(ExtCall idx)0 Hin). cbn[targetSem.get_reg_value].
rewrite Rta by(intros ->;exact(Hlsr Hin)). exact(Hregs k v Hk).
*intros k v Hk. discriminate Hk.
*intros k i n0 Hk. unfold shift_seq. exact(Hio k i(n0+1)Hk).
- eexists e,(lv+cost(inr(CallFFI idx))),_. split; [reflexivity|]. split; [subst e;same_clock|]. cbn[wpost halt_view]. split.
+eapply(YkoL cost); [exact first|].
exact(YkoZ cost ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll outcome Ecf).
+exact Hffi.
Qed.
End WeightedBlocks.
Theorem YkpS {a c ffi_t} (W:kinds a)R T p P(s:stackSem.state a c ffi_t) : (0<=R)%Z ->leaf p=true ->wcost W R T p=Some P ->wcredited(Yqb W)R P(p,s).
Proof.
intros pos L E. destruct p;cbn[leaf]in L;try discriminate L;cbn[wcost]in E;injection E as<-.
all:first[exact(weigh_Skip(Yqb W)R s)|exact(weigh_Inst(Yqb W)R _ s)|exact(weigh_Tick(Yqb W)R s) |exact(weigh_Halt(Yqb W)R _ s)|exact(weigh_Return(Yqb W)R _ s)|exact(weigh_Raise(Yqb W)R _ s) |exact(weigh_Continue(Yqb W)R _ s)|exact(weigh_CodeBufferWrite(Yqb W)R _ _ s) |exact(weigh_Break(Yqb W)R(k_jump W)_ s(fun _=>eq_refl)) |exact(weigh_LocValue(Yqb W)R(k_loc W)_ _ _ s(fun _ _=>eq_refl)) |exact(weigh_ShMemOp(Yqb W)R _(k_share W _)_ _ s pos(fun _ _=>eq_refl)) |exact(weigh_FFI(Yqb W)R(k_loc W)_ _ _ _ _ _ s(fun _ _=>eq_refl))].
Qed.
End QdOM.
Module QdON.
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
Import Qa3i QdNl QdNm QdNp QdOA QdOL QdOB.
Import ZArith.
Open Scope N_scope.
Section WeightedSequence.
Context {a:N} {c ffi_t:Type} (W:kinds a) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Theorem YkpT P Q c1 c2 s:wcredited(Yqb W)R P(c1,s) -> (forall u,evaluate(c1,s)=(None,u) ->wcredited(Yqb W)R Q(c2,u)) ->wcredited(Yqb W)R(pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He.
destruct(evaluate(c1,s))as[res1 s1]eqn:E1.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[flatten]in Hci.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
assert(Hci1:code_installed(pc t1) (append xs) (labSem.code t1) /\ code_installed(pc t1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\ LENGTH(FILTER(negb ∘ is_Label) (append(FST(if t then(Append(Append xs(List[Label n 1 0]))ys, (nr1||nr2,m2))else(Append xs ys, (nr1||nr2,m2)))))) =LENGTH(FILTER(negb ∘ is_Label) (append xs)) +LENGTH(FILTER(negb ∘ is_Label) (append ys))).
{ destruct t;cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;apply code_installed_append_imp in Hci as[Hx Hy]; (split; [exact Hx|]); [cbn[code_installed is_Label]in Hy;destruct Hy as[_ Hy]|]; (split; [exact Hy|]);rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|];reflexivity. }
destruct Hci1 as(Hx&Hy&Hlen).
destruct res1 as[x|].
- injection He as<- <-.
destruct(first false(SOME x)s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)as(b1&ck&t2&price1&B&Hp).
destruct(YknV P Q x b1 price1)as(d&price&le).
exists d,ck,t2. split; [exact price|]. split; [cbn[snd]in B;lia|]. cbn[fst snd]in Hp. rewrite F1 in Hp. eapply Ykog; [discriminate|exact Hp].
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
destruct(YknW P Q r b1 b2 price1 price2)as(d&price&le).
exists d, (ck+ck'),t3. split; [exact price|]. split; [cbn[snd]in B,B2;unfold spent in*;lia|]. eapply Ykof; [exact Hp1|exact Hp2|]. cbn[fst flatten]. rewrite F1,F2. exact Hlen.
Qed.
End WeightedSequence.
End QdON.
Module QdOO.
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
Import Qa3i QdNl QdNm QdNp QdOA QdOL QdOB.
Import ZArith.
Open Scope N_scope.
Lemma YkpU {a} (W:kinds a) (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge P r=Some b ->exists d,charge(Ykol W x y P Q)r=Some d/\ (Z.of_N(k_cmp W)+b<=d)%Z.
Proof. intros S E. unfold Ykol. rewrite S. apply YknR. rewrite charge_pshift,E. reflexivity. Qed.
Lemma YkpV {a} (W:kinds a) (x y:prog a)P Q(r:option(result a))b: (is_Skip x&&is_Skip y)%bool=false ->charge Q r=Some b ->exists d,charge(Ykol W x y P Q)r=Some d/\ (Z.of_N(k_cmp W)+b<=d)%Z/\ ((is_Skip x||is_Skip y||noret x||noret y)%bool=false ->r=None -> (Z.of_N(k_cmp W)+Z.of_N(k_jump W)+b<=d)%Z).
Proof.
intros S E. unfold Ykol,ofw. rewrite S.
destruct(is_Skip x||is_Skip y||noret x||noret y)%bool.
- destruct(YknS(pshift(Z.of_N(k_cmp W))P) (pshift(Z.of_N(k_cmp W))Q)r(Z.of_N(k_cmp W)+b))as(d&D&le); [rewrite charge_pshift,E;reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct(YknS(pshift(Z.of_N(k_cmp W))P) (pshift(Z.of_N(k_cmp W)) (YknB(Z.of_N(k_jump W))Q))r(Z.of_N(k_cmp W)+match r with None=>Z.of_N(k_jump W)+b|Some _=>b end))as(d&D&le); [rewrite charge_pshift,(YknU _ _ _ _ E);reflexivity|].
exists d. split; [exact D|]. split; [destruct r;lia|intros _ ->;lia].
Qed.
Section WeightedConditional.
Context {a:N} {c ffi_t:Type} (W:kinds a) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Lemma YkpW(t1:labSem.state a c ffi_t)cmp r1 ri L1 L2 w b l0 p:asm_fetch t1=SOME(LabAsm(JumpCmp cmp r1 ri(Lab L1 L2))w b l0) ->wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME true ->loc_to_pc L1 L2(labSem.code t1) =SOME p ->paid(Yqb W)t1(upd_pc p t1) (k_cmp W).
Proof.
intros F C L. exact(paid_step(Yqb W)_ _ _(YkoU _ _ _ _ _ _ _ _ _ _ F C L) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma YkpX(t1:labSem.state a c ffi_t)cmp r1 ri lb w b l0:asm_fetch t1=SOME(LabAsm(JumpCmp cmp r1 ri lb)w b l0) ->wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) =SOME false ->paid(Yqb W)t1(upd_pc(pc t1+1)t1) (k_cmp W).
Proof.
intros F C. exact(paid_step(Yqb W)_ _ _(YkoV _ _ _ _ _ _ _ _ F C) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma YkpY(t1:labSem.state a c ffi_t)L1 L2 w b l0 p:asm_fetch t1=SOME(LabAsm(Jump(Lab L1 L2))w b l0) ->loc_to_pc L1 L2(labSem.code t1) =SOME p ->paid(Yqb W)t1(upd_pc p t1) (k_jump W).
Proof.
intros F L. exact(paid_step(Yqb W)_ _ _(YkoT _ _ _ _ _ _ _ F L) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma YkpZ P p s t1 n cs bs:wcredited(Yqb W)R P(p,s) ->state_rel s t1 ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++ [0]) ->is_Skip p=true ->exists e,p_next P=Some e/\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct(H false None s n 0 cs bs t1(evaluate_Skip s)ltac:(discriminate)ltac:(discriminate)Hs eq_refl Logic.I Hev)as(e&ck&t2&E&le&_). exists e. split; [exact E|]. unfold spent in le. cbn[snd]in le. lia.
Qed.
Theorem Ykpa P Q cmp r1 ri c1 c2 s:wcredited(Yqb W)R P(c1,s) ->wcredited(Yqb W)R Q(c2,s) ->wcredited(Yqb W)R(Ykol W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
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
pose proof(YknZ c1 false n l cs bs)as flag1. rewrite F1 in flag1. cbn[FST SND fst snd]in flag1.
pose proof(YknZ c2 false n m1 cs bs)as flag2. rewrite F2 in flag2. cbn[FST SND fst snd]in flag2.
pose proof(YkpZ P c1 s t1 n cs bs first Hs Hev)as skip1.
pose proof(YkpZ Q c2 s t1 n cs bs second Hs Hev)as skip2.
assert(IH1:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append xs) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c1,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Ykol W c1 c2 P Q)r=Some d) /\ (Z.of_N(k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z/\ wpost(Yqb W)r s2 t1' t2 ck(append xs)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(first false r s2 n l cs bs t1' Hev1 Hr Hto Hs' ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca1)ltac:(cbn[fst];rewrite F1;exact Hc')Hv')as(e&ck&t2&price&bound&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F1 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(Z.of_N(k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct(YkpU W c1 c2 P Q r e both price)as(d&D&le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert(IH2:forall t1',state_rel s t1' ->link_reg t1' =link_reg t1 ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->code_installed(pc t1') (append ys) (labSem.code t1') ->EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs++bs++ [0]) ->evaluate(c2,s) = (r,s2) ->exists d ck t2, ((is_Skip c1&&is_Skip c2)%bool=false ->charge(Ykol W c1 c2 P Q)r=Some d) /\ (Z.of_N(k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z/\ ((is_Skip c1||is_Skip c2||noret c1||noret c2)%bool=false ->r=None -> (Z.of_N(k_cmp W)+Z.of_N(k_jump W)+Z.of_N ck<=d+R*spent s s2)%Z) /\ wpost(Yqb W)r s2 t1' t2 ck(append ys)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs' ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca2)ltac:(cbn[fst];rewrite F2;exact Hc')Hv')as(e&ck&t2&price&bound&Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F2 in Hp.
destruct(is_Skip c1&&is_Skip c2)%bool eqn:both.
{ exists(Z.of_N(k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as[->_];discriminate|]. auto. }
destruct(YkpV W c1 c2 P Q r e both price)as(d&D&le&more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y;specialize(more X Y);lia|]. auto. }
clear first second.
destruct(is_Skip c1)eqn:S1, (is_Skip c2)eqn:S2;cbn[andb FST fst]in Hci|- *.
-   apply is_Skip_true in S1,S2;subst c1 c2.
destruct b;rewrite evaluate_Skip in He;injection He as<- <-.
all:destruct(skip1 eq_refl)as(e1&X1&Y1), (skip2 eq_refl)as(e2&X2&Y2).
all:exists(Z.max e1 e2),0,t1;split; [cbn;rewrite X1,X2;reflexivity|];split; [unfold spent;lia|];rewrite append_List;apply Ykoh;exact Hs.
-   apply is_Skip_true in S1;subst c1.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip1 eq_refl)as(e&X&Y).
destruct(YkpU W(a:=a)Skip c2 P Q None e S2 X)as(d&D&le).
exists d, (k_cmp W+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1). split; [exact D|]. split; [unfold spent;lia|].
eapply Ykoi.
*eapply YkpW; [eassumption|exact Ecmp|]. eassumption.
*apply Ykoh,state_rel_with_pc,Hs.
*len_tac.
+destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
*eapply YkpX; [eassumption|exact Ecmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
-   apply is_Skip_true in S2;subst c2.
rewrite ?append_Append, ?append_List in Hci|- *. rewrite<- ?app_assoc in Hci|- *. cbn[app]in Hci|- *.
ci_split. destruct b.
+destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
*eapply YkpX; [eassumption|exact Encmp].
*exact Hp.
*cbn[pc upd_pc set_pc]. len_tac.
+rewrite evaluate_Skip in He;injection He as<- <-.
destruct(skip2 eq_refl)as(e&X&Y).
destruct(YkpV W(a:=a)c1 Skip P Q None e ltac:(rewrite S1;reflexivity)X)as(d&D&le&_).
exists d, (k_cmp W+0), (upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1). split; [exact D|]. split; [unfold spent;lia|].
eapply Ykoi.
*eapply YkpW; [eassumption|exact Encmp|]. eassumption.
*apply Ykoh,state_rel_with_pc,Hs.
*len_tac.
-   pose proof(@no_ret_correct a c ffi_t false c1 n l cs bs)as NR1. rewrite F1 in NR1. cbn[FST SND fst snd]in NR1.
pose proof(@no_ret_correct a c ffi_t false c2 n m1 cs bs)as NR2. rewrite F2 in NR2. cbn[FST SND fst snd]in NR2.
destruct nr1; [|destruct nr2];cbn[FST fst]in Hci|- *;rewrite ?append_Append, ?append_List in Hci|- *;rewrite<- ?app_assoc in Hci|- *;cbn[app]in Hci|- *;ci_split.
+destruct b.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR1 eq_refl s);rewrite He in NR1;discriminate).
destruct(IH1(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
-- eapply YkpX; [eassumption|exact Encmp].
-- apply(Ykog _ _ _ _ _ _(append xs) (append xs++Label n m2 0::append ys)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
*destruct(IH2(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
-- eapply YkpW; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
-- eapply YkpW; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*assert(Hrn:r<>NONE)by(intros ->;specialize(NR2 eq_refl s);rewrite He in NR2;discriminate).
destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
-- eapply YkpX; [eassumption|exact Ecmp].
-- apply(Ykog _ _ _ _ _ _(append ys) (append ys++Label n m2 0::append xs)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
+destruct b.
*destruct(IH1(upd_pc(pc t1+1+LENGTH(FILTER(negb ∘ is_Label) (append ys)) +1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&Hp).
exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
-- eapply YkpW; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
*destruct(IH2(upd_pc(pc t1+1)t1) (state_rel_with_pc _ _ _ Hs)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d&ck&t2&price&bound&more&Hp).
destruct r as[r'|].
-- exists d, (k_cmp W+ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply Ykoi.
++eapply YkpX; [eassumption|exact Ecmp].
++apply(Ykog _ _ _ _ _ _(append ys) (append ys++LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0])); [discriminate|exact Hp].
++cbn[pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn[wpost halt_view OPTION_MAP]in Hp'.
destruct Hp' as(_&_&_&_&_&_&Hpre&Hpc&Hs2).
cbn[pc upd_pc set_pc]in Hpc. cbn[labSem.code upd_pc set_pc]in Hpre.
match goal with|Hj:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n(m2+1)))_ _ _),Hl:loc_to_pc n(m2+1)_=SOME ?E|- _=>pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre))as Hj';pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hl Hpre))as Hl';exists d, (k_cmp W+ (ck+ (k_jump W+0))), (upd_pc E t2)end.
split; [apply price;reflexivity|]. split; [specialize(more ltac:(rewrite<- flag1, <- flag2;reflexivity)eq_refl);lia|].
set(JT:=LabAsm(Jump(Lab n(m2+1))) (n2w 0) []0::Label n m2 0::append xs++ [Label n(m2+1)0]).
eapply(Ykoi _ _ _ _ _ _ _ _(append ys++JT)).
++eapply YkpX; [eassumption|exact Ecmp].
++eapply(Ykof _ _ _ _ _ _ _ _ _(append ys)JT(append ys++JT)); [exact Hp| |].
**eapply(Ykoi _ _ _ _ _ _ _ _[]JT).
--- eapply YkpY; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply Ykoh,state_rel_with_pc,Hs2.
--- rewrite Hpc. subst JT. len_tac.
**rewrite LENGTH_FILTER_app. reflexivity.
++subst JT. cbn[pc upd_pc set_pc]. len_tac.
Qed.
End WeightedConditional.
End QdOO.
Module QdOP.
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
Import Qa3i.
Import ZArith.
Import QdNl QdNm QdOA QdOB.
Section WeightedLoop.
Context {a:N} {c ffi_t:Type} (W:kinds a).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
  Lemma Ykpb r r' (s2:stackSem.state a c ffi_t)t1 t2 w(L L':list(line a))n cs bs cs' bs' :r<>None ->r'<>None ->halt_view r=halt_view r' ->OPTION_MAP(fun x=>result_view x n cs bs)r'=OPTION_MAP(fun x=>result_view x n cs' bs')r ->wpost(Yqb W)r s2 t1 t2 w L n cs' bs' ->wpost(Yqb W)r' s2 t1 t2 w L' n cs bs.
Proof.
intros A B C D H. unfold wpost in*. rewrite<- C,D. destruct(halt_view r); [exact H|].
destruct r as[x|]; [|congruence]. exact H.
Qed.
  Lemma Ykpc R B P(res:option(result a))d:Ykom W R B=Some P ->cont_loop res=true ->charge B res=Some d -> (d+Z.of_N(k_jump W)<=R)%Z.
Proof.
unfold Ykom,ofw. intros rule more E. apply cont_loop_IMP in more.
destruct(p_next B)as[x|]eqn:X, (level(p_continue B)0)as[y|]eqn:Y;cbn[zmax]in rule;match type of rule with| (if(?q<=?R)%Z then _ else _)=_=>destruct(Z.leb_spec q R); [clear rule|discriminate rule] |_=>idtac end;destruct more as[->| ->];cbn[charge]in E;rewrite ?X, ?Y in E;try discriminate E;injection E as<-;lia.
Qed.
  Lemma Ykpd R B P(res:option(result a)) :Ykom W R B=Some P ->cont_loop res=false ->charge P(exit_loop res)=charge B res.
Proof.
intros rule stop.
assert(E:P=mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B) (List.tl(p_break B)) (List.tl(p_continue B)))by(unfold Ykom in rule;cbv zeta in rule;match type of rule with(if ?q then _ else _)=_=>destruct q end;congruence).
subst P. clear rule. destruct res as[x|]; [|discriminate stop].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in stop|-*;try reflexivity.
- destruct(N.eqb_spec k 0)as[->|nz]; [reflexivity|]. exact(QdNt.level_tl _ _ nz).
- apply N.eqb_neq in stop. exact(QdNt.level_tl _ _ stop).
Qed.
  Theorem Ykpe R B P c1 s:Ykom W R B=Some P ->wcredited(Yqb W)R B(c1,s) -> (forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->wcredited(Yqb W)R P(Loop c1,dec_clock u)) ->wcredited(Yqb W)R P(Loop c1,s).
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
assert(Hci_all:True ->code_installed(pc t1) (Label n l 0::append xs++ [LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0]) (labSem.code t1))by(intros _;exact Hci).
ci_split.
match goal with|H1:loc_to_pc n l _=SOME ?P1,H2:loc_to_pc n(l+1)_=SOME ?P2|- _=>rename H1 into Ll;rename H2 into Ll1 end.
assert(Hev1:EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) ((l::cs) ++ ((l+1) ::bs) ++ [0])).
{ unfold is_true in*. rewrite EVERY_Forall in Hev|- *. cbn[app]. constructor; [rewrite Ll;reflexivity|].
apply Forall_app in Hev as[Hc Hbs]. apply Forall_app;split; [exact Hc|].
constructor; [rewrite Ll1;reflexivity|exact Hbs]. }
destruct(body_price false res s1 n(l+2) (l::cs) ((l+1) ::bs)t1 E1 ltac:(intros ->;destruct(cont_loop(SOME Error))eqn:X; [discriminate X|];injection He as<- <-;exact(Hr eq_refl))ltac:(intros ->;cbn[cont_loop exit_loop]in He;injection He as<- <-;exact(Ht eq_refl))Hs Hca ltac:(cbn[fst];rewrite F1;ci_at)Hev1)as(d&ck&t2&price_ok&bound&Hp). cbn[snd]in bound.
cbn[fst]in Hp. rewrite F1 in Hp. cbn[FST fst]in Hp.
match goal with|H:asm_fetch_aux _ _=SOME(LabAsm(Jump(Lab n l))_ _ _) |- _=>rename H into Hjmp end.
destruct(cont_loop res)eqn:Ecl.
-   assert(J:paid(Yqb W)t1 t2 ck/\ len_reg t2=len_reg t1/\ ptr_reg t2=ptr_reg t1/\ len2_reg t2=len2_reg t1/\ ptr2_reg t2=ptr2_reg t1/\ link_reg t2=link_reg t1/\ isPREFIX(labSem.code t1) (labSem.code t2) /\ state_rel s1 t2/\ asm_fetch_aux(pc t2) (labSem.code t2) =SOME(LabAsm(Jump(Lab n l)) (n2w 0) []0)).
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
pose proof(Ykpc _ _ _ _ _ rule Ecl price_ok)as cheap.
set(t1' :=upd_pc(pc t1) (labSem.dec_clock t2)).
assert(Hs1' :state_rel(dec_clock s1)t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hs1).
assert(Ll' :loc_to_pc n l(labSem.code t2) =SOME(pc t1))by exact(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll Hpre)).
destruct(IH false r s2 n l cs bs t1' He Hr Ht Hs1' ltac:(cbn[fst call_args];subst t1';cbn[upd_pc set_pc labSem.dec_clock labSem.set_clock ptr_reg len_reg ptr2_reg len2_reg link_reg];rewrite R1,R2,R3,R4,R5;exact Hca)ltac:(cbn[fst flatten];rewrite F1;cbn[FST fst];rewrite ?append_Append, ?append_List;rewrite<- ?app_assoc;cbn[app];subst t1';cbn[pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];exact(code_installed_isPREFIX _ _ _ _(conj(Hci_all Logic.I)Hpre)))ltac:(subst t1';exact(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev Hpre))))as(e&ck3&t3&paid3&bound3&Hp3).
cbn[fst flatten]in Hp3. rewrite F1 in Hp3. cbn[FST fst]in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite<- ?app_assoc in Hp3. cbn[app]in Hp3.
exists e, (ck+k_jump W+ck3),t3. split; [exact paid3|]. split; [clear - cheap bound bound3 Ec0;cbn[fst snd]in bound3;unfold spent in*;change(clock(dec_clock s1))with(clock s1-1)in bound3;rewrite N2Z.inj_sub in bound3 by lia;rewrite !N2Z.inj_add;change(Z.of_N 1)with 1%Z in bound3;lia|].
apply(Ykoe _ _ _ _ t1' _ _ _ _(Label n l 0::append xs++ [LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l+1)0])_ _ _); [|exact Hp3| | | | | | |].
*apply(paid_trans _ _ t2 _ _ _ Hev2).
exact(YkoO(Yqb W)t2(inr(Jump(Lab n l))) (upd_pc(pc t1)t2) (YkoT t2 n l(n2w 0) []0 _ Hj Ll')eq_refl).
*exact R1.
*exact R2.
*exact R3.
*exact R4.
*exact R5.
*exact Hpre.
*reflexivity.
-   injection He as<- <-.
pose proof(eq_trans(Ykpd _ _ _ _ rule Ecl)price_ok)as due.
destruct res as[x|]; [|discriminate Ecl].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in Ecl,due|- *.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+destruct(k=? 0)eqn:Ek.
*apply N.eqb_eq in Ek;subst k. exists d,ck,t2. split; [exact due|]. split; [exact bound|].
cbn[wpost halt_view OPTION_MAP result_view]in Hp|- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as(A&B&C&D&E&F&G&_&Hw).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll1 G))as Ll1'.
destruct(Hw _ Ll1')as[Hw1 Hw2].
post_split;try assumption. split; [|exact Hw2]. rewrite<- Hw1. len_tac.
*exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+apply N.eqb_neq in Ecl.
exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
replace k with((k - 1) +1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4=>Ykpb _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+exfalso;exact(Hr eq_refl).
Qed.
  End WeightedLoop.
End QdOP.
Module QdOQ.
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
Import Qa3i QdNl QdNm QdOA QdOB.
Import ZArith.
Open Scope N_scope.
  Lemma Ykpf {b a} (W:kinds b)R F(r:option(result a)) :bad_fun_return r=false ->charge(Ykoo W R F)r=charge(Ykon R(k_cmp W)F)r.
Proof.
assert(none:forall x,zmax None x=x)by(intros[x|];reflexivity).
destruct r as[[]|];intros E;try discriminate E;try reflexivity;apply none.
Qed.
Lemma Ykpg {a} R j F(r:option(result a))b:bad_fun_return r=false ->charge F r=Some b ->charge(Ykon R j F)r=Some(Z.of_N j-R+b)%Z.
Proof. destruct r as[[]|];cbn;try discriminate;intros _ ->;reflexivity. Qed.
Section WeightedTailCalls.
Context {a:N} {c ffi_t:Type} (W:kinds a) (R:Z).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
Lemma Ykph j F s res s' t1 t1' (L L':list(line a))n cs bs n' cs' bs' :bad_fun_return res=false ->clock s<>0 ->paid(Yqb W)t1 t1' j ->len_reg t1'=len_reg t1 ->ptr_reg t1'=ptr_reg t1 ->len2_reg t1'=len2_reg t1 ->ptr2_reg t1'=ptr2_reg t1 ->link_reg t1'=link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') -> (exists b X t2,charge F res=Some b/\ (Z.of_N X<=b+R*spent(dec_clock s)s')%Z/\ wpost(Yqb W)res s' t1' t2 X L' n' cs' bs') ->exists b X t2,charge(Ykon R j F)res=Some b/\ (Z.of_N X<=b+R*spent s s')%Z/\ wpost(Yqb W)res s' t1 t2 X L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre(b&X&t2&Ch&bound&Hp).
exists(Z.of_N j-R+b)%Z,(j+X),t2. split; [exact(Ykpg _ _ _ _ _ Hb Ch)|]. split.
{ replace(spent s s')with(1+spent(dec_clock s)s')%Z by(unfold spent;change(clock(dec_clock s))with(clock s-1);lia).
rewrite Z.mul_add_distr_l. lia. }
destruct res as[x|]; [|discriminate Hb].
assert(Hv:forall nn cc bb,result_view x nn cc bb=result_view x n' cs' bs')by(destruct x;try discriminate Hb;reflexivity).
unfold wpost in*. destruct(halt_view(SOME x))as[res|].
- destruct Hp as[H Hffi]. split; [exact(YkoL _ _ _ _ _ _ _ Hstep H)|exact Hffi].
- cbn[OPTION_MAP]in*. rewrite Hv. destruct Hp as(P&F1&F2&F3&F4&F5&Hpre' &Hm).
post_split;try congruence;try exact Hm.
+exact(paid_trans _ _ _ _ _ _ Hstep P).
+exact(isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.
Lemma call_paid s t1 dest prog0:state_rel s t1 ->find_code dest(regs s) (code s)=Some prog0 ->asm_fetch_aux(pc t1) (labSem.code t1)=Some(compile_jump dest) ->exists loc pc0,lookup loc(code s)=Some prog0/\ loc_to_pc loc 0(labSem.code t1)=Some pc0/\ paid(Yqb W)t1(upd_pc pc0(labSem.dec_clock t1)) (Ykok W dest).
Proof.
intros Hs Hf Hfe. destruct dest as[d|r];cbn[find_code compile_jump]in Hf,Hfe.
- destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YkoO _ t1 _(upd_pc pc0 t1) (YkoT t1 d 0 _ _ _ pc0 Hfe Hl)eq_refl).
- destruct(FLOOKUP(regs s)r)as[[w|loc k]|]eqn:Er;try discriminate Hf.
destruct(k=? 0)eqn:Ek; [|discriminate Hf]. apply N.eqb_eq in Ek;subst k.
destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YkoO _ t1 _(upd_pc pc0 t1) (YkoR t1 r _ _ loc 0 pc0 Hfe(sr_regs _ _ _ _ Hs Er)Hl)eq_refl).
Qed.
Theorem weigh_Call_none dest F s: (forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock s)) ->wcredited(Yqb W)R(Ykon R(Ykok W dest)F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in*. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(prog a* (N*N)) =NONE)))with false in He by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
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
apply(Ykph(Ykok W dest)F s _ _ t1 t1' _(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))_ _ _ loc[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+exact Hstep.
+specialize(IH _ eq_refl Ec0). exact(IH true res s' loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0 ltac:(subst t1';cbn;rewrite Hl;reflexivity)).
Qed.
Theorem weigh_RawCall i F s: (forall x y,lookup i(code s)=Some(Seq x y) ->clock s<>0 ->wcredited(Yqb W)R F(y,dec_clock s)) ->wcredited(Yqb W)R(Ykon R(k_jump W)F) (RawCall i,s).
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
apply(Ykph(k_jump W)F s _ _ t1 t1' _(append ys)_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+exact(YkoO _ t1 _(upd_pc P1 t1) (YkoT t1 i 1 _ _ _ P1 ltac:(eassumption)Hl1)eq_refl).
+specialize(IH _ _ eq_refl Ec0). destruct(IH false res s' i m1[] []t1' Ep Hr Hto ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hcab ltac:(cbn[fst];rewrite F2;exact Hcy)ltac:(subst t1';cbn;rewrite Hl0;reflexivity))as(b&X&t2&Ch&bound&Hp).
cbn[fst]in Hp. rewrite F2 in Hp. exists b,X,t2;auto.
Qed.
Theorem weigh_JumpLower r1 r2 i F s: (forall p,lookup i(code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock s)) ->wcredited(Yqb W)R(Ykoo W R F) (JumpLower r1 r2 i,s).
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
rewrite(Ykpf W R F res Eb).
apply(Ykph(k_cmp W)F s _ _ t1 t1' _(append(FST(flatten true prog0 i(stack_alloc.next_lab prog0 2) [] [])))_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
*refine(YkoO _ t1 _(upd_pc pc0 t1) (YkoU t1 Lower r1(Reg r2)i 0 _ _ _ pc0 ltac:(eassumption)_ Hl0)eq_refl).
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
*specialize(IH _ eq_refl Ec0). exact(IH true res s' i(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0 ltac:(subst t1';cbn;rewrite Hl0;reflexivity)).
- injection He as<- <-.
exists(Z.of_N(k_cmp W)),(k_cmp W),(inc_pc t1). split; [reflexivity|]. split; [unfold spent;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+refine(paid_step _ t1 _(inc_pc t1) (YkoV t1 Lower r1(Reg r2)_ _ _ _ ltac:(eassumption)_)_); [|cbn;lia].
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
+split; [cbn;lia|]. apply(state_rel_with_pc(pc t1+1)),Hs.
Qed.
End WeightedTailCalls.
End QdOQ.
Module QdOR.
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
Import Qa3i QdNl QdNm QdNv QdOA QdOB.
Open Scope N_scope.
  Lemma Ykpi {a} (W:kinds a)R dest F Q(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(Ykop W R dest F Q None)r=Some e/\ (ofw(k_loc W+Ykok W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Ykop. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite charge_pmax,charge_pshift,EQ. apply zmax_right. reflexivity.
Qed.
  Definition Ykpj {a} (W:kinds a) (r:option(result a)) :Z:=match r with None=>ofw(k_jump W) |Some _=>0 end.
Lemma Ykpk {a} (W:kinds a)R dest F Q K(r:option(result a))b d:p_return F=Some b ->charge Q r=Some d ->exists e,charge(Ykop W R dest F Q(Some K))r=Some e/\ (ofw(k_loc W+Ykok W dest)-R+b+d+Ykpj W r<=e)%Z.
Proof.
intros EF EQ. unfold Ykop. cbv zeta. rewrite EF. cbn[zshift option_map after].
assert(EN:charge(YknB(ofw(k_jump W))Q)r=Some(Ykpj W r+d)%Z).
{ destruct r as[x|]; [destruct x;cbn[charge YknB Ykpj p_return p_raise p_halt p_break p_continue]in*;rewrite ?Z.add_0_l;exact EQ|].
cbn[charge YknB Ykpj p_next]in*. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift,EN.
match goal with|- context[zmax ?u(zmax(zshift ?x(Some ?y)) ?v)] =>destruct(zmax_left(zshift x(Some y))v _ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Ykpl {a} (W:kinds a)R dest F Q K(r:option(result a))b d:p_raise F=Some b ->charge K r=Some d ->exists e,charge(Ykop W R dest F Q(Some K))r=Some e/\ (ofw(k_loc W+Ykok W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Ykop. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite !charge_pmax, !charge_pshift,EQ.
match goal with|- context[zmax ?u(zmax ?v(zshift ?x(Some d)))] =>destruct(zmax_right v(zshift x(Some d))_ eq_refl)as(e& -> &big);destruct(zmax_right u(Some e)_ eq_refl)as(e' &E' &big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma Ykpm {a} (W:kinds a)R dest F Q(w:word_loc a)b:p_raise F=Some b ->exists e,charge(Ykop W R dest F Q None) (Some(Exception w))=Some e/\ (ofw(k_loc W+Ykok W dest)-R+b<=e)%Z.
Proof. intros EF. unfold Ykop. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn[charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma Ykpn {a} (W:kinds a)R dest F Q H(r:option(result a))b:halt_view r<>None ->charge F r=Some b ->r<>Some TimeOut ->exists e,charge(Ykop W R dest F Q H)r=Some e/\ (ofw(k_loc W+Ykok W dest)-R+b<=e)%Z.
Proof.
intros view EF T. unfold Ykop. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as[[]|];try congruence;try(contradiction view;reflexivity);cbn[charge p_halt]in EF|-*;rewrite EF;reflexivity.
Qed.
Section AmortizedFlatten.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Variables(W:kinds a) (R:Z).
Ltac ci_norm_in H:=rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.
Ltac ci_split:=repeat match goal with|H:code_installed _(append _)_|- _=>progress ci_norm_in H|H:code_installed _(_++_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in apply code_installed_append_imp in H;destruct H as[H1 H2] |H:code_installed _(_::_)_|- _=>let H1:=fresh "Hci" in let H2:=fresh "Hci" in cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;lazymatch type of H with _/\ _=>destruct H as[H1 H2]end|H:code_installed _[]_|- _=>clear H|H: ?A/\ ?B|- _=>lazymatch A with|context[code_installed] =>destruct H|context[asm_fetch_aux] =>destruct H|context[loc_to_pc] =>destruct H end end.
Ltac lab_cbn:=cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in*.
Ltac sr_destruct H:=let Hregs:=fresh "Hregs" in let Hfp:=fresh "Hfp" in let Hmem:=fresh "Hmem" in let Hmd:=fresh "Hmd" in let Hsmd:=fresh "Hsmd" in let Hbe:=fresh "Hbe" in let Hffi:=fresh "Hffi" in let Hclk:=fresh "Hclk" in let Hcode:=fresh "Hcode" in let Hdom:=fresh "Hdom" in let Hsok:=fresh "Hsok" in let Hfail:=fresh "Hfail" in let Hl1:=fresh "Hl1" in let Hl2:=fresh "Hl2" in let Hl3:=fresh "Hl3" in let Hl4:=fresh "Hl4" in let Hlsr:=fresh "Hlsr" in let Hio:=fresh "Hio" in let Hcc:=fresh "Hcc" in let Hal:=fresh "Hal" in let Hsal:=fresh "Hsal" in let Hcb:=fresh "Hcb" in let Hcomp:=fresh "Hcomp" in let Hco:=fresh "Hco" in let Hcos:=fresh "Hcos" in let Hus:=fresh "Hus" in let Hust:=fresh "Hust" in let Hua:=fresh "Hua" in let Hgd:=fresh "Hgd" in destruct H as(Hregs&Hfp&Hmem&Hmd&Hsmd&Hbe&Hffi&Hclk&Hcode&Hdom&Hsok&Hfail&Hl1&Hl2&Hl3&Hl4&Hlsr&Hio&Hcc&Hal&Hsal&Hcb&Hcomp&Hco&Hcos&Hus&Hust&Hua&Hgd).
Ltac sr_split:=unfold state_rel;lab_cbn;stk_fields;repeat(match goal with|- _/\ _=>split end).
Ltac post_split:=refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).
Ltac fc_intro:=let t:=fresh "t" in let r:=fresh "r" in let s2:=fresh "s2" in let n:=fresh "n" in let l:=fresh "l" in let cs:=fresh "cs" in let bs:=fresh "bs" in let t1:=fresh "t1" in intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in*.
Ltac fl_norm H:=cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.
Ltac len_tac:=timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];rewrite ?not_is_Label_compile_jump));lia).
Ltac ci_at:=cbn[pc upd_pc set_pc labSem.code FST fst];match goal with| |- code_installed ?P ?L ?C=>match goal with H:code_installed ?Q L C|- _=>replace P with Q by(cbn;lia);exact H end end.
  Lemma Ykpo s t1 dest regs0 prog0:state_rel s t1 -> (forall r,dest=inr r ->FLOOKUP regs0 r=FLOOKUP(regs s)r) ->find_code dest regs0(code s) =SOME prog0 ->asm_fetch_aux(pc t1) (labSem.code t1) =SOME(compile_jump dest) ->exists loc pc0,lookup loc(code s) =SOME prog0/\ loc_to_pc loc 0(labSem.code t1) =SOME pc0/\ paid(Yqb W)t1(upd_pc pc0(labSem.dec_clock t1)) (Ykok W dest).
Proof.
intros Hs Hreg Hf Hfe. destruct dest as[d|r];cbn[find_code compile_jump]in Hf,Hfe.
- destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YkoO(Yqb W)t1 _ _(YkoT t1 d 0 _ _ _ pc0 Hfe Hl)eq_refl).
- rewrite(Hreg r eq_refl)in Hf.
destruct(FLOOKUP(regs s)r)as[[w|loc k]|]eqn:Er;try discriminate.
destruct(k=? 0)eqn:Ek; [|discriminate]. apply N.eqb_eq in Ek;subst k.
destruct(sr_code _ _ _ _ Hs Hf)as(_&pc0&_&Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YkoO(Yqb W)t1 _ _(YkoR t1 r _ _ loc 0 pc0 Hfe(sr_regs _ _ _ _ Hs Er)Hl)eq_refl).
Qed.
  Lemma Ykpp cost res s' t1 t1' t2 V X(L L' :list(line a))n cs bs n' cs' bs' :bad_fun_return res=false ->paid cost t1 t1' V ->len_reg t1' =len_reg t1 ->ptr_reg t1' =ptr_reg t1 ->len2_reg t1' =len2_reg t1 ->ptr2_reg t1' =ptr2_reg t1 ->link_reg t1' =link_reg t1 ->isPREFIX(labSem.code t1) (labSem.code t1') ->wpost cost res s' t1' t2 X L' n' cs' bs' ->wpost cost res s' t1 t2(V+X)L n cs bs.
Proof.
intros Hb Hstep E1 E2 E3 E4 E5 Hpre Hp. destruct res as[x|]; [|discriminate Hb].
assert(Hv:forall nn cc bb,result_view x nn cc bb=result_view x n' cs' bs')by(destruct x;try discriminate Hb;reflexivity).
unfold wpost in*. destruct(halt_view(SOME x))as[res|].
- destruct Hp as[Hh Hffi]. split; [exact(YkoL _ _ _ _ _ _ _ Hstep Hh)|exact Hffi].
- cbn[OPTION_MAP]in*. rewrite Hv. destruct Hp as(P&F1&F2&F3&F4&F5&Hpre' &Hm).
post_split;try congruence;try exact Hm.
+exact(paid_trans _ _ _ _ _ _ Hstep P).
+exact(isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.
  Theorem Ykpq ret_handler lr l1 l2 dest handler F Q HK s: (handler=None<->HK=None) -> (forall p,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) -> (forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Result(Loc l1 l2)),u) ->wcredited(Yqb W)R Q(ret_handler,u)) -> (forall h k1 k2 K,handler=Some(h,(k1,k2)) ->HK=Some K ->forall p u,find_code dest(regs s \\ lr) (code s) =Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Exception(Loc k1 k2)),u) ->wcredited(Yqb W)R K(h,u)) ->wcredited(Yqb W)R(Ykop W R dest F Q HK) (Call(Some(ret_handler,(lr,(l1,l2))))dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in*.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca Hcah].
apply Bool.andb_true_iff in Hca as[Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn[fst flatten]in Hci|- *.
destruct(flatten false ret_handler n l cs bs)as[xs[nr1 m1]]eqn:F1.
assert(Hci_pre:True ->code_installed(pc t1) ([LabAsm(labLang.LocValue(link_reg t1) (Lab l1 l2)) (n2w 0) []0;compile_jump dest;Label l1 l2 0]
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
destruct(Ykpo s' ta dest(regs s')prog0 Hsa(fun _ _=>eq_refl)Ef' ltac:(subst ta;cbn[pc inc_pc set_pc upd_reg labSem.set_regs labSem.code];eassumption))as(loc&pc0&El&Hl0&Hstep).
assert(Hl0t:loc_to_pc loc 0(labSem.code t1) =SOME pc0)by exact Hl0.
set(t1' :=upd_pc pc0(labSem.dec_clock ta)).
set(V:=k_loc W+Ykok W dest).
assert(Hpre_sim:paid(Yqb W)t1 t1' V).
{ apply(paid_trans _ _ ta); [|exact Hstep].
apply(paid_step(Yqb W)t1(inr(labLang.LocValue(link_reg t1) (Lab l1 l2)))); [eapply YkoW;eassumption|subst ta;cbn;lia]. }
assert(Hs1' :state_rel(dec_clock s')t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hsa).
destruct(sr_code _ _ _ _ Hsa El)as(Hca0&pc0' &Hcp0&Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as<-.
destruct(evaluate(prog0,dec_clock s'))as[res sP]eqn:Ep.
assert(total:forall z,spent s z=(1+spent(dec_clock s')sP+spent sP z)%Z)by(intros z;apply Yknp; [exact Ec0|reflexivity]).
assert(HPa:res<>SOME Error ->res<>SOME TimeOut ->exists b ck t2,charge F res=Some b/\ (Z.of_N ck<=b+R*spent(dec_clock s')sP)%Z/\ wpost(Yqb W)res sP t1' t2 ck(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))loc[] []).
{ intros Hre Hrt. specialize(callee _ eq_refl Ec0). fold s' in callee.
exact(callee true res sP loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hre Hrt Hs1' ltac:(subst t1' ta;exact Hca0)ltac:(subst t1' ta;exact Hcp0)ltac:(subst t1' ta;cbn;rewrite Hl0t;reflexivity)). }
assert(T:len_reg t1' =len_reg t1/\ ptr_reg t1' =ptr_reg t1/\ len2_reg t1' =len2_reg t1/\ ptr2_reg t1' =ptr2_reg t1/\ link_reg t1' =link_reg t1/\ labSem.code t1' =labSem.code t1)by(subst t1' ta;repeat split).
destruct T as(T1&T2&T3&T4&T5&T6).
  assert(Hhd:forall p2 k1 k2 ys nr2 m2,handler=SOME(p2, (k1,k2)) ->flatten false p2 n m1 cs bs= (ys, (nr2,m2)) ->asm_fetch_aux(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs))) (labSem.code t1) =SOME(LabAsm(Jump(Lab n m2)) (n2w 0) []0) /\ loc_to_pc k1 k2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) /\ code_installed(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1) (append ys) (labSem.code t1) /\ loc_to_pc n m2(labSem.code t1) =SOME(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 ->F2. clear -HciAll F2. rewrite F2 in HciAll. cbn[FST fst]in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite<- ?app_assoc in HciAll. cbn[app]in HciAll.
ci_split. repeat split;assumption. }
change(evaluate(prog0,dec_clock(set_var(link_reg t1) (Loc l1 l2)s)))with(evaluate(prog0,dec_clock s'))in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as[x|]; [|injection He as<- <-;congruence].
destruct x as[w|w|k|k|w| |f|].
-   destruct(negb(bool_decide(w=Loc l1 l2)))eqn:Ew; [injection He as<- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP). cbn[charge]in chargeP.
cbn[wpost halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP&P1&P2&P3&P4&P5&HpreP&_&HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hll HpreP))as HllP.
destruct(HwP _ HllP)as[HpcP HsP].
pose proof(paid_trans _ _ _ _ _ _ Hpre_sim HevP)as HsimP.
specialize(normal _ _ eq_refl Ec0 Ep).
destruct(normal false r s2 n l cs bs tP He Hr Ht HsP ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcar)ltac:(cbn[fst];rewrite F1;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj H1 HpreP))) (every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bR&ckR&tR&chargeR&boundR&HpR).
cbn[fst]in HpR. rewrite F1 in HpR. cbn[FST fst]in HpR.
cbn[snd]in boundR. rewrite total.
destruct handler as[[p2[k1 k2]]|].
+destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
destruct(Ykpk W R dest F Q K r bP bR chargeP chargeR)as(e&chargeE&big).
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj&Hlk&Hcy&Hlm).
cbn[FST fst]. rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
set(TAIL:=LabAsm(Jump(Lab n m2)) (n2w 0) []0::Label k1 k2 0::append ys++ [Label n m2 0]).
destruct r as[r'|].
*exists e, ((V+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Ykpj]in*;unfold ofw in*;fold V in big;lia|].
apply(Ykoe _ _ _ t1 tP _(V+ckP)_ _(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- apply(Ykog _ _ _ _ _ _(append xs)); [discriminate|exact HpR].
-- rewrite<- HpcP. subst TAIL. len_tac.
*pose proof HpR as HpR'. cbn[wpost halt_view OPTION_MAP]in HpR'.
destruct HpR' as(_&_&_&_&_&_&HpreR&HpcR&HsR).
pose proof(isPREFIX_trans' _ _ _ HpreP HpreR)as Hpre1R.
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre1R))as Hj'.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlm Hpre1R))as Hlm'.
exists e, ((V+ckP) + (ckR+ (k_jump W+0))), (upd_pc(pc t1+1+1+LENGTH(FILTER(negb ∘ is_Label) (append xs)) +1+LENGTH(FILTER(negb ∘ is_Label) (append ys)))tR). split; [exact chargeE|]. split; [cbn[Ykpj]in*;unfold ofw in*;fold V in big;lia|].
apply(Ykoe _ _ _ t1 tP _(V+ckP)_ _(append xs++TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- eapply(Ykof _ _ _ _ _ _ _ _ _(append xs)TAIL(append xs++TAIL)); [exact HpR| |].
++eapply(Ykoi _ _ _ _ _(k_jump W)_ _[]TAIL).
**apply(paid_step(Yqb W)tR(inr(Jump(Lab n m2)))); [|cbn;lia]. eapply YkoT; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
**apply Ykoh,state_rel_with_pc,HsR.
**rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite<- HpcP. len_tac.
+destruct HK as[K|]; [discriminate(proj1 same eq_refl)|].
destruct(Ykpi W R dest F Q r bP bR chargeP chargeR)as(e&chargeE&big).
exists e, ((V+ckP) +ckR),tR. split; [exact chargeE|]. split; [cbn[Ykpj]in*;unfold ofw in*;fold V in big;lia|]. cbn[FST fst]. rewrite ?append_Append, ?append_List. cbn[app].
apply(Ykoe _ _ _ t1 tP _(V+ckP)_ _(append xs)_ _ _ HsimP HpR);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
-   destruct handler as[[p2[k1 k2]]|].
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
destruct(exceptional false r s2 n m1 cs bs tP He Hr Ht HsP ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcah)ltac:(cbn[fst];rewrite F2;cbn[FST fst];rewrite<- HpcP;exact(code_installed_isPREFIX _ _ _ _(conj Hcy HpreP))) (every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bH&ckH&tH&chargeH&boundH&HpH).
cbn[fst]in HpH. rewrite F2 in HpH. cbn[FST fst]in HpH.
cbn[snd]in boundH. rewrite total.
destruct(Ykpl W R dest F Q K r bP bH chargeP chargeH)as(e&chargeE&big).
exists e, ((V+ckP) +ckH),tH. split; [exact chargeE|]. split; [cbn[Ykpj]in*;unfold ofw in*;fold V in big;lia|]. cbn[FST fst].
rewrite ?append_Append, ?append_List. rewrite<- ?app_assoc. cbn[app].
apply(Ykoe _ _ _ t1 tP _(V+ckP)_ _(append ys)_ _ _ HsimP HpH);try congruence;try exact HpreP.
*rewrite<- HpcP. len_tac.
+injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP).
destruct HK as[K|]; [discriminate(proj1 same eq_refl)|]. destruct(Ykpm W R dest F Q w bP chargeP)as(e&chargeE&big).
pose proof(Ykpp(Yqb W) (Some(Exception w))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest None)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in*;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP).
destruct(Ykpn W R dest F Q HK(Some(stackSem.Halt w))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
pose proof(Ykpp(Yqb W) (Some(stackSem.Halt w))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in*;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
- injection He as<- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP&ckP&tP&chargeP&bp&HpP).
destruct(Ykpn W R dest F Q HK(Some(FinalFFI f))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e&chargeE&big).
pose proof(Ykpp(Yqb W) (Some(FinalFFI f))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in*;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as<- <-;congruence.
Qed.
  Theorem Ykpr q lr l1 l2 dest h F Q HK s: (forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) -> (forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Yqb W)R Q(q,u)) ->match h,HK with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Yqb W)R K(k,u) |_,_=>False end ->wcredited(Yqb W)R(Ykop W R dest F Q HK) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Proof.
intros callee normal exceptional. apply Ykpq.
- destruct h as[(k&k1&k2)|],HK as[K|];try contradiction exceptional;split;congruence.
- exact callee.
- intros p u E C0 V. exact(normal p _ u E C0 V).
- intros k k1 k2 K -> ->p u E C0 V. exact(exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End QdOR.
Module QdOS.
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
Import Qa3i Qa3k Qa3l Qa3m Qa3n QdNl QdNm QdNw QdOA QdOB QdNq QdOM QdON QdOO QdOP QdOQ QdOR.
Section WeightedState.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(W:kinds a) (R:Z) (T:table).
  Lemma Ykps p s r u:evaluate(p,s)=(r,u) ->Ykoq W R T s ->Ykoq W R T u.
Proof.
intros E[C O]. destruct(evaluate_code_bitmaps p s r u E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(C n q L)|].
apply in_map_iff in M as(x& <- &M);apply In_GENLIST_iff in M as(i&bound& ->).
cbn in L;rewrite O in L;discriminate.
- intro i;rewrite Eo;unfold shift_seq;apply O.
Qed.
  Lemma Ykpt s i p F:Ykoq W R T s ->lookup i(code s)=Some p ->whole T i=Some F ->exists C,wcost W R T p=Some C/\ ple C F.
Proof.
intros[K _]L found. destruct(K i p L)as[(C&P&E&W1&le&_)_].
rewrite found in W1;injection W1 as<-. exists C;auto.
Qed.
Lemma Ykpu s i p F:Ykoq W R T s ->lookup i(code s)=Some p ->any T=Some F ->exists C,wcost W R T p=Some C/\ ple C F.
Proof.
intros[K _]L found. destruct(K i p L)as[(C&P&E&W1&le&up)_].
exists C;split;[exact E|exact(ple_trans _ _ _ le(up F found))].
Qed.
Lemma Ykpv s i x y F:Ykoq W R T s ->lookup i(code s)=Some(Seq x y) ->raw T i=Some F ->exists C,wcost W R T y=Some C/\ ple C F.
Proof. intros[K _]L found. exact(proj2(K i _ L)x y F eq_refl found). Qed.
Lemma Ykpw s(regs:fmap N(word_loc a)) (dest:(N+N)%type)p F:Ykoq W R T s ->find_code dest regs(code s)=Some p ->target T dest=Some F ->exists C,wcost W R T p=Some C/\ ple C F.
Proof.
intros K. destruct dest as[i|reg];cbn[find_code target]; [apply Ykpt;exact K|].
destruct(FLOOKUP regs reg)as[[|loc k]|];try discriminate.
destruct(k=?0); [apply Ykpu;exact K|discriminate].
Qed.
End WeightedState.
Section WeightedInduction.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:stackSem.state a c ffi_t).
Variables(W:kinds a) (R:Z) (T:table).
Hypothesis pos: (0<=R)%Z.
Definition compound(p:prog a) :bool:=match p with|Seq _ _|If _ _ _ _ _|Loop _|Call _ _ _|RawCall _|JumpLower _ _ _=>true|_=>false end.
Hypothesis leaf:forall p s P,compound p=false ->wcost W R T p=Some P ->wcredited(Yqb W)R P(p,s).
Hypothesis seq:forall c1 c2 P Q s,wcredited(Yqb W)R P(c1,s) -> (forall u,evaluate(c1,s)=(None,u) ->wcredited(Yqb W)R Q(c2,u)) ->wcredited(Yqb W)R(pthen P Q) (Seq c1 c2,s).
Hypothesis cond:forall cmp r1 ri c1 c2 P Q s,wcredited(Yqb W)R P(c1,s) ->wcredited(Yqb W)R Q(c2,s) ->wcredited(Yqb W)R(Ykol W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop:forall c1 B P s,Ykom W R B=Some P ->wcredited(Yqb W)R B(c1,s) -> (forall res u,evaluate(c1,s)=(res,u) ->cont_loop res=true ->clock u<>0 ->wcredited(Yqb W)R P(Loop c1,dec_clock u)) ->wcredited(Yqb W)R P(Loop c1,s).
Hypothesis tail:forall dest F s, (forall p,find_code dest(regs s) (code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock s)) ->wcredited(Yqb W)R(Ykon R(Ykok W dest)F) (Call None dest None,s).
Hypothesis rawc:forall dest F s, (forall x y,lookup dest(code s)=Some(Seq x y) ->clock s<>0 ->wcredited(Yqb W)R F(y,dec_clock s)) ->wcredited(Yqb W)R(Ykon R(k_jump W)F) (RawCall dest,s).
Hypothesis lower:forall r1 r2 dest F s, (forall p,lookup dest(code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock s)) ->wcredited(Yqb W)R(Ykoo W R F) (JumpLower r1 r2 dest,s).
Hypothesis call:forall q lr l1 l2 dest h F Q H s, (forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) -> (forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Yqb W)R Q(q,u)) ->match h,H with|None,None=>True|Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Yqb W)R K(k,u) |_,_=>False end ->wcredited(Yqb W)R(Ykop W R dest F Q H) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Theorem Ykpx:forall(x:prog a*stackSem.state a c ffi_t)C,wcost W R T(fst x)=Some C ->Ykoq W R T(snd x) ->wcredited(Yqb W)R C x.
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros C E K;cbn[fst snd]in*.
assert(short:forall(q:prog a) (u:stackSem.state a c ffi_t)D,clock u<=clock s -> (psize q<psize p)%nat ->wcost W R T q=Some D ->Ykoq W R T u ->wcredited(Yqb W)R D(q,u)).
{ intros q u D le S. apply(IH(q,u)). destruct(N.eq_dec(clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert(early:forall(q:prog a) (u:stackSem.state a c ffi_t)D F,clock u<clock s ->wcost W R T q=Some D ->ple D F ->Ykoq W R T u ->wcredited(Yqb W)R F(q,u)).
{ intros q u D F lt D' le U. apply(Ykoj(Yqb W)R D F); [exact le|]. apply(IH(q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p;try(apply leaf; [reflexivity|exact E]).
all:cbn[wcost]in E.
- match type of E with context[target T ?d]=>set(dest:=d)in*end.
destruct o as[[q[lr[l1 l2]]]|].
+apply bind_some in E as(F&EF&E). apply bind_some in E as(Q&EQ&E).
assert(after_call:forall(p:prog a)res(u:stackSem.state a c ffi_t) (q':prog a)D,wcost W R T q'=Some D ->clock s<>0 ->evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) ->wcredited(Yqb W)R D(q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply Ykps;[exact Ev|exact K]].
pose proof(evaluate_clock _ _ _ _ Ev)as le;cbn[set_var set_regs dec_clock set_clock clock]in le;lia. }
assert(body:forall p,find_code dest(regs s \\ lr) (code s)=Some p ->clock s<>0 ->wcredited(Yqb W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))).
{ intros p L nz. destruct(Ykpw _ _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early; [cbn[set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as[[h[k1 k2]]|].
*apply bind_some in E as(H&EH&E). injection E as<-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
*injection E as<-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+destruct o0; [discriminate E|]. apply bind_some in E as(F&EF&E). injection E as<-. apply tail.
intros p L nz. destruct(Ykpw _ _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply seq.
+eapply short; [lia|cbn;lia|exact EP|exact K].
+intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply Ykps;eassumption].
- apply bind_some in E as(P&EP&E). apply bind_some in E as(Q&EQ&E). injection E as<-. apply cond;eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as(B&EB&E). apply(loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof(evaluate_clock _ _ _ _ Ev);cbn[dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change(Ykoq W R T u);eapply Ykps;eassumption.
- apply bind_some in E as(F&EF&E). injection E as<-. apply lower.
intros p L nz. destruct(Ykpt _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(F&EF&E). injection E as<-. apply rawc.
intros x y L nz. destruct(Ykpv _ _ _ _ _ _ _ _ K L EF)as(D&ED&le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End WeightedInduction.
  Theorem Ykpy {a c ffi_t} (W:kinds a)R T: (0<=R)%Z ->forall(x:prog a*stackSem.state a c ffi_t)C,wcost W R T(fst x)=Some C ->Ykoq W R T(snd x) ->wcredited(Yqb W)R C x.
Proof.
intro pos. apply Ykpx.
- intros p s P N E. apply(YkpS W R T); [exact pos| |exact E].
destruct p;try reflexivity;try discriminate N;discriminate E.
- intros;apply YkpT;assumption.
- intros;apply Ykpa;assumption.
- intros c1 B P s;apply Ykpe.
- intros;apply weigh_Call_none;assumption.
- intros;apply weigh_RawCall;assumption.
- intros;apply weigh_JumpLower;assumption.
- intros;apply Ykpr;assumption.
Qed.
End QdOS.
Module QdOT.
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
Import Qa3i QdNl QdNm QdOA QdOB QdNo QdNy QdOK QdOS.
Import ZArith FMapPositive.
Open Scope N_scope.
  Definition Ykpz(R:N) (d:table_data) (start B:N) :bool:=let top:= (Z.of_N B+Z.of_N R)%Z in match whole(YknL d)start with|None=>false|Some P=>(match p_halt P with None=>true|Some h=>(h<=?top)%Z end&&match p_return P with None=>true|Some b=>List.forallb(fun x:row=>match p_halt(snd(fst x))with None=>true|Some h=>(b+h<=?top)%Z end) (rows d)end)%bool end.
Section WeightedEntry.
Context {a:N} {c ffi_t:Type} (W:kinds a).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).
Variable(R:N) (d:table_data).
Lemma wsound p s C:Ykoq W(Z.of_N R) (YknL d)s ->wcost W(Z.of_N R) (YknL d)p=Some C ->wcredited(Yqb W) (Z.of_N R)C(p,s).
Proof. intros K E. exact(Ykpy W(Z.of_N R) (YknL d) (N2Z.is_nonneg R) (p,s)C E K). Qed.
Lemma Ykq0 i p s:Ykoq W(Z.of_N R) (YknL d)s ->lookup i(code s)=Some p ->exists P,whole(YknL d)i=Some P/\ wcredited(Yqb W) (Z.of_N R)P(p,dec_clock s) /\ wcredited(Yqb W) (Z.of_N R)P(p,s).
Proof.
intros H L. destruct(proj1 H _ _ L)as[(C&P&E&V&le&_)_]. exists P. split;[exact V|].
split; (eapply Ykoj;[exact le|]);apply wsound; [exact H|exact E|exact H|exact E].
Qed.
Theorem Ykq1 B start s1 r s2 t1 out:Ykoq W(Z.of_N R) (YknL d)s1 ->Ykpz R d start B=true ->evaluate(Call None(inl start)None,s1)=(r,s2) ->state_rel s1 t1 ->loc_to_pc start 0(labSem.code t1)=Some(pc t1) -> (halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\ (forall u:stackSem.state a c ffi_t,subspt(code s1) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\ ffi v=ffi u/\ clock v=clock u-1)) ->exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\ labSem.ffi t2=ffi s2/\ YJk(Yqb W) (labSem.set_clock ticks t1) <=R*(clock s1-clock s2)+B.
Proof.
intros table side He Hs Hpc finish. assert(Hr:r<>Some Error)by(intros ->;destruct finish as[F|(n&F&_)];discriminate).
pose proof He as He0.
rewrite evaluate_eqn in He. cbn[evaluate_body find_code]in He.
destruct(lookup start(code s1))as[prog|]eqn:El; [|injection He as<- <-;congruence].
replace(negb(bool_decide(@NONE(stackLang.prog a* (N*N)) =NONE)))with false in He by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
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
destruct(Ykq0 _ _ _ table El)as(P&HP&price&_).
destruct(price true res' s' start(stack_alloc.next_lab prog 2) [] []t1' Ep Hr Hto Hs1 Hca Hci Hev1)as(b&X&t2&Ch&bound&Hp). cbn[fst snd]in bound,Hp.
unfold Ykpz in side. rewrite HP in side. apply Bool.andb_true_iff in side as[halt_ok return_ok].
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
replace(negb(bool_decide(@NONE(stackLang.prog a* (N*N)) =NONE)))with false in Ett by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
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
assert(tab' :Ykoq W(Z.of_N R) (YknL d)s')by(eapply Ykps;[exact Ep|exact table]).
destruct(Ykq0 _ _ _ tab' El')as(Q&HQ&_&price').
destruct(price' true _ tt n(stack_alloc.next_lab prog' 2) [] []t2 Ep' Hne0 ltac:(discriminate)Hs2 Hca' Hci' Hev2)as(h&Y&t3&Dh&bound' &Hp'). cbn[fst snd]in bound',Hp'. cbn[charge]in Ch,Dh.
rewrite Ch in return_ok. destruct(Ykny _ _ _ HQ)as[G M].
pose proof(proj1(List.forallb_forall _ _)return_ok _ M)as top. cbn[fst snd]in top.
rewrite Dh in top. apply Z.leb_le in top. unfold spent in bound'.
change(clock tt=clock s'+1-1)in Ctt.
assert(same:clock tt=clock s')by lia. rewrite same,Z.sub_diag,Z.mul_0_r,Z.add_0_r in bound'.
cbn[wpost halt_view halt_word_view]in Hp'. destruct Hp' as[stop Hf'].
destruct(YkoL _ _ _ _ _ _ _ Hev stop)as(ck&exec&weigh).
replace(bool_decide((n2w 0:word a)=n2w 0))with true in exec by(symmetry;apply bool_decide_spec;reflexivity).
exists(labSem.clock t1-1+ck),t3. rewrite<-Ht1'. split; [exact exec|]. split; [rewrite Hf';exact Hfft|].
clear - bound bound' weigh top C Ec0. nia.
Qed.
  Theorem Ykq2 ds B start s1 r s2 t1 out:YkpO W(Z.of_N R)d ds=true ->Ykpz R d start B=true ->code s1=fromAList ds -> (forall i,FST(SND(compile_oracle s1 i))=[]) ->evaluate(Call None(inl start)None,s1)=(r,s2) ->state_rel s1 t1 ->loc_to_pc start 0(labSem.code t1)=Some(pc t1) -> (halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\ (forall u:stackSem.state a c ffi_t,subspt(code s1) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\ ffi v=ffi u/\ clock v=clock u-1)) ->exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\ labSem.ffi t2=ffi s2/\ YJk(Yqb W) (labSem.set_clock ticks t1) <=R*(clock s1-clock s2)+B.
Proof.
intros checked side code_ok empty. apply Ykq1; [split; [|exact empty]|exact side].
rewrite code_ok. exact(YkpQ _ _ _ _ checked).
Qed.
End WeightedEntry.
  End QdOT.
Module QdOU.
Import Base.
Import alist sptree.
Import ZArith.
Import QdNl QdNm QdNo QdOB QdOK QdOT QdOC.
Open Scope Z_scope.
  Definition guest_wdata:table_data:=mk_data[ (0%N,body(Some(-1070009)) (Some(-27691)) (Some(-3364)),None); (1%N,body None None(Some 4),None); (2%N,body None None(Some 4),None); (4%N,body(Some 8)None(Some 11),None); (5%N,body None(Some 9)None,None); (6%N,body(Some 16)None None,None); (64%N,body(Some(-1068314)) (Some(-25996)) (Some(-1669)),None); (65%N,body(Some(-1066632)) (Some(-24314)) (Some 13),None); (66%N,body None(Some(-7496)) (Some 12),None); (67%N,body(Some 24)None None,None); (68%N,body(Some(-7510)) (Some(-13106)) (Some 7),None); (69%N,body(Some 5)None None,None); (70%N,body(Some 7)None None,None); (71%N,body(Some(-7517)) (Some(-13111)) (Some 7),None); (72%N,body(Some 5)None None,None); (73%N,body(Some 7)None None,None); (74%N,body(Some(-7518)) (Some(-13111)) (Some 7),None); (75%N,body(Some 5)None None,None); (76%N,body(Some 7)None None,None); (77%N,body(Some(-15085))None None,None); (78%N,body(Some(-15086))None None,None); (79%N,body(Some(-5648))None None,None); (80%N,body(Some(-5653))None None,None); (81%N,body(Some 14)None None,None); (82%N,body(Some 30)None None,None); (83%N,body(Some 14)None None,None); (84%N,body(Some 38)None None,None); (85%N,body(Some(-3731))None None,None); (86%N,body(Some 12)None None,None); (87%N,body(Some(-7464))None(Some 15),None); (88%N,body(Some 12)None None,None); (89%N,body(Some(-5583))None(Some 7),None); (90%N,body(Some(-22561)) (Some(-15002)) (Some 7),None); (91%N,body(Some(-5657))None(Some(-3762)),None); (92%N,body(Some(-1885))None None,None); (93%N,body(Some(-1885))None None,None); (94%N,body(Some(-5648)) (Some(-13115)) (Some 7),None); (95%N,body(Some(-9390)) (Some(-16855)) (Some 13),None); (96%N,body(Some(-9391)) (Some(-16855)) (Some 13),None); (97%N,body(Some(-5654))None None,None); (98%N,body(Some(-3761)) (Some(-18726)) (Some 7),None); (99%N,body(Some 4)None None,None); (100%N,body(Some 1)None None,None); (101%N,body(Some(-1881))None None,None); (102%N,body(Some(-1880))None None,None); (103%N,body(Some(-1884))None None,None); (104%N,body(Some(-1878))None(Some 7),None); (105%N,body(Some(-1876))None None,Some(body(Some(-1876))None None)); (106%N,body(Some(-3769))None None,None); (107%N,body(Some(-5643))None None,None); (108%N,body(Some(-3769))None None,None); (109%N,body(Some(-5643))None None,None); (110%N,body(Some(-9380))None(Some 21),None); (111%N,body(Some 5)None None,None); (112%N,body(Some 5)None None,Some(body(Some 5)None None)); (113%N,body(Some 5)None None,Some(body(Some 5)None None)); (114%N,body(Some 5)None None,None); (115%N,body(Some 28)None None,None); (116%N,body(Some 27)None None,Some(body(Some 27)None None)); (117%N,body(Some 31)None None,Some(body(Some 31)None None)); (118%N,body(Some 35)None None,Some(body(Some 35)None None)); (119%N,body(Some 61)None None,None); (120%N,body(Some(-5558))None(Some 7),None); (121%N,body(Some(-58571))None(Some 22),None); (122%N,body(Some(-18817))None None,None); (123%N,body(Some(-5653))None None,None); (124%N,body(Some 49)None None,None); (125%N,body(Some 18)None None,Some(body(Some 18)None None)); (126%N,body(Some(-5651))None None,None); (127%N,body(Some(-7524))None(Some 7),None); (128%N,body(Some(-31868))None(Some 34),Some(body(Some(-31871))None(Some 31))); (129%N,body(Some(-1861)) (Some(-33756)) (Some 7),None); (130%N,body(Some(-5603)) (Some(-37496)) (Some 13),None); (131%N,body(Some(-5601)) (Some(-37496)) (Some 13),Some(body(Some(-5604)) (Some(-37499)) (Some 10))); (132%N,body(Some(-3735))None None,None); (133%N,body(Some(-1869)) (Some(-59940)) (Some 7),None); (134%N,body(Some(-1869)) (Some(-59940)) (Some 7),None); (135%N,body(Some(-1869)) (Some(-48731)) (Some 7),None); (136%N,body(Some(-1869)) (Some(-50566)) (Some 7),None); (137%N,body(Some(-22611))None None,Some(body(Some(-22611))None None)); (138%N,body(Some(-28236))None(Some 7),None); (139%N,body(Some(-31977))None(Some 13),None); (140%N,body(Some(-37597))None(Some 37),None); (141%N,body(Some(-1876))None None,None); (142%N,body(Some(-1876))None None,None); (143%N,body(Some(-3756))None(Some 7),None); (144%N,body(Some(-1875))None(Some 7),None); (145%N,body(Some(-1878))None(Some 7),None); (146%N,body(Some(-15071))None(Some 7),Some(body(Some(-15074))None(Some(-7522)))); (147%N,body(Some(-16697))None(Some 7),None); (148%N,body(Some(-41367))None(Some 18),None); (149%N,body(Some(-22500)) (Some(-16846)) (Some 14),None); (150%N,body(Some 45)None None,None); (151%N,body(Some 4581)None(Some 7),None); (152%N,body(Some(-5648))None(Some 7),None); (153%N,body(Some(-71581))None(Some 21),None); (154%N,body(Some 7475)None(Some 7),None); (155%N,body(Some(-33566)) (Some(-16846)) (Some 14),None); (156%N,body(Some(-5538))None(Some 7),None); (157%N,body(Some(-18709))None(Some 7),None); (158%N,body(Some(-88324))None(Some 24),None); (159%N,body None(Some(-1875))None,None); (160%N,body(Some(-15076)) (Some(-13145)) (Some 7),None); (161%N,body(Some(-5645)) (Some(-7493)) (Some 7),None); (162%N,body(Some(-13157)) (Some(-11232)) (Some 14),None); (163%N,body(Some(-5645)) (Some(-7493)) (Some 7),None); (164%N,body(Some(-5644)) (Some(-16868)) (Some 7),None); (165%N,body(Some(-16868)) (Some(-24343)) (Some 15),None); (166%N,body(Some(-13156)) (Some(-11232)) (Some 14),None); (167%N,body(Some(-5647)) (Some(-18730)) (Some 7),None); (168%N,body(Some(-1877)) (Some(-26309)) (Some 7),None); (169%N,body(Some(-26300)) (Some(-22469)) (Some 15),None); (170%N,body(Some(-18843)) (Some(-7495)) (Some 7),None); (171%N,body(Some(-18838)) (Some(-13147)) (Some 7),None); (172%N,body(Some(-5656))None None,None); (173%N,body(Some(-5656))None None,None); (174%N,body(Some(-1877))None(Some 7),None); (175%N,body(Some(-1878))None(Some 7),None); (176%N,body(Some(-3762))None(Some 7),None); (177%N,body(Some(-1877))None(Some 7),None); (178%N,body(Some(-3761))None(Some(-1877)),None); (179%N,body(Some(-7531))None(Some 7),None); (180%N,body(Some(-3764))None(Some(-1879)),None); (181%N,body(Some(-1878))None(Some 7),None); (182%N,body(Some(-48749)) (Some(-16841)) (Some 17),None); (183%N,body(Some(-48781)) (Some(-16846)) (Some 17),None); (184%N,body(Some(-5656))None None,None); (185%N,body(Some(-5653))None None,None); (186%N,body(Some(-11275))None(Some 15),None); (187%N,body(Some(-11276))None(Some 15),None); (188%N,body(Some(-1872)) (Some(-26224)) (Some 7),None); (189%N,body(Some(-24410)) (Some(-29960)) (Some 16),None); (190%N,body(Some(-5597)) (Some(-29960)) (Some 15),None); (191%N,body(Some(-90208)) (Some(-16832)) (Some 25),None); (192%N,body(Some(-24411)) (Some(-44969)) (Some 20),None); (193%N,body(Some(-11270))None(Some 19),None); (194%N,body(Some(-5646))None(Some 7),None); (195%N,body(Some 2)None None,None); (196%N,body(Some 2)None None,None); (197%N,body(Some(-1878))None None,None); (198%N,body(Some(-16894)) (Some(-16834)) (Some 23),None); (199%N,body(Some(-120304)) (Some(-16839)) (Some 20),None); (200%N,body(Some(-120336)) (Some(-16844)) (Some 20),None); (201%N,body(Some 2)None None,None); (202%N,body(Some(-7446))None(Some 13),None); (203%N,body(Some(-14982))None(Some 21),None); (204%N,body(Some(-7496))None(Some 17),None); (205%N,body(Some(-11226))None(Some 26),Some(body(Some(-11229))None(Some 23))); (206%N,body(Some(-2386))None(Some 7),None); (207%N,body(Some(-2811))None(Some(-4709)),None); (208%N,body(Some(-5630))None(Some 7),None); (209%N,body(Some(-7507))None(Some(-1870)),None); (210%N,body(Some(-7487))None(Some 21),None); (211%N,body(Some(-1869))None(Some 7),None); (212%N,body(Some(-14966))None(Some 25),None); (213%N,body(Some(-9364))None(Some(-1856)),None); (214%N,body(Some(-7506))None(Some(-1869)),None); (215%N,body(Some(-3741)) (Some(-52438)) (Some(-1865)),None); (216%N,body(Some(-3741)) (Some(-50603)) (Some(-1865)),None); (217%N,body(Some(-5630)) (Some(-61797)) (Some 7),None); (218%N,body(Some(-7502)) (Some(-63669)) (Some(-1865)),None); (219%N,body(Some(-9359))None(Some(-1851)),None); (220%N,body(Some 28)None None,None); (221%N,body(Some 20)None None,None); (222%N,body(Some(-3761))None None,None); (223%N,body(Some(-7496))None(Some 23),None); (224%N,body(Some(-11201))None(Some 34),None); (225%N,body(Some(-7494))None(Some 25),None); (226%N,body(Some(-41319))None(Some 26),None); (227%N,body(Some(-75125)) (Some(-97572)) (Some 42),None); (228%N,body(Some(-7493))None(Some 23),None); (229%N,body(Some(-34160))None(Some 21),None); (230%N,body(Some(-7462))None(Some 7),None); (231%N,body(Some(-7488)) (Some(-61888)) (Some 28),None); (232%N,body(Some(-129635)) (Some(-20587)) (Some 15),None); (233%N,body(Some(-3763)) (Some(-24335)) (Some 7),None); (234%N,body(Some(-1875)) (Some(-20615)) (Some 7),None); (235%N,body(Some(-45132)) (Some(-48783)) (Some 18),None); (236%N,body(Some(-26294))None(Some 23),None); (237%N,body(Some(-78954)) (Some(-20587)) (Some 16),None); (238%N,body(Some(-112736)) (Some(-24323)) (Some 16),None); (239%N,body(Some(-176606)) (Some(-24312)) (Some 16),None); (240%N,body(Some(-122192)) (Some(-20585)) (Some 16),None); (241%N,body(Some(-48903)) (Some(-16838)) (Some 20),None); (242%N,body(Some(-39539)) (Some(-28085)) (Some 7),None); (243%N,body(Some(-139044)) (Some(-24313)) (Some 17),None); (244%N,body(Some(-37656))None(Some 18),None); (245%N,body None(Some(-1875))None,None); (246%N,body(Some(-1877))None(Some 6),None); (247%N,body(Some(-22480))None(Some 14),None); (248%N,body(Some(-3762)) (Some(-13155)) (Some 7),None); (249%N,body(Some(-346896)) (Some(-16896)) (Some 13),None); (250%N,body(Some(-1878)) (Some(-16930)) (Some 7),None); (251%N,body(Some(-1876)) (Some(-11266)) (Some 7),None); (252%N,body(Some(-16931)) (Some(-16855)) (Some 14),None); (253%N,body(Some(-50357)) (Some(-7497)) (Some 7),None); (254%N,body(Some(-129589)) (Some(-7495)) (Some 7),None); (255%N,body(Some(-11268)) (Some(-14998)) (Some 17),None); (256%N,body(Some(-309304)) (Some(-7496)) (Some 7),Some(body(Some(-309307)) (Some(-7499)) (Some(-1871)))); (257%N,body(Some(-235102)) (Some(-20587)) (Some 15),None); (258%N,body(Some(-78915)) (Some(-52520)) (Some 15),None); (259%N,body(Some(-1235131)) (Some(-20585)) (Some 17),None); (260%N,body(Some(-255813)) (Some(-20587)) (Some 15),None); (261%N,body(Some(-195583)) (Some(-20587)) (Some 15),None); (262%N,body(Some(-197465)) (Some(-20587)) (Some 15),None); (263%N,body(Some(-214412)) (Some(-20587)) (Some 15),None); (264%N,body(Some(-154182)) (Some(-20587)) (Some 15),None); (265%N,body(Some(-140859)) (Some(-20574)) (Some 18),None); (266%N,body(Some(-867678)) (Some(-20587)) (Some 15),None); (267%N,body(Some(-2313223)) (Some(-20587)) (Some 15),None); (268%N,body(Some(-30020))None(Some 19),None); (269%N,body(Some(-20695)) (Some(-11227)) (Some 18),None); (270%N,body(Some(-33864)) (Some(-14962)) (Some 16),None); (271%N,body(Some(-47030)) (Some(-14968)) (Some 13),None); (272%N,body(Some(-16928)) (Some(-11227)) (Some 18),None); (273%N,body(Some(-13155)) (Some(-11229)) (Some 17),None); (274%N,body(Some(-738699)) (Some(-14973)) (Some 13),None); (275%N,body(Some(-71344)) (Some(-20577)) (Some 18),None); (276%N,body(Some(-311487)) (Some(-16843)) (Some 16),None); (277%N,body(Some(-414784)) (Some(-24323)) (Some 15),None); (278%N,body(Some(-37584)) (Some(-3755)) (Some 7),None); (279%N,body(Some(-41091)) (Some(-72982)) (Some 17),None); (280%N,body(Some(-44829)) (Some(-76718)) (Some 17),None); (281%N,body(Some(-1871)) (Some(-84216)) (Some 7),None); (282%N,body(Some(-15010)) (Some(-20588)) (Some 18),None); (283%N,body(Some(-24391)) (Some(-22497)) (Some 20),None); (284%N,body(Some(-1875)) (Some(-20615)) (Some 7),None); (285%N,body(Some(-643991)) (Some(-3754)) (Some 7),None); (286%N,body None(Some(-1875))None,None); (287%N,body(Some(-240400)) (Some(-16846)) (Some 14),None); (288%N,body(Some(-11316))None None,None); (289%N,body(Some(-33828)) (Some(-7495)) (Some 7),None); (290%N,body(Some(-9419))None None,None); (291%N,body(Some(-11273))None(Some 19),None); (292%N,body(Some(-48906)) (Some(-16839)) (Some 19),None); (293%N,body(Some(-63797)) (Some(-26230)) (Some 7),None); (294%N,body(Some(-16899))None(Some 13),None); (295%N,body(Some(-11238)) (Some(-16842)) (Some 16),None); (296%N,body(Some(-11223)) (Some(-16836)) (Some 19),Some(body(Some(-11226)) (Some(-16839)) (Some 16))); (297%N,body(Some(-11227)) (Some(-16838)) (Some 18),Some(body(Some(-11230)) (Some(-16841)) (Some 15))); (298%N,body(Some(-30082)) (Some(-16846)) (Some 14),None); (299%N,body(Some 11)None None,None); (300%N,body(Some(-13137)) (Some(-11211)) (Some 24),None); (301%N,body(Some(-20657)) (Some(-14961)) (Some 23),None); (302%N,body(Some(-5636)) (Some(-22450)) (Some 7),None); (303%N,body(Some(-9379)) (Some(-26185)) (Some 14),None); (304%N,body(Some(-20599)) (Some(-33658)) (Some 16),None); (305%N,body(Some(-11264)) (Some(-41299)) (Some 22),None); (306%N,body(Some(-5644)) (Some(-11256)) (Some 7),Some(body(Some(-5647)) (Some(-11259)) (Some(-5635)))); (307%N,body(Some(-24465)) (Some(-30077)) (Some 21),None); (308%N,body(Some(-11243)) (Some(-16840)) (Some 17),Some(body(Some(-11246)) (Some(-16843)) (Some 14))); (309%N,body(Some(-30023)) (Some(-35620)) (Some 14),None); (310%N,body(Some(-30080)) (Some(-20614)) (Some 7),None); (311%N,body(Some(-50683)) (Some(-28088)) (Some 16),None); (312%N,body(Some(-41338)) (Some(-20569)) (Some 21),None); (313%N,body(Some(-13131)) (Some(-43070)) (Some 7),None); (314%N,body(Some(-45100)) (Some(-20566)) (Some 24),None); (315%N,body(Some(-5640)) (Some(-13121)) (Some 7),None); (316%N,body(Some(-18842)) (Some(-15032)) (Some 7),None); (317%N,body(Some(-1878)) (Some(-15035)) (Some 7),None); (318%N,body(Some(-11292)) (Some(-13132)) (Some 7),None); (319%N,body(Some(-22510)) (Some(-20603)) (Some 17),None); (320%N,body(Some(-50733)) (Some(-24349)) (Some 16),None); (321%N,body(Some(-3754)) (Some(-18717)) (Some 7),None); (322%N,body(Some(-50705)) (Some(-20652)) (Some 7),None); (323%N,body(Some(-1882))None None,None); (324%N,body(Some(-31895)) (Some(-20593)) (Some 14),None); (325%N,body(Some(-1877)) (Some(-11268)) (Some 7),None); (326%N,body(Some(-13186))None(Some(-5648)),None); (327%N,body(Some(-1878)) (Some(-15040)) (Some 7),None); (328%N,body(Some(-1878)) (Some(-11269)) (Some 7),None); (329%N,body(Some(-1876)) (Some(-15040)) (Some 7),None); (330%N,body(Some(-1878)) (Some(-18778)) (Some 7),None); (331%N,body(Some(-20706)) (Some(-26288)) (Some 7),None); (332%N,body(Some(-52574)) (Some(-24319)) (Some 16),None); (333%N,body(Some(-140932)) (Some(-14958)) (Some 26),None); (334%N,body(Some(-71058))None(Some 26),None); (335%N,body(Some(-20695)) (Some(-11227)) (Some 18),None); (336%N,body(Some(-47057)) (Some(-14967)) (Some 13),None); (337%N,body(Some(-33860)) (Some(-14959)) (Some 17),None); (338%N,body(Some(-13155)) (Some(-11229)) (Some 17),None); (339%N,body(Some(-16928)) (Some(-11227)) (Some 18),None); (340%N,body(Some(-15041)) (Some(-11229)) (Some 17),None); (341%N,body(Some(-13155)) (Some(-11229)) (Some 17),None); (342%N,body(Some(-46947)) (Some(-26208)) (Some 15),None); (343%N,body(Some(-46952)) (Some(-26208)) (Some 15),None); (344%N,body(Some(-46947)) (Some(-26208)) (Some 15),None); (345%N,body(Some(-498411)) (Some(-3755)) (Some 7),None); (346%N,body(Some(-502155)) (Some(-7493)) (Some 13),None); (347%N,body(Some 2)None None,None); (348%N,body(Some 6)None None,None); (349%N,body(Some 2)None None,None); (350%N,body(Some 6)None None,None); (351%N,body(Some 4)None None,None); (352%N,body(Some 6)None None,None); (353%N,body(Some 6)None None,None); (354%N,body(Some(-1882))None None,None); (355%N,body(Some 2)None None,None); (356%N,body(Some 3)None None,None); (357%N,body(Some(-71344)) (Some(-20577)) (Some 18),None); (358%N,body(Some(-37602))None(Some 14),None); (359%N,body(Some(-1881))None(Some(-5649)),None); (360%N,body(Some(-5647))None(Some 7),None); (361%N,body(Some(-22542))None(Some 18),None); (362%N,body(Some(-13145))None(Some 24),None); (363%N,body(Some(-135269))None(Some 19),None); (364%N,body(Some(-5647))None(Some 7),None); (365%N,body(Some(-22542)) (Some(-191487)) (Some 18),None); (366%N,body(Some(-18767))None(Some 17),None); (367%N,body(Some(-322935)) (Some(-39359)) (Some 16),None); (368%N,body(Some(-324819)) (Some(-41243)) (Some(-1868)),None); (369%N,body(Some(-92063))None(Some 17),None); (370%N,body(Some(-426226)) (Some(-46833)) (Some 17),None); (371%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None); (372%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None); (373%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None); (374%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None); (375%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None); (376%N,body(Some(-428109)) (Some(-48716)) (Some(-1866)),None); (377%N,body(Some(-1876)) (Some(-22565)) (Some 7),None); (378%N,body(Some(-75195)) (Some(-9359)) (Some 35),None); (379%N,body(Some(-112669)) (Some(-20583)) (Some 16),None); (380%N,body(Some(-129635)) (Some(-20587)) (Some 15),None); (381%N,body(Some(-274155)) (Some(-26210)) (Some 15),None); (382%N,body(Some(-268524)) (Some(-20581)) (Some 16),None); (383%N,body(Some(-5654))None None,None); (384%N,body(Some(-26279))None(Some 21),None); (385%N,body(Some(-65810)) (Some(-33776)) (Some 14),None); (386%N,body(Some(-479906)) (Some(-16839)) (Some 18),None); (387%N,body(Some(-431168)) (Some(-16846)) (Some 14),None); (388%N,body(Some(-77003)) (Some(-28136)) (Some 16),None); (389%N,body(Some(-16900)) (Some(-31909)) (Some 15),None); (390%N,body(Some 5)None None,None); (391%N,body(Some(-5647)) (Some(-54350)) (Some 7),None); (392%N,body(Some(-37646))None(Some 21),None); (393%N,body(Some(-11224)) (Some(-16832)) (Some 21),None); (394%N,body(Some(-14957)) (Some(-20563)) (Some 22),None); (395%N,body(Some(-30080)) (Some(-16843)) (Some 16),None); (396%N,body(Some(-28147)) (Some(-48702)) (Some 20),None); (397%N,body(Some(-139008)) (Some(-20588)) (Some 14),None); (398%N,body(Some(-144635)) (Some(-24328)) (Some 13),None); (399%N,body(Some(-150259)) (Some(-28068)) (Some 13),None); (400%N,body(Some(-16893)) (Some(-63818)) (Some 21),None); (401%N,body(Some(-165272)) (Some(-31808)) (Some 14),None); (402%N,body(Some(-11267)) (Some(-37559)) (Some 19),None); (403%N,body(Some(-165278)) (Some(-31809)) (Some 13),None); (404%N,body(Some(-45048)) (Some(-48701)) (Some 21),None); (405%N,body(Some(-52561)) (Some(-52442)) (Some 13),None); (406%N,body(Some(-45048)) (Some(-48701)) (Some 21),None); (407%N,body(Some(-52561)) (Some(-52442)) (Some 13),None); (408%N,body(Some(-11265)) (Some(-140831)) (Some 21),None); (409%N,body(Some(-16898))None(Some 14),None); (410%N,body(Some(-92060)) (Some(-90096)) (Some 15),None); (411%N,body(Some(-16889)) (Some(-95634)) (Some 22),None); (412%N,body(Some(-58289))None(Some 13),None); (413%N,body(Some(-50675)) (Some(-52441)) (Some 13),None); (414%N,body(Some(-18778)) (Some(-90012)) (Some 20),None); (415%N,body(Some(-58186)) (Some(-56181)) (Some 14),None); (416%N,body(Some(-1877))None(Some 7),None); (417%N,body(Some(-50675)) (Some(-52441)) (Some 13),None); (418%N,body(Some(-50675)) (Some(-52441)) (Some 13),None); (419%N,body(Some(-80739)) (Some(-31869)) (Some 20),None); (420%N,body(Some(-163342)) (Some(-52435)) (Some 19),None); (421%N,body(Some(-16892)) (Some(-60086)) (Some 21),None); (422%N,body(Some(-105121)) (Some(-56248)) (Some 14),None); (423%N,body(Some(-93873)) (Some(-35605)) (Some 15),None); (424%N,body(Some(-208385)) (Some(-63825)) (Some 14),None); (425%N,body(Some(-28147)) (Some(-48702)) (Some 20),None); (426%N,body(Some(-69532)) (Some(-67626)) (Some 17),None); (427%N,body(Some(-394175)) (Some(-56173)) (Some 19),None); (428%N,body(Some(-191454)) (Some(-56178)) (Some 18),None); (429%N,body(Some(-187740)) (Some(-56178)) (Some 18),None); (430%N,body(Some(-187750)) (Some(-56182)) (Some 14),None); (431%N,body(Some(-304231)) (Some(-16840)) (Some 18),None); (432%N,body(Some(-5647)) (Some(-59978)) (Some 7),None); (433%N,body(Some(-52597)) (Some(-63712)) (Some 20),None); (434%N,body(Some(-3760))None None,None); (435%N,body(Some(-22493)) (Some(-16841)) (Some 17),None); (436%N,body(Some(-22509)) (Some(-16846)) (Some 17),None); (437%N,body(Some(-3755)) (Some(-18716)) (Some 7),None); (438%N,body(Some(-168719)) (Some(-20580)) (Some 15),None); (439%N,body(Some(-16896)) (Some(-35636)) (Some 19),None); (440%N,body(Some(-5637)) (Some(-28108)) (Some 7),None); (441%N,body(Some(-48793)) (Some(-39370)) (Some 19),None); (442%N,body(Some(-48796)) (Some(-39375)) (Some 14),None); (443%N,body(Some(-30002)) (Some(-39365)) (Some 18),None); (444%N,body(Some(-30052)) (Some(-39370)) (Some 16),None); (445%N,body(Some(-30011)) (Some(-39371)) (Some 16),None); (446%N,body(Some(-20639)) (Some(-39376)) (Some 13),None); (447%N,body(Some(-16894)) (Some(-71228)) (Some 20),None); (448%N,body(Some(-22511)) (Some(-76848)) (Some 22),None); (449%N,body(Some(-46932)) (Some(-86313)) (Some 21),None); (450%N,body(Some(-65755)) (Some(-110747)) (Some 23),None); (451%N,body(Some(-5646))None(Some 7),None); (452%N,body(Some(-16890))None(Some 22),None); (453%N,body(Some(-16893))None(Some 21),None); (454%N,body(Some(-11295)) (Some(-101322)) (Some 7),None); (455%N,body(Some(-71386)) (Some(-82498)) (Some 13),None); (456%N,body(Some(-3767))None None,None); (457%N,body(Some(-1878)) (Some(-24345)) (Some 7),None); (458%N,body(Some(-26256)) (Some(-20573)) (Some 14),None); (459%N,body(Some(-324974)) (Some(-35549)) (Some 22),None); (460%N,body(Some(-86384)) (Some(-28147)) (Some 7),None); (461%N,body(Some(-22554)) (Some(-22543)) (Some 7),None); (462%N,body(Some(-1880))None None,None); (463%N,body(Some(-1883))None None,None); (464%N,body(Some(-1879))None(Some 7),None); (465%N,body(Some(-5621))None(Some 13),None); (466%N,body(Some(-22378))None(Some 23),None); (467%N,body(Some(-18812))None(Some 14),None); (468%N,body(Some(-1882))None None,None); (469%N,body(Some(-3767)) (Some(-3755))None,None); (470%N,body(Some(-3758)) (Some(-3754))None,None); (471%N,body(Some(-1871)) (Some(-15036)) (Some 7),None); (472%N,body(Some(-5600))None(Some 20),None); (473%N,body(Some 7)None None,None); (474%N,body(Some 20)None None,None); (475%N,body(Some(-3755)) (Some(-3754))None,None); (476%N,body(Some(-7517)) (Some(-5635)) (Some 7),None); (477%N,body(Some(-11257)) (Some(-9372)) (Some 16),None); (478%N,body(Some(-15027)) (Some(-11256)) (Some 7),None); (479%N,body(Some(-14934))None(Some 13),None); (480%N,body(Some(-7484))None(Some 25),None); (481%N,body(Some(-13095))None(Some 21),None); (482%N,body(Some(-1878)) (Some(-26260)) (Some 7),None); (483%N,body(Some(-29981)) (Some(-24347)) (Some 22),None); (484%N,body(Some(-22597))None(Some 7),None); (485%N,body(Some(-35738)) (Some(-16844)) (Some 20),None); (486%N,body(Some(-1880))None None,None); (487%N,body(Some(-30084)) (Some(-16846)) (Some 14),None); (488%N,body(Some(-30092)) (Some(-16851)) (Some 14),None); (489%N,body(Some(-185796)) (Some(-24338)) (Some 14),None); (490%N,body(Some 9)None None,None); (491%N,body(Some 6)None None,None); (492%N,body(Some(-3765)) (Some(-3753))None,None); (493%N,body(Some(-15012))None(Some 19),None); (494%N,body(Some(-28147)) (Some(-48702)) (Some 20),None); (495%N,body(Some(-20639))None(Some 13),None); (496%N,body(Some(-3764)) (Some(-54326)) (Some 7),None); (497%N,body(Some(-41224)) (Some(-7495)) (Some 13),None); (498%N,body(Some(-46809)) (Some(-7495)) (Some 13),None); (499%N,body(Some(-41220)) (Some(-7495)) (Some 13),None); (500%N,body(Some(-46854)) (Some(-7495)) (Some 13),None); (501%N,body(Some(-43120)) (Some(-7495)) (Some 13),None); (502%N,body(Some(-46852)) (Some(-7495)) (Some 13),None); (503%N,body(Some(-43120)) (Some(-7495)) (Some 13),None); (504%N,body(Some(-50617)) (Some(-7495)) (Some 13),None); (505%N,body(Some(-50617)) (Some(-7495)) (Some 13),None); (506%N,body(Some(-114571)) (Some(-7495)) (Some 13),None); (507%N,body(Some(-48749)) (Some(-7495)) (Some 13),None); (508%N,body(Some(-52530)) (Some(-7495)) (Some 13),None); (509%N,body(Some(-54404)) (Some(-7495)) (Some 13),None); (510%N,body(Some(-52530)) (Some(-7495)) (Some 13),None); (511%N,body(Some(-54404)) (Some(-7495)) (Some 13),None); (512%N,body(Some(-50637)) (Some(-7495)) (Some 13),None); (513%N,body(Some(-43144)) (Some(-7495)) (Some 13),None); (514%N,body(Some(-37499)) (Some(-7495)) (Some 13),None); (515%N,body(Some(-37499)) (Some(-7495)) (Some 13),None); (516%N,body(Some(-37499)) (Some(-7495)) (Some 13),None); (517%N,body(Some(-30002)) (Some(-7495)) (Some 13),None); (518%N,body(Some(-52490)) (Some(-7495)) (Some 13),None); (519%N,body(Some(-48750)) (Some(-7495)) (Some 13),None); (520%N,body(Some(-48750)) (Some(-7495)) (Some 13),None); (521%N,body(Some(-50630)) (Some(-7495)) (Some 13),None); (522%N,body(Some(-65729)) (Some(-7495)) (Some 13),None); (523%N,body(Some(-210213)) (Some(-7495)) (Some 13),None); (524%N,body(Some(-3726))None(Some 21),None); (525%N,body(Some(-24392)) (Some(-7495)) (Some 13),None); (526%N,body(Some(-33739)) (Some(-7495)) (Some 13),None); (527%N,body(Some(-26244)) (Some(-7494)) (Some 14),None); (528%N,body(Some(-26244)) (Some(-7494)) (Some 14),None); (529%N,body(Some(-11241)) (Some(-7494)) (Some 14),None); (530%N,body(Some(-78507)) (Some(-7495)) (Some 13),None); (531%N,body(Some(-58073)) (Some(-7495)) (Some 13),None); (532%N,body(Some(-80663)) (Some(-7495)) (Some 13),None); (533%N,body(Some(-26244)) (Some(-7494)) (Some 14),None); (534%N,body(Some(-80551)) (Some(-7495)) (Some 13),None); (535%N,body(Some(-18747)) (Some(-7495)) (Some 13),None); (536%N,body(Some(-90163)) (Some(-9377)) (Some 7),None); (537%N,body(Some(-26265)) (Some(-7491)) (Some 16),None); (538%N,body(Some 31)None None,None); (539%N,body(Some(-18726)) (Some(-7491)) (Some 16),None); (540%N,body(Some(-1874))None None,None); (541%N,body(Some(-5645)) (Some(-9410))None,None); (542%N,body(Some(-41287)) (Some(-7494)) (Some 14),None); (543%N,body(Some(-33746)) (Some(-7494)) (Some 14),None); (544%N,body(Some(-43174)) (Some(-7494)) (Some 14),None); (545%N,body(Some(-7491)) (Some(-22451)) (Some 17),None); (546%N,body(Some(-178221)) (Some(-7494)) (Some 14),None); (547%N,body(Some(-56409))None(Some 13),None); (548%N,body(Some(-69544)) (Some(-90099)) (Some 13),None); (549%N,body(Some(-210185)) (Some(-7495)) (Some 13),None); (550%N,body(Some(-504894)) (Some(-7494)) (Some 13),None); (551%N,body(Some(-112479)) (Some(-7495)) (Some 13),None); (552%N,body(Some(-127465)) (Some(-7494)) (Some 13),None); (553%N,body(Some(-45064)) (Some(-7494)) (Some 14),None); (554%N,body(Some(-144343)) (Some(-7495)) (Some 13),None); (555%N,body(Some(-45063)) (Some(-7494)) (Some 14),None); (556%N,body(Some(-45064)) (Some(-7494)) (Some 14),None); (557%N,body(Some(-22500)) (Some(-7494)) (Some 14),None); (558%N,body(Some(-99522)) (Some(-7495)) (Some 13),None); (559%N,body(Some(-26243)) (Some(-7494)) (Some 14),None); (560%N,body(Some(-74944)) (Some(-7492)) (Some 16),None); (561%N,body(Some(-78679)) (Some(-11224)) (Some 21),None); (562%N,body(Some(-26244)) (Some(-7494)) (Some 14),None); (563%N,body(Some(-78680)) (Some(-11225)) (Some 20),None); (564%N,body(Some(-22499)) (Some(-7494)) (Some 14),None); (565%N,body(Some(-71315)) (Some(-56181)) (Some 14),None); (566%N,body(Some(-166841)) (Some(-7495)) (Some 13),None); (567%N,body(Some(-215532)) (Some(-7495)) (Some 13),None); (568%N,body(Some(-26244)) (Some(-7494)) (Some 14),None); (569%N,body(Some(-89975)) (Some(-7495)) (Some 13),None); (570%N,body(Some(-153740)) (Some(-7495)) (Some 13),None); (571%N,body(Some(-78810)) (Some(-7494)) (Some 14),None); (572%N,body(Some 7)None None,None); (573%N,body(Some(-26248)) (Some(-7494)) (Some 14),None); (574%N,body(Some(-39392)) (Some(-7495)) (Some 13),None); (575%N,body(Some(-74829)) (Some(-7494)) (Some 14),None); (576%N,body(Some(-46897)) (Some(-7495)) (Some 13),None); (577%N,body(Some(-48812)) (Some(-7494)) (Some 14),None); (578%N,body(Some(-29991)) (Some(-7494)) (Some 14),None); (579%N,body(Some(-29991)) (Some(-7494)) (Some 14),None); (580%N,body(Some(-29991)) (Some(-7494)) (Some 14),None); (581%N,body(Some(-29991)) (Some(-7494)) (Some 14),None); (582%N,body(Some(-45070)) (Some(-7494)) (Some 14),None); (583%N,body(Some(-29991)) (Some(-7494)) (Some 14),None); (584%N,body(Some(-221538)) (Some(-20587)) (Some 14),None); (585%N,body(Some(-7496)) (Some(-26235)) (Some 24),None); (586%N,body(Some(-50552)) (Some(-7494)) (Some 14),None); (587%N,body None(Some(-7494)) (Some 14),None); (588%N,body(Some(-699984)) (Some(-7493)) (Some 14),None); (589%N,body(Some(-7506))None(Some 15),None); (590%N,body(Some(-7529)) (Some(-73160)) (Some 7),None); (591%N,body(Some(-82567)) (Some(-59920)) (Some 15),None); (592%N,body(Some(-76961)) (Some(-56176)) (Some 17),None); (593%N,body(Some(-148174)) (Some(-20568)) (Some 26),None); (594%N,body(Some(-67576)) (Some(-58060)) (Some 7),None); (595%N,body(Some(-13122)) (Some(-16888)) (Some 7),None); (596%N,body(Some(-219608)) (Some(-28071)) (Some 21),None); (597%N,body(Some(-7477))None(Some 15),None); (598%N,body(Some(-7527)) (Some(-41288)) (Some 7),None); (599%N,body(Some(-15032)) (Some(-45024)) (Some 16),None); (600%N,body(Some(-3760)) (Some(-59967)) (Some 7),None); (601%N,body(Some(-69382)) (Some(-13116)) (Some 7),None); (602%N,body(Some(-5650)) (Some(-30039)) (Some 7),None); (603%N,body(Some(-253375)) (Some(-7516)) (Some 7),None); (604%N,body(Some 18)None None,None); (605%N,body(Some(-75082)) (Some(-26185)) (Some 7),None); (606%N,body(Some(-262797)) (Some(-3754)) (Some 7),None); (607%N,body(Some(-368079)) (Some(-5637)) (Some 7),None); (608%N,body(Some(-527471)) (Some(-67563)) (Some 15),None); (609%N,body(Some 23)None None,None); (610%N,body(Some(-22498)) (Some(-37407)) (Some 15),None); (611%N,body(Some(-18777))None(Some 18),None); (612%N,body(Some(-37511)) (Some(-20549)) (Some 37),None); (613%N,body(Some(-1862)) (Some(-22492)) (Some 7),None); (614%N,body(Some(-169018)) (Some(-20584)) (Some 17),None); (615%N,body(Some(-270602)) (Some(-20582)) (Some 19),None); (616%N,body(Some(-91943)) (Some(-3753)) (Some 7),None); (617%N,body(Some(-420364)) (Some(-7493)) (Some 14),None); (618%N,body(Some(-504765)) (Some(-7493)) (Some 14),None); (619%N,body(Some(-22465)) (Some(-20580)) (Some 40),None); (620%N,body(Some(-22547))None(Some 18),None); (621%N,body(Some(-459503)) (Some(-7494)) (Some 14),None); (622%N,body(Some(-442493)) (Some(-7494)) (Some 14),None); (623%N,body(Some(-389807)) (Some(-7494)) (Some 14),None); (624%N,body(Some(-389812)) (Some(-7494)) (Some 14),None); (625%N,body(Some(-95762)) (Some(-16843)) (Some 17),None); (626%N,body(Some(-1875)) (Some(-20614)) (Some 7),None); (627%N,body(Some(-1881))None None,None); (628%N,body(Some(-1882))None None,None); (629%N,body(Some(-1881))None None,None); (630%N,body(Some(-11219))None(Some 7),None); (631%N,body(Some(-82614))None(Some 7),None); (632%N,body(Some(-1875)) (Some(-20614)) (Some 7),None); (633%N,body(Some 44)None None,None); (634%N,body(Some(-52701))None(Some 27),None); (635%N,body(Some(-11314))None None,None); (636%N,body(Some(-5656))None None,None); (637%N,body(Some(-11312))None None,None); (638%N,body(Some(-7521))None(Some 7),None); (639%N,body(Some(-24422))None(Some 21),None); (640%N,body(Some(-5650))None(Some 7),None); (641%N,body(Some(-63886)) (Some(-20573)) (Some 21),None); (642%N,body(Some(-7440))None(Some 14),None); (643%N,body(Some(-14980))None(Some 22),None); (644%N,body(Some(-11215))None(Some 32),Some(body(Some(-11218))None(Some 29))); (645%N,body(Some(-23021))None(Some 7),None); (646%N,body(Some(-23449))None(Some 7),None); (647%N,body(Some(-9359))None(Some(-1851)),None); (648%N,body(Some 28)None None,None); (649%N,body(Some 20)None None,None); (650%N,body(Some(-7495))None(Some 24),None); (651%N,body(Some(-11199))None(Some 35),None); (652%N,body(Some(-78891))None(Some 43),None); (653%N,body(Some(-7492))None(Some 24),None); (654%N,body(Some(-137103))None(Some 22),None); (655%N,body(Some(-7481)) (Some(-285163)) (Some 35),None); (656%N,body(Some(-20623)) (Some(-7486)) (Some 22),None); (657%N,body(Some(-1875)) (Some(-20614)) (Some 7),None); (658%N,body(Some(-14916))None(Some 14),None); (659%N,body(Some(-14980))None(Some 22),None); (660%N,body(Some(-7495))None(Some 18),None); (661%N,body(Some(-8776))None(Some 2461),Some(body(Some(-8779))None(Some 2458))); (662%N,body(Some(-10638))None(Some 599),None); (663%N,body(Some(-10658))None(Some 579),None); (664%N,body(Some(-23732))None(Some 38),None); (665%N,body(Some(-31989))None(Some 28),None); (666%N,body(Some(-87314))None(Some 634),None); (667%N,body(Some(-5649))None(Some 7),None); (668%N,body(Some(-52615)) (Some(-20583)) (Some 17),None); (669%N,body(Some(-52617)) (Some(-20585)) (Some 16),None); (670%N,body(Some(-14384)) (Some(-31861)) (Some 7),None); (671%N,body(Some(-21895)) (Some(-26205)) (Some 7),None); (672%N,body(Some(-5647))None(Some 7),None); (673%N,body(Some(-5647))None(Some 7),None); (674%N,body(Some(-5648))None(Some 7),None); (675%N,body(Some(-5647))None(Some 7),None); (676%N,body(Some(-7536))None None,None); (677%N,body(Some(-7530))None None,None); (678%N,body(Some(-18825))None(Some 17),None); (679%N,body(Some(-18795))None(Some 18),None); (680%N,body(Some(-67639))None(Some 18),None); (681%N,body(Some(-9419))None None,None); (682%N,body(Some(-456622)) (Some(-20573)) (Some 19),None); (683%N,body(Some(-31975)) (Some(-50667)) (Some 23),None); (684%N,body(Some(-176628)) (Some(-20570)) (Some 29),None); (685%N,body(Some(-191414)) (Some(-20556)) (Some 22),None); (686%N,body(Some(-24479))None(Some 18),None); (687%N,body(Some(-18796))None(Some 18),None); (688%N,body(Some(-5648))None(Some 7),None); (689%N,body(Some(-5649))None(Some 7),None); (690%N,body(Some(-5643))None(Some 7),None); (691%N,body(Some(-214196)) (Some(-20586)) (Some 16),None); (692%N,body(Some(-28182)) (Some(-52502)) (Some 21),None); (693%N,body(Some(-889987)) (Some(-20584)) (Some 18),None); (694%N,body(Some(-56365)) (Some(-24348)) (Some 17),None); (695%N,body(Some(-46979))None(Some 18),None); (696%N,body(Some(-107017)) (Some(-200068)) (Some 18),None); (697%N,body(Some(-26320))None(Some 26),None); (698%N,body(Some(-82593)) (Some(-20586)) (Some 16),None); (699%N,body(Some(-71337)) (Some(-20585)) (Some 16),None); (700%N,body(Some(-191425)) (Some(-24352)) (Some 16),None); (701%N,body(Some(-153931)) (Some(-7487)) (Some 21),None); (702%N,body(Some(-142674)) (Some(-7486)) (Some 22),None); (703%N,body(Some(-249670)) (Some(-16847)) (Some 22),None); (704%N,body(Some(-1875)) (Some(-20612)) (Some 7),None); (705%N,body(Some(-1878))None None,None); (706%N,body(Some(-1872))None None,Some(body(Some(-1872))None None)); (707%N,body(Some(-3769))None None,None); (708%N,body(Some 40)None None,None); (709%N,body(Some 46)None None,None); (710%N,body(Some(-9240))None(Some 14),None); (711%N,body(Some(-5580))None(Some 14),None); (712%N,body(Some(-7487))None(Some 20),None); (713%N,body(Some(-11120))None(Some(-1866)),None); (714%N,body(Some(-268939))None(Some 41),Some(body(Some(-268942))None(Some 38))); (715%N,body(Some(-270819))None(Some(-1839)),None); (716%N,body(Some(-270789))None(Some(-1809)),None); (717%N,body(Some(-270819))None(Some(-1839)),None); (718%N,body(Some 17)None None,Some(body(Some 17)None None)); (719%N,body(Some(-3749))None(Some 7),None); (720%N,body(Some(-7490))None(Some 20),None); (721%N,body(Some(-283910))None(Some 14),None); (722%N,body(Some(-5600))None(Some 7),None); (723%N,body(Some(-274560))None(Some 14),Some(body(Some(-274563))None(Some 11))); (724%N,body(Some(-282037))None(Some 14),None); (725%N,body(Some 245)None(Some 7),None); (726%N,body(Some(-55953))None(Some 22),None); (727%N,body(Some(-11274))None(Some 18),None); (728%N,body(Some(-353070))None(Some 23),None); (729%N,body(Some(-18826))None(Some 15),None); (730%N,body(Some(-18827))None(Some 15),None); (731%N,body(Some 57)None None,None); (732%N,body(Some(-1860))None None,None); (733%N,body(Some(-7480))None(Some 30),None); (734%N,body(Some(-25880))None(Some 60),None); (735%N,body(Some(-18560))None(Some 60),None); (736%N,body(Some(-22405))None(Some 35),None); (737%N,body(Some(-27765))None(Some(-1825)),None); (738%N,body(Some(-11187))None(Some 35),None); (739%N,body(Some(-871674))None(Some 68),None); (740%N,body(Some(-580522))None(Some 41),None); (741%N,body(Some(-22237))None(Some 41),None); (742%N,body(Some(-545289))None(Some 47),None); (743%N,body(Some(-1406225))None(Some 41),None); (744%N,body(Some(-84460)) (Some(-20584)) (Some 18),None); (745%N,body(Some(-280164))None(Some 28),None); (746%N,body(Some(-18826))None(Some 15),None); (747%N,body(Some(-18827))None(Some 15),None); (748%N,body(Some(-48833))None(Some 15),None); (749%N,body(Some(-88864))None(Some 17),None); (750%N,body(Some(-66904))None(Some 17),None); (751%N,body(Some(-78445))None(Some 16),None); (752%N,body(Some(-8127175)) (Some(-20583)) (Some 17),None); (753%N,body(Some(-112425)) (Some(-20585)) (Some 16),None); (754%N,body(Some(-11264352)) (Some(-20585)) (Some 16),None); (755%N,body(Some(-18826))None(Some 15),None); (756%N,body(Some(-75149))None(Some 15),None); (757%N,body(Some(-107019)) (Some(-20587)) (Some 15),None); (758%N,body(Some(-24946755)) (Some(-20583)) (Some 17),None); (759%N,body(Some(-24948640)) (Some(-22468)) (Some(-1868)),None); (760%N,body(Some(-104757))None(Some 16),None); (761%N,body(Some(-44079505)) (Some(-20585)) (Some 16),None); (762%N,body(Some(-4466659))None(Some 16),None); (763%N,body(Some(-159672)) (Some(-20586)) (Some 16),None); (764%N,body(Some(-271918)) (Some(-24324)) (Some 15),None); (765%N,body(Some(-317771308)) (Some(-20584)) (Some 16),None); (766%N,body(Some 100)None None,None); (767%N,body(Some(-3757))None None,None); (768%N,body(Some(-18826))None(Some 15),None); (769%N,body(Some(-14953))None(Some 24),None); (770%N,body(Some(-3190310))None(Some 53),None); (771%N,body(Some(-30058))None(Some 32),None); (772%N,body(Some(-84421)) (Some(-20584)) (Some 18),None); (773%N,body(Some(-838539))None(Some 30),None); (774%N,body(Some(-838487))None(Some 26),Some(body(Some(-838490))None(Some 23))); (775%N,body(Some(-16896))None(Some 16),None); (776%N,body(Some(-1574647)) (Some(-20585)) (Some 16),None); (777%N,body(Some(-114397)) (Some(-20586)) (Some 15),Some(body(Some(-114400)) (Some(-20589)) (Some 12))); (778%N,body(Some(-29949))None(Some 15),None); (779%N,body(Some(-3745))None None,None); (780%N,body(Some(-18826))None(Some 15),None); (781%N,body(Some(-29916))None(Some 7),None); (782%N,body(Some(-8973783)) (Some(-20585)) (Some 16),None); (783%N,body(Some(-31939)) (Some(-43113)) (Some 18),None); (784%N,body(Some(-80646)) (Some(-20584)) (Some 18),None); (785%N,body(Some(-46935)) (Some(-20585)) (Some 16),None); (786%N,body(Some(-2114787)) (Some(-20586)) (Some 16),Some(body(Some(-2114790)) (Some(-20589)) (Some 13))); (787%N,body(Some(-16896)) (Some(-123834)) (Some 16),None); (788%N,body(Some(-1496671)) (Some(-20585)) (Some 16),None); (789%N,body(Some(-110610)) (Some(-20586)) (Some 15),None); (790%N,body(Some(-7998271)) (Some(-20585)) (Some 16),None); (791%N,body(Some(-11470557)) (Some(-20583)) (Some 18),None); (792%N,body(Some(-26108659)) (Some(-20574)) (Some 28),None); (793%N,body(Some(-271852)) (Some(-20574)) (Some 28),None); (794%N,body(Some(-9378)) (Some(-43123)) (Some 18),None); (795%N,body(Some(-1664034))None(Some 26),None); (796%N,body(Some(-5856067))None(Some 67),None); (797%N,body(Some(-5595))None(Some 7),None); (798%N,body(Some(-1697410)) (Some(-20585)) (Some 16),None); (799%N,body(Some(-7667849)) (Some(-20571)) (Some 21),None); (800%N,body(Some(-3665023)) (Some(-20584)) (Some 17),None); (801%N,body(Some(-18795603)) (Some(-20585)) (Some 16),None); (802%N,body(Some(-80767)) (Some(-20583)) (Some 19),None); (803%N,body(Some(-6249905)) (Some(-20586)) (Some 16),None); (804%N,body(Some(-25156121)) (Some(-20585)) (Some 16),None); (805%N,body(Some(-1871)) (Some(-24347)) (Some 7),None); (806%N,body(Some(-11263)) (Some(-31852)) (Some 7),None); (807%N,body(Some(-26287))None(Some 17),None); (808%N,body(Some(-318548224)) (Some(-20584)) (Some 18),None); (809%N,body(Some(-5617)) (Some(-24351)) (Some 14),None); (810%N,body(Some(-56274)) (Some(-20586)) (Some 16),None); (811%N,body(Some(-67517)) (Some(-20585)) (Some 17),None); (812%N,body(Some(-56274)) (Some(-20586)) (Some 16),None); (813%N,body(Some(-67517)) (Some(-20585)) (Some 17),None); (814%N,body(Some(-146415)) (Some(-20585)) (Some 17),None); (815%N,body(Some(-46889)) (Some(-20586)) (Some 16),None); (816%N,body(Some(-50654)) (Some(-20586)) (Some 16),None); (817%N,body(Some(-127842)) (Some(-20586)) (Some 16),None); (818%N,body(Some(-1875)) (Some(-29979)) (Some 7),None); (819%N,body(Some(-1882))None None,None); (820%N,body(Some(-1882))None None,None); (821%N,body(Some(-86305)) (Some(-3750)) (Some 7),None); (822%N,body(Some(-125729)) (Some(-3750)) (Some 7),None); (823%N,body(Some(-86305)) (Some(-3750)) (Some 7),None); (824%N,body(Some(-125729)) (Some(-3750)) (Some 7),None); (825%N,body(Some(-189605)) (Some(-3750)) (Some 7),None); (826%N,body(Some(-76919)) (Some(-3750)) (Some 7),None); (827%N,body(Some(-80684)) (Some(-3750)) (Some 7),None); (828%N,body(Some(-157872)) (Some(-3750)) (Some 7),None); (829%N,body(Some(-11276))None(Some 16),None); (830%N,body(Some(-16846)) (Some(-16849)) (Some 22),None); (831%N,body(Some(-103432)) (Some(-16852)) (Some 22),None); (832%N,body(Some(-138996)) (Some(-7486)) (Some 22),None); (833%N,body(Some(-133296)) (Some(-16852)) (Some 22),None); (834%N,body(Some(-129598)) (Some(-3750)) (Some 7),None); (835%N,body(Some(-56440))None(Some 19),None); (836%N,body(Some(-248218)) (Some(-54532)) (Some 27),None); (837%N,body(Some(-33789)) (Some(-13109)) (Some 7),None); (838%N,body(Some(-116453)) (Some(-20583)) (Some 17),None); (839%N,body(Some(-24477)) (Some(-46901)) (Some 19),None); (840%N,body(Some(-33833))None(Some 19),None); (841%N,body(Some(-5653))None None,None); (842%N,body(Some(-43224))None(Some 7),None); (843%N,body(Some(-163442)) (Some(-26240)) (Some 19),None); (844%N,body(Some(-24281))None(Some 45),None); (845%N,body(Some(-73101)) (Some(-16842)) (Some 17),None); (846%N,body(Some(-16901)) (Some(-16842)) (Some 17),None); (847%N,body(Some(-99705)) (Some(-20576)) (Some 17),None); (848%N,body(Some(-362621)) (Some(-3755)) (Some 7),None); (849%N,body(Some(-16897)) (Some(-50600)) (Some 15),None); (850%N,body(Some(-251699)) (Some(-20572)) (Some 21),None); (851%N,body(Some(-22386))None(Some 17),None); (852%N,body(Some(-375981)) (Some(-16845)) (Some 15),None); (853%N,body(Some(-356529)) (Some(-24320)) (Some 16),None); (854%N,body(Some(-929275)) (Some(-16839)) (Some 21),None); (855%N,body(Some(-1882))None None,None); (856%N,body(Some(-1882))None None,None); (857%N,body(Some(-66069))None(Some 21),None); (858%N,body(Some(-7524)) (Some(-14978)) (Some 7),None); (859%N,body(Some(-30082)) (Some(-16845)) (Some 15),None); (860%N,body(Some(-860962)) (Some(-20582)) (Some 17),None); (861%N,body(Some(-1393482)) (Some(-20584)) (Some 15),None); (862%N,body(Some(-240698)) (Some(-9358)) (Some 40),None); (863%N,body(Some(-3302746)) (Some(-20582)) (Some 16),None); (864%N,body(Some(-13130)) (Some(-20593)) (Some 15),None); (865%N,body(Some(-515700)) (Some(-20584)) (Some 15),None); (866%N,body(Some(-30053)) (Some(-16838)) (Some 19),None); (867%N,body(Some(-5624650)) (Some(-16833)) (Some 25),None); (868%N,body(Some(-9566495)) (Some(-16838)) (Some 22),None); (869%N,body(Some(-12334768)) (Some(-7487)) (Some 20),None); (870%N,body(Some(-12338510)) (Some(-11224)) (Some 14),None); (871%N,body(Some(-12342252)) (Some(-14961)) (Some 14),None); (872%N,body(Some(-12345994)) (Some(-18698)) (Some 14),None); (873%N,body(Some(-12349736)) (Some(-22435)) (Some 14),None); (874%N,body(Some(-12353478)) (Some(-26172)) (Some 14),None); (875%N,body(Some(-12357220)) (Some(-29909)) (Some 14),None); (876%N,body(Some(-12360962)) (Some(-33646)) (Some 14),None); (877%N,body(Some(-41158)) (Some(-37381)) (Some 16),None) ]None.
Theorem guest_wtable_checked:YkpO Ykot(Z.of_N 1888)guest_wdata StackNames.renamed=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem guest_wentry_checked:Ykpz 1888 guest_wdata 0 0=true.
Proof. vm_compute;reflexivity. Qed.
End QdOU.
Module QdOV.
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
Import Qa4N.
Import Qa4q.
Import QdNo QdOA QdOB QdOC QdOK QdOT QdOU.
Import ZArith.
Open Scope N_scope.
Local Opaque StackNames.renamed.
  Definition weighted_entry_rate(c F:Type) (cost:work 64->N) (R B:N) :Prop:=forall(s1:stackSem.state 64 c F)r s2 t1 out,code s1=fromAList StackNames.renamed -> (forall i,FST(SND(compile_oracle s1 i))=[]) ->evaluate(Call None(inl 0)None,s1)=(r,s2) ->state_rel s1 t1 ->loc_to_pc 0 0(labSem.code t1)=Some(pc t1) -> (halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\ (forall u:stackSem.state 64 c F,subspt(code s1) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\ ffi v=ffi u/\ clock v=clock u-1)) ->exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\ labSem.ffi t2=ffi s2/\ YJk cost(labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.
Theorem guest_weighted_entry_table {c F} W R d B:YkpO W(Z.of_N R)d StackNames.renamed=true ->Ykpz R d 0 B=true ->weighted_entry_rate c F(Yqb W)R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact(Ykq2 W R d StackNames.renamed B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.
  Theorem guest_weighted_entry_tight {c F} :weighted_entry_rate c F(Yqb Ykot)1888 0.
Proof. exact(guest_weighted_entry_table Ykot 1888 guest_wdata 0 guest_wtable_checked guest_wentry_checked). Qed.
Theorem stack_to_lab_at_weight {c F} cost R B(s:stackSem.state 64 c F) (t:labSem.state 64 c F)limit out:weighted_entry_rate c F cost R B ->code s=fromAList StackNames.renamed -> (forall i,FST(SND(compile_oracle s i))=[]) ->state_rel s t ->loc_to_pc 0 0(labSem.code t)=Some(pc t) -> (exists fuel wr v,fuel<=limit/\ evaluate(Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YWv wr out) ->exists ticks u,labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\ YJk cost(labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start(fuel&wr&v&bound&exec&result).
destruct(rate(set_clock fuel s)_ v(labSem.set_clock fuel t)out cod empty exec(state_rel_with_clock fuel s t related)start(word_flatten_finish(set_clock fuel s)wr out cod result))as(ticks&u&run&trace&total).
exists ticks,u. split;[exact run|].
change(YJk cost(labSem.set_clock ticks t)<=R*(fuel-clock v)+B)in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End QdOV.
Module QdOW.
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
Import Qa44.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa45.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import QmJ.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdO6.
Import QdO7 QdOA QdOB QdOC QdOD QdOE QdOJ QdOV.
  Theorem weighted_native_rate cost R B:Ykp3 cost=true ->weighted_entry_rate lab_to_target.config HostMemory cost R B ->native_rate R B.
Proof.
intros checked rate input ms out fuel Rel(wr&v&run&outcome).
destruct(stack_to_lab_at_weight cost R B(named_start input ms) (guest_lab_start input ms)fuel out rate eq_refl(fun _=>eq_refl) (named_start_related input ms) (named_entry_location input ms) (ex_intro _ fuel(ex_intro _ wr(ex_intro _ v(conj(N.le_refl _) (conj run outcome))))))as(ticks&u&exec&total).
exact(Yko5 input ms _ _ total(weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.
Theorem guest_native_rate:native_rate 1888 0.
Proof. exact(weighted_native_rate(Yqb Ykot)1888 0 Ykp5 guest_weighted_entry_tight). Qed.
  Definition weighted_score limit:=23077+(1888*limit+0).
Theorem weighted_run_certificate limit:renamed_run_budget limit ->Certificate(YWt baselineSubmission(weighted_score limit)) (finite(weighted_score limit)).
Proof. exact(certificate_at_native_rate 1888 0 limit guest_native_rate). Qed.
End QdOW.
Module QdOX.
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
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import QmJ.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdO0.
Import QdO9 QdOW.
  Definition Ykq3 n:=Yko9 Yknz 1888 0 n.
Theorem Ykq4 n:word_inputs n ->Certificate(YWt baselineSubmission(Ykq3 n)) (finite(Ykq3 n)).
Proof. exact(YkoA Yknz 1888 0 n word_renamed_runs guest_native_rate). Qed.
End QdOX.
Module QdOY.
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
Import QdO3 QdO4 QdO5.
  Lemma loop_budget_at_clock input mem target_mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEZ input mem)) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists fuel r u,fuel<=39*SUC cap/\ loopSem.evaluate(loopLang.Call None(Some first_name) []None,YalR input mem fuel target_mem)=(r,u) /\ YalS r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Yko3 input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdO2.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YEZ input mem)) ->loop_to_wordProof.state_rel(YalR input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=39*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\ YWv r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=YalR input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[YalS]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.
Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YEZ input mem)) ->loop_to_wordProof.state_rel(YalR input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=39*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\ YWv r out/\ events=io_events(wordSem.ffi u).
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
Import Qa4o QmJ.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdO9 QdOX QdO3.
  Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Yko0 input out C.
Theorem clock_word_inputs C:covered_clock C ->word_inputs(39*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YVx));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y5Q w out events C Yam9(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.
Definition clock_quote C:=Ykq3(39*SUC C).
Theorem clock_certificate C:covered_clock C ->Certificate(YWt baselineSubmission(clock_quote C)) (finite(clock_quote C)).
Proof. intro cost. exact(Ykq4 _(clock_word_inputs C cost)). Qed.
End QdOY.
Module QdOZ.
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
Import QdO3 QdO4 QdO5.
  Lemma loop_budget_at_clock input mem target_mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEZ input mem)) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists fuel r u,fuel<=104*SUC cap/\ loopSem.evaluate(loopLang.Call None(Some first_name) []None,YalR input mem fuel target_mem)=(r,u) /\ YalS r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Yko3 input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdO8.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YEZ input mem)) ->loop_to_wordProof.state_rel(YalR input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=104*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\ YWv r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=YalR input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[YalS]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.
Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YEZ input mem)) ->loop_to_wordProof.state_rel(YalR input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->Yko0 input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=104*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\ YWv r out/\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)as(k&r&u&budget&run&answer&events_ok).
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)as(v&compiled&clk&trace&depth).
exists k,r,v;split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.
End QdOZ.
Module QdOa.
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
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o QmJ.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdO9 QdOX QdO3 QdOZ.
  Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Yko0 input out C.
Theorem clock_word_inputs C:covered_clock C ->word_inputs(104*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YVx));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y5Q w out events C Yam9(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.
Definition clock_quote C:=Ykq3(104*SUC C).
Theorem clock_certificate C:covered_clock C ->Certificate(YWt baselineSubmission(clock_quote C)) (finite(clock_quote C)).
Proof. intro cost. exact(Ykq4 _(clock_word_inputs C cost)). Qed.
  End QdOa.
Module QdOb.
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
Import QN Qap Qe7 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Fixpoint flows(b:Z) (allow:funname->Z) (p:prog 64):Z*Z:=let own:=Z.of_N(YE p)in match p with|Seq x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in(own+Z.min g(a+h),own+a+c) |If _ x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in(own+Z.min 0(Z.min g h),own+Z.min a c) |Dec _ _ _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0 g,own+a) |While _ q=>let g:=own+Z.min 0(fst(flows b allow q)-b)in(g,g) |Call k f _=>let g:=own+Z.min 0(allow f-b+match k with Some(_,Some(_,(_,h)))=>Z.min 0(fst(flows b allow h))|_=>0 end)in(g,g) |DecCall _ _ f _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0(allow f-b+Z.min 0 g),own+allow f-b+a) |Tick=>(own-b,own-b) |_=>(own,own)end.
Definition surplus b allow p:=fst(flows b allow p).
Definition reserve_get(table:fmap funname Z)f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|Tick|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(YE p)+snd(flows b allow q))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& (allow f<=?surplus b allow p).
Local Open Scope N_scope.
Import QO8.
Local Opaque evaluate.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIR _ _ _ _ E)].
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
Lemma rate_lookup name args p rt:FLOOKUP Yi name=Some(args,(p,rt)) ->valid p=true/\ guest_allow name<=surplus 5 guest_allow p.
Proof. exact(checked_lookup(functions guestAst)5 guest_allow name args p rt guest_rate). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=Yi ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ guest_allow name<=surplus 5 guest_allow p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP Yi name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque Yi guest_allow YE evaluate.
End QdOb.
Module QdOc.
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
Import QN Qap Qe7 QaR Qaz.
Open Scope N_scope.
Import ZArith.
Import QdOb.
Local Opaque Yi guest_allow YE evaluate.
Section Simulation.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=let balance:=(Z.of_N k+5*Z.of_N(clock(snd out))-5*Z.of_N(clock st))%Z in(fst(flows 5 guest_allow p)<=balance)%Z/\ (fst out=None -> (snd(flows 5 guest_allow p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=Yi ->f p st=Some k ->paid p st k(evaluate(p,st)).
Ltac cash:=unfold paid in*;cbn[fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;repeat match goal with H:_/\ _|-_=>destruct H end;split;[|let D:=fresh in intro D;try discriminate D];repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;lia.
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer YE lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YFc q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer YE lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer YE lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer YE lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer YE lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yan in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer YE lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct r as[[]|];try solve[exfalso;apply No;reflexivity];cbn[Ykp]in W;try solve[injection W as<-;cash].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YgT in W.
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
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YgT in W.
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
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=Yi ->source_work YE p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(Ybr YE d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QdOc.
Module QdOd.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qa3h QkF Qaz Qap QG QN QmJ.
Open Scope N_scope.
Import ZArith.
Import QdO3 Qgf QdOb QdOc.
Local Opaque guest_allow evaluate.
Lemma Ykq5:fst(flows 5 guest_allow entry_call)=(-18)%Z.
Proof. unfold entry_call;cbn[flows fst];rewrite main_credit;reflexivity. Qed.
Definition Ykq6(budget:N):=(budget+18)/5.
Theorem Ykq7 input out budget:Yajs input out budget ->Yko0 input out(Ykq6 budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaB YE entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
assert(M:panSem.code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(priced_work_clock entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold paid in Paid;destruct Paid as[P _];rewrite Ykq5 in P.
cbn[snd clock set_clock]in P;unfold Ykq6;lia.
Qed.
End QdOd.
Module QdOe.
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
Import QaD QbXy QcCj QcCW Qc3d QdW QSO Qb8 Q9x QbY QT Qag QU Qcc QdG Qaw QHG QHL Qp9 Qt9 Qan QHn Qah QaJ QwX QeW Qa7 Qcg QcHv QQ QLJ Qpk Qac Qai Qaf QJ QoW Qab Qre QXx QY QN QG Qay Qby QcHy QcI2 QTW Qak Qk7 Q7v QTs Q2P QK4 Qc3c Q2L QFA QcHq QkT Qiz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUT Q6g QcGM QcGJ QcvA QSY Q2a.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Ykq8 input ctxt s0 k b bo arr pl rows n bs ws lower en out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->YbT b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n YG<=w2n ws ->reached QG.entry_call start Yaf en ->lower+1<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord out) ->let guard:=Ygx b bo arr pl rows n bs ws in(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->forall h hargs,reached Ylt b Yju h ->YgI=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->Yhqv start(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->guard u ->YkC u bs bo ->(guard v/\YkC v bs bo) /\ forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->guard init) /\ (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->guard u ->guard v) /\ mapped b/\Yob start b bo arr/\w2n YG<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo<=w2n arr/\ w2n(YD bs)+64<=w2n arr+128/\ (YhqQ start(lower+1) /\YewB start(lower+1)) /\88<=w2n bs/\w2n bs+80<=w2n(YD bs) /\ w2n(YD bs)+52<=w2n bo/\YkC en bs bo.
Proof.
intros D start U P Rb Pl Cat Low Sw At T Out guard Hist BodyGap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
destruct(YIM start en M At)as(init0&_&_&_&_&_&Init0&Through&_).
pose proof(Yay _ _ _ _ Through)as InitT.
destruct(YhnX input ctxt s0 k init0(lower+1)bo 24 D M B U P Init0 ltac:(lia)ltac:(lia))as(first&z0&h0&t0&First&_&RunB&_&_&Th0&RunH&Tt0&_).
pose proof(Yfo start first b(proj1 M)First Rb)as ->.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(Y16 b z0 Yk7(proj1(path_mapped _ _ _ _ M Rb))RunB)as(ls0&rv0&fin0&Done0& -> &Reach0&_).
set(sys:=set_locals ls0(dec_clock b))in*.
assert(Rsys:reached YaO b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:lower+1<=clock sys)by(change(clock h0<=clock fin0)in Th0;pose proof(evaluate_clock _ _ _ _ Done0);pose proof(evaluate_clock _ _ _ _ RunH);lia).
assert(Gsys:globals sys=globals b)by reflexivity.
assert(Tb:lower+1<=clock b)by(pose proof(Yay _ _ _ _ Rsys);lia).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YeiN input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YeiQ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9A input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhna input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yevp input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change(2701131776<=w2n bs)in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygx b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPw b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(YXZ start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YYg input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(hx&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yai _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change(2701131776<=w2n bs)in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yai _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydx Yo6=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconPair:forall ls rv z,let sys0:=set_locals ls(dec_clock b)in Yx1 Yk7 b sys0 ->reached QG.entry_call start body sys0 ->evaluate(body,sys0)=(Some(panSem.Return rv),z) ->lower+1<=clock z ->Yhqu start(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w sys0 z rv/\ YOQ start sys0(lower+1)(bo+n2w 32)%w/\YhgV start sys0 bs arr).
{ intros ls rv z sys0 Entry0 Root0 Run Cut.
pose proof(YhRk input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB)as RoomB.
pose proof(YgPD Yk7 sys0 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB Entry0 Root0)as Band.
destruct(YhgX input ctxt s0 k b sys0 z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry0 Root0 U P Cut Run Cat Sw Low Band RoomB(fun j=>YhgF Yk7 sys0 j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB Entry0 Root0))as(Early& (MarkCache&Join&_) & (P24&P32) &Env).
exact(conj(conj Early(conj Join(conj P24 Env)))(conj P32 MarkCache)). }
assert(Beacon:Yhqv start(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w b b Yk7).
{ intros ls rv z sys0 Entry0 Root0 _ _ _ Run Cut;exact(proj1(BeaconPair ls rv z Entry0 Root0 Run Cut)). }
assert(BeaconJ:forall bret,evaluate(YjV,b)=(None,bret) ->lower+1<=clock bret -> (Ygx b bo arr pl rows n bs ws b/\YkC b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws bret/\YkC bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4U input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0 Beacon before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylt b Yju h ->evaluate(YgI,h)=(None,hret) ->lower+1<=clock hret -> (Ygx b bo arr pl rows n bs ws h/\YkC h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws hret/\YkC hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yju h YgI h).
{ change(reached(Seq YgI YhV)h YgI h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4U input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(Hist be BeAtB h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yet YfC)init ->lower+1<=clock init ->Ygx b bo arr pl rows n bs ws init/\YkC init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhqf input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yew4 b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
pose proof(Yew4 b bs bo BsBase Tables)as Eb.
assert(GuardAt:forall u,reached QG.entry_call start Yaf u ->lower+1<=clock u ->guard u/\YkC u bs bo).
{ intros u Ru Tu.
refine(Yew3 start b u(lower+1)bo arr pl rows n bs ws M B U P _(fun x y rv Rx Ev Ty C=>proj1(BodyGap x y rv Rx Ev Ty(proj1 C)(proj2 C)))Ru Tu).
intros init R;destruct(JointAt init R(Yew1 start u init(lower+1)M Ru Tu R))as(G0&H0&_);exact(conj G0 H0). }
pose proof(GuardAt en At T)as Gen.
assert(KW:YhqQ start(lower+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfo start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(RetAt:YewB start(lower+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(GuardAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(Init:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yew1 start en init(lower+1)M At T R)))).
assert(Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Ygx b bo arr pl rows n bs ws u ->Ygx b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(GuardAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
split;[exact Init|split;[exact Body|]].
split;[exact(path_mapped _ _ _ _ M Rb)|split;[exact Seed|split;[exact Sponge|split;[exact BsBo|split;[exact BoArr|split;[exact KeyEnd|]]]]]].
exact(conj(conj KW RetAt)(conj Bs88(conj BeforeKey(conj KeyBound(proj2(GuardAt en At T)))))).
Qed.
Import Qbs QFk QFA QaP QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qay Qas Qab QU Qac ProtectedGlobal Qaw QT QaJ Q70 Q7f QaM Qoy Qak QEm Qkp Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QaD QXx Qcc Qag Qa7 Qc4 QqP Qcg Qxb QAF QdG Qb8 QlD Qb2t Qpk QcFo QbY QHn QQA QyC QSN Qre QHL Qt9 QwX Qj5 QTc Qb3W QcGQ Q5O QcGY QTW QcG2 QdW QavN Qava Qa8 Qhx Qc7 Qby Qgy Qhf QeW Qfw QcEq QWD QiP QcGJ QcGA Qr0 QcGM QaR.
Import QcHq QcGH Qav QQK QaX QaW Qbx QoW QwO Qk7 QUQ QRK Qbg Q4l QA4 QIm QbXp Q3b QVe Qb11 Qic.
Example array_route:forallb(cut_entry Ywh YEn(fun _=>true))(functions guestAst)=true/\ Yfu Ywh YEn(fun _=>true)QG.entry_call=true/\ Yfu Ywh YEn(fun _=>true)Yoi=false/\ YeM Ywh QG.entry_call=[Yaf] /\ forallb(YaF YEn YyP)(functions guestAst)=true/\ checked_binding_spine YEn YyP Yaf=true/\ YEn Yoi=true/\ Ye1 Yaf=false/\ first_before Ye1 YEn Yaf=Some Yen.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Ykq9 {F}(start u:state 64 F):mapped start ->reached QG.entry_call start Yoi u ->exists en mid e,reached QG.entry_call start Yaf en/\ evaluate(Qc4.fresh_tx_call,en)=(None,mid) /\ caller_path Ye1 Yen e(Ydn false)mid/\ caller_path YEn Yoi u Yen e.
Proof.
intros M Site.
destruct array_route as(Closed&Root&Bad&Only&Ex&Check&Hit&Off&First).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(Q4l.binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path Hit)as Way.
destruct(Yw0 _ _ _ _ _ _ _ Way First)as(e&Early&Tail).
rewrite Yh84 in Early;destruct(Y3i _ _ _ _ _ _ Early Off)as(mid&Ev&R).
exists en,mid,e;exact(conj Seen(conj Ev(conj R Tail))).
Qed.
  Theorem YkqA input ctxt s0 k cut u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YmE start(cut+1) ->Yfx start(cut+1) ->Yhg start(cut+1) ->reached QG.entry_call start Yoi u ->cut+1<=clock u ->Yn u array ->Yhmw u array.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
destruct(Ykq9 start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjMi input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YIM start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLq start init0 M Seen)as(b3&At&ToLoop).
pose proof(Yfo start b b3(proj1 M)Rb At)as<-.
pose proof(Yay _ _ _ _ ToEn).
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(Ykq8 input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start YdI iter ->YzT iter)by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YhnA input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep&Keys&Band).
assert(Re:reached QG.entry_call start Yen e).
{ eapply reached_trans;[exact Ren|rewrite Yh84;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(Yhn2 start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)as(Nu&Ku&m&Nal&Size&Rows).
destruct(YhqT input ctxt s0 k b en mid e u(cut+1)bs pl rows n bo arr ws array D U P(fun u0 v r a R0 E0 T0=>RetAt u0 v r a R0 E0 ltac:(lia)) (fun u0 v a R0 E0 T0=>KW u0 v a R0 E0 ltac:(lia))Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way Tail Time Hp Mb Seed Low Sp Bs88 BeforeKey KeyBound BoArr Rows0)as(be&key&Be&Key&Lo&Hi).
exists m,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact Hi|split;[exact Lo|]]]]]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx,records;exact(conj Nu(conj Data(conj Field(proj1 Ku)))).
Qed.
End QdOe.
Module QdOf.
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
Import Qau Qa8 QaP QaM QJ Qab Qak Qxb Qiz.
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
Import Qtu Qms QzX Qaw QL1 Qbg QSO QuD QbS.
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
Import QG QN QaM QcO Qak QJ Qab Qaw Qtu Q7K QIg QCd QuD QUJ Qfa.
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
Import Qbs QaP QdB QG QN QJ Qae QaT Qau Qas Qab ProtectedGlobal Qaw QT QaM Qak QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QcGH Qav QaX QUQ Qbg Q4l QA4 Q3b QVe Qb11 QcK QcL Qdk QeT QuH QRK QcE Qb7 QbS QUJ QdOe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkqB(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yoi u ->0+1+1<=clock u ->Yn u array ->Yhmw u array.
Theorem YkqC:covered_starts(fun _ _ s0 k=>YkqB(set_clock(k+2)s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 2 _ Ycw)(Yl6 2 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(U0&P0).
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YwI input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YkqA input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Lemma YkqD c(s:state 64 HostMemory.HostMemory) (u:state 64 HostMemory.HostMemory)array:Yhmw(YdT c u)array ->Yhmw u array.
Proof. intro H;exact H. Qed.
  Definition address_limit:N:=369098751.
Definition slot_limit:N:=92274688.
Definition anchored(m:prog 64->bool)(goal:prog 64)(early:prog 64->bool)(anchor:prog 64):Prop:= (forallb(cut_entry Ywh m(fun _=>true))(functions guestAst)=true/\ Yfu Ywh m(fun _=>true)QG.entry_call=true/\ Yfu Ywh m(fun _=>true)goal=false) /\ forallb(YaF m YyP)(functions guestAst)=true/\ checked_binding_spine m YyP Yaf=true/\m goal=true/\ first_before early m Yaf=Some anchor.
End QdOf.
Module QdOg.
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
Import QU QT Qap QQ QN QbZ Qaz.
Import extra.
Import SourceSemantics.
Import list.
Import QuK Qqo Qi2 Qe4 Qll QJ Qe7 Qap Qhz QaR QmX Qpu Qc6.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Lemma YkqE g(b:prog 64):b<>While g b.
Proof. revert g;induction b;intros g E;try discriminate E;injection E as E1 E2;subst;eapply IHb;exact E2. Qed.
Theorem YkqF {F} root(start:state 64 F)g b(I:state 64 F ->Prop):root<>While g b -> (forall q u s,reached root start q u ->child_run q u(While g b)s ->q<>While g b ->I s) -> (forall s v t r,reached root start(While g b)s ->I s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,t) ->(r=None \/r=Some Continue) ->I t) ->forall s,reached root start(While g b)s ->I s.
Proof.
intros Nr Entry Step s R;remember(While g b)as p eqn:P;induction R as[|p u q s Rp IH E];[congruence|].
destruct(Classical_Prop.classic(p=While g b))as[->|No];[|subst q;exact(Entry p u s Rp E No)].
specialize(IH eq_refl);subst q;inversion E;subst;[exfalso;eapply YkqE;first[eassumption|symmetry;eassumption]|].
eapply Step;eauto.
Qed.
Theorem loop_work {F} root(start:state 64 F)g b(inv:state 64 F ->N ->Prop)row L: (forall s,reached root start(While g b)s ->mapped s ->exists n,n<=L/\inv s n) -> (forall s n v u r,reached root start(While g b)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,u) ->0<n/\((r=None \/r=Some Continue) ->exists m,m<n/\inv u m)) ->YbY root start b row ->YbY root start(While g b) (YE(While g b)+(YE(While g b)+row)*L).
Proof.
intros Count Step Body s r t k R M E Ok W;destruct(Count s R M)as(n&Le&I).
set(J:=fun st m=>reached root start(While g b)st/\mapped st/\inv st m).
assert(P:pays 0 s(While g b) (YE(While g b)+(YE(While g b)+row)*n)).
{ apply(pays_rounds 0 g b J row);[|exact(conj R(conj M I))].
intros st m v r1 u(Rs&Ms&Is)G Nz Ck Run Nt;split.
- intros r2 t2 k2 E2 N2 W2;assert(X:k2<=row).
{ refine(Body(dec_clock st)r2 t2 k2 _ Ms E2 N2 W2);eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz ltac:(lia))]. }
unfold left;destruct r2 as[[]|];lia.
- destruct(Step st m v u r1 Rs Ms Is G Nz ltac:(lia)Run)as(Pos&Next).
assert(Go:(r1=None \/r1=Some Continue) ->exists m0,m0<m/\J u m0).
{ intro Way;destruct(Next Way)as(m0&Lt&I0);exists m0;split;[exact Lt|split;[|split;[exact(YI _ _ _ _ Run Ms)|exact I0]]].
eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|lia|exact Run|exact Way]]. }
destruct r1 as[[]|];try exact Pos;apply Go;auto. }
pose proof(P r t k E Ok W)as X;unfold left in X;nia.
Qed.
  Theorem YkqG {F} root(start:state 64 F)i e b row L:root<>While(below i e)b ->framed_stride i b=Some 1 ->L<2^63 -> (forall(st u:state 64 F)pos r,(r=None \/r=Some Continue) ->eval st e=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u e=Some(ValWord pos)) -> (forall q u s,reached root start q u ->child_run q u(While(below i e)b)s ->q<>While(below i e)b ->Ya s i(n2w 0) /\exists pos,eval s e=Some(ValWord pos) /\w2n pos<=L) ->YbY root start b row ->YbY root start(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Nr Stride Small Keep Entry Body.
set(I:=fun st:state 64 F=>exists j pos,Ya st i(n2w j) /\j<=w2n pos/\eval st e=Some(ValWord pos) /\w2n pos<=L).
assert(Next:forall(s:state 64 F)j pos(u:state 64 F)r v,Ya s i(n2w j) ->j<=w2n pos ->eval s e=Some(ValWord pos) ->w2n pos<=L ->eval s(below i e)=Some(ValWord v) ->v<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) ->j<w2n pos/\((r=None \/r=Some Continue) ->Ya u i(n2w(j+1)) /\eval u e=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(YkLQ s i e j pos v Hj Up ltac:(lia)ltac:(lia)G Nz)as Lt;split;[exact Lt|intro Way].
pose proof(YasX _ _ _ Stride(dec_clock s)(n2w j)Hj)as X;rewrite Run in X.
split;[|exact(Keep s u pos r Way Up Run)].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached root start(While(below i e)b)s ->I s).
{ apply YkqF;[exact Nr| |].
- intros q u s R E No;destruct(Entry q u s R E No)as(Z&pos&V&Le);exists 0,pos;split;[exact Z|split;[lia|split;[exact V|exact Le]]].
- intros s v t r R(j&pos&Hj&Le&Up&Fit)G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run)as(Lt&Go);destruct(Go Way)as(Hj' &Up').
exists(j+1),pos;split;[exact Hj'|split;[lia|split;[exact Up'|exact Fit]]]. }
refine(loop_work root start(below i e)b(fun st n=>exists j pos,Ya st i(n2w j) /\j<=w2n pos/\eval st e=Some(ValWord pos) /\w2n pos<=L/\n=w2n pos+1-j)row(L+1)_ _ Body).
- intros s R _;destruct(All s R)as(j&pos&Hj&Le&Up&Fit);exists(w2n pos+1-j);split;[lia|exists j,pos;repeat(split;[assumption|]);reflexivity].
- intros s n v u r R M(j&pos&Hj&Le&Up&Fit& ->)G Nz Ck Run.
destruct(Next s j pos u r v Hj Le Up Fit G Nz Run)as(Lt&Go);split;[lia|intro Way;destruct(Go Way)as(Hj' &Up')].
exists(w2n pos+1-(j+1));split;[lia|exists(j+1),pos;split;[exact Hj'|split;[lia|split;[exact Up'|split;[exact Fit|reflexivity]]]]].
Qed.
End QdOg.
Module QdOh.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsA QcJT QdJN.
  Definition chain(a:word 64)w i:Prop:=i=0 \/(YOr<=w2n a/\w2n a+w*(i-1)<Ycp).
Lemma YkqH a w i:0<w ->chain a w i ->YOr<=w2n(a+n2w(w*i))%w/\w2n(a+n2w(w*i))%w<Ycp ->w*(i+1)<2^63 ->chain a w(i+1).
Proof.
intros W C H S;right;destruct C as[->|[L U]].
- replace(w*0)with 0 in H by lia;rewrite(proj1 WORD_ADD_0)in H;lia.
- assert(E:w2n(a+n2w(w*i))%w=w2n a+w*i).
{ assert(D:i=0 \/1<=i)by lia;destruct D as[->|D];[replace(w*0)with 0 by lia;rewrite(proj1 WORD_ADD_0);lia|].
rewrite(sum_value a(n2w(w*i)));rewrite small_word by(unfold wrap;lia);[reflexivity|].
unfold wrap,Ycp in*;nia. }
rewrite E in H;lia.
Qed.
Lemma YkqI a w i:0<w ->chain a w i ->w*i<=Yg9+w.
Proof. intros W[->|[L U]];unfold YOr,Ycp,Yg9 in*;nia. Qed.
Lemma cell_place a:ordinaryDomain a ->YOr<=w2n a/\w2n a<Ycp.
Proof. intro H;apply Yhvt in H;lia. Qed.
Lemma both_ok F f n P Q:@spec_ok F f(priced n P) ->@spec_ok F f(returns Q) ->@spec_ok F f(priced n(fun vs v=>P vs v/\Q vs v)).
Proof.
intros A B ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof(A ps body sh D s w vs(fun j=>j<=n vs)(fun v _ j=>j<=n vs/\P vs v)M W L Sh(conj(fun j H=>H) (fun v w' j H H'=>conj H H'))r t k E Nt K)as X.
pose proof(B ps body sh D s w vs(fun _=>True)(fun v _ _=>Q vs v)M W L Sh(conj(fun j=>I) (fun v w' j H=>H))r t k E Nt K)as Y.
destruct r as[[]|];try exact(Hx k X).
destruct X as(w1&W1&X1&X2),Y as(w2&W2&Y1);exists w1;split;[exact W1|exact(Hr _ _ _ X1(conj X2 Y1))].
Qed.
Definition YkqJ(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[_;panSem.Val(Word s);panSem.Val(Word n)]=>n<>n2w 1 ->inside s(w2n n)|_=>True end.
Lemma YkqK F:@spec_ok F(strlit "rlp_encode_bytes") (returns YkqJ).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_);(strlit "memcpy",_)]10);[tables;[exact(Yhwi F)|exact(YkQm F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_bytes;walk;try apply Hx.
all:apply Hr;unfold YkqJ.
all:try match goal with C:YkQk _ _|- _=>intros _;exact C end.
all:use_equal;intro N;exfalso;exact(N eq_refl).
Qed.
Theorem YkqL F:@spec_ok F(strlit "rlp_encode_bytes") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end) (fun vs v=>YNd vs v/\YkqJ vs v)).
Proof. exact(both_ok F _ _ _ _(Yhwn F) (YkqK F)). Qed.
Import QxM.
Local Transparent Yi guestAst.
Lemma YkqM:Yki(strlit "access_list_payload_len") (YkaQ(strlit "access_list_payload_len")) (Yh guestFn_access_list_payload_len)One/\ Yki(strlit "auth_list_payload_len") (YkaQ(strlit "auth_list_payload_len")) (Yh guestFn_auth_list_payload_len)One/\ Yki(strlit "auth_payload_len") (YkaQ(strlit "auth_payload_len")) (Yh guestFn_auth_payload_len)One/\ Yki(strlit "tx_put_u256") (YkaQ(strlit "tx_put_u256")) (Yh guestFn_tx_put_u256)One/\ Yki(strlit "rlp_encode_word") (YkaQ(strlit "rlp_encode_word")) (Yh guestFn_rlp_encode_word)One/\ Yki(strlit "rlp_list_header_len") (YkaQ(strlit "rlp_list_header_len")) (Yh guestFn_rlp_list_header_len)One/\ Yki(strlit "rlp_encode_list_header") (YkaQ(strlit "rlp_encode_list_header")) (Yh guestFn_rlp_encode_list_header)One.
Proof. unfold Yki;vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma YkqN F:@Yb7 F YE(Yh guestFn_tx_put_u256)13100.
Proof.
refine(Yhxg[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _[strlit "dst";strlit "v"]_ _ _);[tables;[exact(Yhx0 F)|exact(YQi F)|exact(Yhx6 F)|exact(Yhwn F)|exact(Yhx1 F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L.
destruct dst as[[?]|?|? ?];unfold guestFn_tx_put_u256;walk.
all:try closes.
Qed.
Definition YkqO:N:=10^23.
Definition YkqP:specs:=[(strlit "access_list_payload_len",Yfg YkqO);(strlit "auth_list_payload_len",Yfg YkqO);(strlit "auth_payload_len",Yfg 2000); (strlit "tx_put_u256",Yfg 13100);(strlit "rlp_encode_word",Yfg 390);(strlit "rlp_list_header_len",Yfg 200);(strlit "rlp_encode_list_header",Yfg 390); (strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end) (fun vs v=>YNd vs v/\YkqJ vs v))].
Lemma row_spec F f args p sh n:FLOOKUP Yi f=Some(args,(p,sh)) ->(match YkaW f with Some m=>m<=?n|None=>false end)=true ->@spec_ok F f(Yfg n).
Proof.
intros D Q;destruct(YkaW f)as[m|]eqn:L;[|discriminate Q];apply N.leb_le in Q.
refine(YuX F f args p sh n D _);intros s r t k M E Nt K;eapply N.le_trans;[exact(sharp_sound F f args p sh m D L s r t k M E Nt K)|exact Q].
Qed.
Lemma YkqQ F:@specs_ok F YkqP.
Proof.
destruct YkqM as(D1&D2&D3&D4&D5&D6&D7).
unfold YkqP.
apply specs_cons;[refine(row_spec F _ _ _ _ _ D1 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D2 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YuX F _ _ _ _ _ D4(YkqN F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YkqL F)|apply specs_nil].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YsB,Yg9 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
  Ltac stuck Hx:=match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(YeY(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[apply Hx;nums|split;intro;walk;apply Hx;nums]]end.
Lemma YkqR b w i q:0<w ->w<2^20 ->chain b w i ->q=(b+n2w i*n2w w)%w ->YOr<=w2n q/\w2n q<Ycp ->chain b w(i+1).
Proof.
intros W S C ->P;pose proof(YkqI b w i W C)as Top;unfold Yg9 in Top.
rewrite word_mul_n2w in P;replace(i*w)with(w*i)in P by lia;apply(YkqH b w i W C P);change(2^63)with 9223372036854775808;change(2^20)with 1048576 in S;lia.
Qed.
Lemma YkqS s n:inside s n ->n<>0 ->YOr<=w2n s/\w2n s<Ycp.
Proof. unfold inside;lia. Qed.
Definition put_hashes_price:N:=10^15.
Theorem put_hashes_work F:@Yb7 F YE(Yh guestFn_tx_put_blob_hashes)put_hashes_price.
Proof.
refine(Yhxg YkqP 30 _[strlit "dst";strlit "buf";strlit "n"]_(YkqQ F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold put_hashes_price in Hx;change(10^15)with 1000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_blob_hashes,YkqP;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(YeY(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "dst",ValWord d);(strlit "buf",ValWord b);(strlit "n",ValWord n)] /\chain b 32 i/\a<=2000+3000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|unfold after;lia]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkqI b 32 i eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with S:_/\YkqJ _ _|- _=>destruct S as[_ S];unfold YkqJ in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
refine(YkqR b 32 i _ eq_refl eq_refl Ch eq_refl _);match goal with S:inside _ _|- _=>refine(YkqS _ _ S _)end;vm_compute;discriminate. }
all:stuck Hx.
Qed.
Lemma YkqT(a b c:word 64):(a+b+c)%w=(a+c+b)%w.
Proof. rewrite<-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition YkqU:N:=10^24.
Theorem YkqV F:@Yb7 F YE(Yh guestFn_tx_put_authorizations)YkqU.
Proof.
refine(Yhxg YkqP 30 _[strlit "dst";strlit "recs";strlit "n"]_(YkqQ F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkqU in Hx;change(10^24)with 1000000000000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,YkqP,YkqO;change(10^23)with 100000000000000000000000;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(YeY(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i/\a<=100000000000000000010000+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkqI(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w|- _=>exact(YkqR _ 120 i _ eq_refl eq_refl Ch(YkqT _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition YkqW:N:=10^24.
Theorem YkqX F:@Yb7 F YE(Yh guestFn_tx_put_access_list)YkqW.
Proof.
refine(Yhxg YkqP 60 _[strlit "dst";strlit "recs";strlit "n"]_(YkqQ F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkqW in Hx;change(10^24)with 1000000000000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,YkqP,YkqO;change(10^23)with 100000000000000000000000;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(YeY(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=100000000000000000010000+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkqI(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with|- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;apply(YeY(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4); (strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j/\e<=t0+2000*j)); [exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];intros l u' e(j&p' &q' & -> &Ch' &Co');pose proof(YkqI keys 32 j eq_refl Ch')as Top';unfold Yg9 in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_/\YkqJ[_;_;panSem.Val(Word(n2w 32))]_|- _=>destruct S as[_ S];unfold YkqJ in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(YkqR _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _|- _=>refine(YkqS _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w|- _=>exact(YkqR _ 24 i _ eq_refl eq_refl Ch(YkqT _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdOh.
Module QdOi.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsA QcJT QdJN QdOh QaGB Q7c.
  Definition YkqY:prog 64:=While Ybx6 Ybwy.
Definition YkqZ:prog 64:=While(Cmp Less(Var Local(strlit "j")) (Var Local(strlit "ns"))) (Seq(panLang.Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)]];panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 0)]);panLang.Const(n2w 20)]) (Seq(panLang.Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)];Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 8)]);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 32)]];panLang.Const(n2w 32)]) (Seq(panLang.Assign Local(strlit "k") (Op asm.Add[Var Local(strlit "k");panLang.Const(n2w 1)])) (panLang.Assign Local(strlit "j") (Op asm.Add[Var Local(strlit "j");panLang.Const(n2w 1)]))))).
Lemma Ykqa:YkqY=YkqZ.
Proof. reflexivity. Qed.
Definition Ykqb:N:=10^13.
Definition Ykqc:specs:=[(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiN(w2n n)|_=>0 end)copied)].
Lemma Ykqd F:@specs_ok F Ykqc.
Proof. apply specs_cons;[exact(Y8m F)|apply specs_nil]. Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiN,Yg9 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Local Ltac see:=repeat match goal with H:?T|- _=>lazymatch type of T with Prop=>idtac H ":" T;fail|_=>fail end end;match goal with|- ?g=>idtac "GOAL" g end.
Theorem Ykqe F:@Yb7 F YE YkqY Ykqb.
Proof.
refine(Ypu F Ykqc 30 _[strlit "j";strlit "ns";strlit "acc2";strlit "al_keys";strlit "k"]_(Ykqd F)_).
intros vs w L;destruct vs as[|j[|ns[|acc[|ak[|k[|? ?]]]]]];try discriminate L;clear L.
unfold Ykqb;change(10^13)with 10000000000000.
rewrite Ykqa;unfold YkqZ,Ykqc.
destruct j as[[j]|?|? ?],ns as[[ns]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(YeY(fun l _ a=>exists m,l=[(strlit "j",ValWord(j+n2w m)%w);(strlit "ns",ValWord ns);(strlit "acc2",acc);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\chain(ak+k*n2w 52)%w 52 m/\a<=2000+3000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkqI _ 52 m eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[cbv beta;nums|split;intro G;walk].
all:cbv beta;try solve[nums].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]].
match goal with S:copied[Val(Word(ak+(k+n2w m)*n2w 52)%w);_;_]_|- _=>cbn[copied]in S;pose proof(YkqS _ _ S ltac:(vm_compute;discriminate))as P end.
replace(ak+(k+n2w m)*n2w 52)%w with(ak+k*n2w 52+n2w(52*m))%w in P.
2:{ rewrite<-(n2w_w2n ak),<-(n2w_w2n k),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkqH _ 52 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(YeY(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
all:see.
Qed.
End QdOi.
Module QdOj.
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
Import Qlu Qau Qa8 QaP QaM QY QJ Qab QQ Qac Qak Qad Qxb Qiz Qaf.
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
Import Qtu Qms QzX Qaw QL1 Qbg QaW QSO QuD QY.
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
Import QG QN QQ QaM QcO Qak QJ Qab Qaw Qac Qtu Q7K QIg QCd QuD Qlu QuC QpM QdBY Qfa.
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
Import Qbs QaP QdB QQ QG QN QJ Qaf QY Qae QaT Qau Qas Qab QU Qad Qac ProtectedGlobal Qaw QT QaM Qak QEm Qkp Qc9 Q8I Q8J QHm Qiz Q0I Q7u Qb2o Qb2y SiteTracker QbL Qb2z Qb30 Qb33 QcF1 Q8N QqP Qxb Qlu QlD Qb2t QbY QHn QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QcGb QcG4 QpM QcG1 QcG3 QavN Qava Qa8 Qhx Qc7 QbP QbH Qbp Qhf Qfw QcEt QbXX QcGL QcHn QcEx QcFb QcEq QWD QiP Qbe Qr0 QaR.
Import QcGH Qav QaX QaW QUQ Qbg Q4l QA4 QbXp Q3b QVe Qb11 QcK QcL Qdk QuH QU6 QRK Q17 Qb2a Qb2X Qfj QdOe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QmX QaO Qbp QdOf QdOg QdOi Q7c QaW QcC Qll.
  Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint seq_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&seq_spine b|Dec _ _ _ b=>seq_spine b|DecCall _ _ f _ b=>allowed f&&seq_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma Ykqf {F} p:seq_spine p=true ->forall(s t:state 64 F)goal,panSem.code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[seq_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Definition Ykqg(m:prog 64->bool)(goal:prog 64)(early:prog 64->bool)(anchor:prog 64):Prop:= (forallb(cut_entry Ywh m(fun _=>true))(functions guestAst)=true/\ Yfu Ywh m(fun _=>true)QG.entry_call=true/\ Yfu Ywh m(fun _=>true)goal=false) /\ forallb(YaF m YyP)(functions guestAst)=true/\ seq_spine m YyP Yaf=true/\m goal=true/\ first_before early m Yaf=Some anchor.
Theorem Ykqh {F}(start x:state 64 F)m goal early anchor:Ykqg m goal early anchor ->mapped start ->reached QG.entry_call start goal x ->exists u,reached QG.entry_call start anchor u/\caller_path m goal x anchor u.
Proof.
intros((Closed&Root&Bad) &Ex&Check&Hit&First)M Site.
destruct array_route as(_&_&_&Only&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(Ykqf _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path Hit)as Way.
destruct(Yw0 _ _ _ _ _ _ _ Way First)as(e&Early&Tail).
exists e;split;[|exact Tail].
eapply reached_trans;[exact Seen|exact(cut_path_reaches _ _ _ _ _ Early)].
Qed.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,Ykqg m goal YEn Yoi ->spine_slot m(strlit "nal")YZh=true ->m Yoi=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,Ykqg m goal(Yfv "al_keys")YvN ->spine_slot m(strlit "nkeys")YvN=true ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_limit).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YkqC))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yac _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yoi u ->Yn u array ->Yhmw u array).
{ intros u array Ru Hp;apply(YkqD 2 start u array);refine(Rows0(YdT 2 u)array(Yi4 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(Ykqh start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&_&Fit).
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&_).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yoi in P0.
inversion P0;subst;[exfalso;unfold Yoi in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YZh _|-_=>assert(Edge:child_run Yoi u YZh(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yoi;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(YbxG u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yyy _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit;lia.
- intros m goal x Route Slot R;destruct(Ykqh start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeW _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(YbxJ start u Yoi M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_limit).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YekN u t array Cu H Fit Nal Way)|unfold slot_limit;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(YekR u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split;[|exact Lc].
unfold Ya;rewrite(Yyy _ _ _ _ _ _ Path Slot);exact Kc.
Qed.
  Definition Ykqi(i:mlstring) (n:exp 64 ->bool) (p:prog 64):bool:=match p with While(Cmp Less(Var Local j)e)b=>bool_decide(j=i) &&n e|_=>false end.
Definition is_local(x:mlstring) (e:exp 64):bool:=match e with Var Local y=>bool_decide(x=y)|_=>false end.
Definition Ykqj(x:mlstring) (e:exp 64):bool:=match e with Op asm.Add[Var Local y;panLang.Const _]=>bool_decide(x=y)|_=>false end.
Definition heads(m:prog 64->bool) (p:prog 64):bool:=match p with Seq a _=>m a|_=>false end.
Definition Ykqk(m:prog 64->bool) (p:prog 64):bool:=match p with Seq(Assign Local _(panLang.Const _))b=>m b|_=>false end.
Definition Ykql(m:prog 64->bool)i loop rest:Prop:= (forallb(Yrn m Ymt)(functions guestAst)=true/\YeM(Yjw m)QG.entry_call=[Seq loop rest;loop]) /\ YqC(heads m) (Seq(Assign Local i(panLang.Const(n2w 0))) (Seq loop rest)) /\m loop=true.
Lemma Ykqm {F} m(u s:state 64 F)p q:forallb(Yrn m Ymt)(functions guestAst)=true ->panSem.code u=Yi ->child_run p u q s ->m q=true ->Yjw m p=true.
Proof.
intros D C Edge Hit;destruct Edge;cbn[Yjw];rewrite ?Hit,?orb_true_r;try reflexivity.
- destruct(negb _);rewrite Hit,?orb_true_r;reflexivity.
- pose proof(Yb32 m Ymt D _ _ _ _ _ _ C H Hit)as Bad;discriminate Bad.
- pose proof(Yb32 m Ymt D _ _ _ _ _ _ C H Hit)as Bad;discriminate Bad.
Qed.
Theorem loop_entry {F} m i g b rest(start u s:state 64 F)q:Ykql m i(While g b)rest ->panSem.code start=Yi ->reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->Ya s i(n2w 0) /\exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x.
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(Ykqm m u s q _ D(YJ _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(YkT _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[apply YaT|exists x;split;[exact Rx|reflexivity]].
Qed.
  Definition Ykqn(m:prog 64->bool):prog 64:=match YeM m QG.entry_call with[p]=>p|_=>panLang.Skip end.
Definition warm_mark:=Ykqi(strlit "i") (Ykqj(strlit "nal")).
Definition Ykqo:=Ykqi(strlit "i") (is_local(strlit "nkeys")).
Definition copy_mark(p:prog 64):bool:=match p with While _(Dec x _ _ _)=>bool_decide(x=strlit "acc2")|_=>false end.
Definition body_of(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition rest_of(m:prog 64->bool):prog 64:=match YeM(Yjw m)QG.entry_call with Seq _ r::_=>r|_=>panLang.Skip end.
Definition Ykqp:exp 64:=Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)].
Definition Ykqq:exp 64:=Var Local(strlit "nal").
Definition Ykqr:exp 64:=Var Local(strlit "nkeys").
Definition warm_body:=body_of(Ykqn warm_mark).
Definition Ykqs:=body_of(Ykqn Ykqo).
Definition warm_loop:=While(below(strlit "i")Ykqp)warm_body.
Definition Ykqt:=While(below(strlit "i")Ykqr)Ykqs.
Definition copy_loop:=While(below(strlit "i")Ykqq)YZX.
Definition Y92 m(loop:prog 64):=Seq(Assign Local(strlit "i") (panLang.Const(n2w 0))) (Seq loop(rest_of m)).
Definition entry_mark m:=Ykqk(heads m).
Lemma Ykqu:Ykql warm_mark(strlit "i")warm_loop(rest_of warm_mark).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykqv:Ykql Ykqo(strlit "i")Ykqt(rest_of Ykqo).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykqw:Ykql copy_mark(strlit "i")copy_loop(rest_of copy_mark).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykqx:Ykqg(entry_mark warm_mark) (Y92 warm_mark warm_loop)YEn Yoi/\ spine_slot(entry_mark warm_mark) (strlit "nal")YZh=true/\entry_mark warm_mark Yoi=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykqy:Ykqg(entry_mark copy_mark) (Y92 copy_mark copy_loop)YEn Yoi/\ spine_slot(entry_mark copy_mark) (strlit "nal")YZh=true/\entry_mark copy_mark Yoi=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykqz:Ykqg(entry_mark Ykqo) (Y92 Ykqo Ykqt) (Yfv "al_keys")YvN/\ spine_slot(entry_mark Ykqo) (strlit "nkeys")YvN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma loop_shapes:framed(strlit "nal")warm_body=true/\framed(strlit "nal")YZX=true/\framed(strlit "nkeys")Ykqs=true/\ framed_stride(strlit "i")warm_body=Some 1/\framed_stride(strlit "i")YZX=Some 1/\framed_stride(strlit "i")Ykqs=Some 1 .
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YceE {F} x b(st u:state 64 F)r pos:framed x b=true ->(r=None \/r=Some Continue) ->eval st(Var Local x)=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u(Var Local x)=Some(ValWord pos).
Proof.
intros Fr Way E Run;cbn[eval]in*;pose proof(Ybf x b Fr(dec_clock st)u r Run ltac:(destruct Way as[->| ->];exact I))as K.
rewrite K;exact E.
Qed.
Lemma Ykr0 {F} (s:state 64 F)i x v w:x<>i ->Ya s x w ->eval(set_var i v s) (Var Local x)=Some(ValWord w).
Proof. intros N H;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Lemma Ykr1:framed_stride(strlit "i")warm_body=Some 1.
Proof. apply loop_shapes. Qed.
Lemma Ykr2:framed_stride(strlit "i")YZX=Some 1.
Proof. apply loop_shapes. Qed.
Lemma Ykr3:framed_stride(strlit "i")Ykqs=Some 1.
Proof. apply loop_shapes. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqu(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqw(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u Ykqt s ->q<>Ykqt ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y92 Ykqo Ykqt)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykqv(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y92 warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqx as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y92 copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqy as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y92 Ykqo Ykqt)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_limit.
Proof. destruct Ykqz as(A&B);exact(proj2 Counts _ _ x A B). Qed.
Theorem warm_loop_work row:YbY QG.entry_call start warm_body row ->YbY QG.entry_call start warm_loop(scan_cost(below(strlit "i")Ykqp)warm_body row(address_limit+1)).
Proof.
apply YkqG;[discriminate|exact(Ykr1)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold Ykqp in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(YceE(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold Ykqp;cbn[eval OPT_MMAP];pose proof(Ykr0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit in*;lia].
Qed.
Theorem copy_loop_work row:YbY QG.entry_call start YZX row ->YbY QG.entry_call start copy_loop(scan_cost(below(strlit "i")Ykqq)YZX row address_limit).
Proof.
apply YkqG;[discriminate|exact(Ykr2)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nal")YZX st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykr0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit in*;lia].
Qed.
Theorem slots_loop_work row:YbY QG.entry_call start Ykqs row ->YbY QG.entry_call start Ykqt(scan_cost(below(strlit "i")Ykqr)Ykqs row slot_limit).
Proof.
apply YkqG;[discriminate|exact(Ykr3)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(YceE(strlit "nkeys")Ykqs st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykr0 x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit in*;lia].
Qed.
End Loops.
End QdOj.
Module QdOk.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qac Qxb Qiz Qaf.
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
Import Qtu Qms QzX QL1 QaW QSO QuD.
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
Import QG QN QQ QaM QcO QJ Qab Qac Qtu Q7K Qd2X QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QG QN QJ Qaf QaT Qau Qas Qab QU Qac ProtectedGlobal QT QaM QEm Qc9 QHm Qiz SiteTracker QbL QqP Qxb QlD Qb2t QbY QHn QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 QbP Qhf Qfw QWD QiP Qbe Qr0 QaR.
Import QaX QaW Q4l QVe Qb11.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOi QmX QaO QdOg QaW QcC Qll QdOj QiD QU.
  Definition eighteen:exp 64:=panLang.Const(n2w 18).
Definition is_18(e:exp 64):bool:=match e with panLang.Const w=>w2n w=?18|_=>false end.
Definition Ykr4:=Ykqi(strlit "i")is_18.
Definition Ykr5:=body_of(Ykqn Ykr4).
Definition fixed_loop:=While(below(strlit "i")eighteen)Ykr5.
Definition Ykr6:=Ykqi(strlit "i") (is_local(strlit "dcap")).
Definition YPE:exp 64:=Var Local(strlit "dcap").
Definition deletion_row:=body_of(Ykqn Ykr6).
Definition Ykr7:prog 64:=Q7h.scan_body.
Definition YLJ:=While(below(strlit "i")YPE)deletion_row.
Definition set_i:prog 64:=Assign Local(strlit "i") (panLang.Const(n2w 0)).
Definition Ykr8:=Seq set_i YLJ.
Lemma deletion_shape:Ykr7=Dec(strlit "dcap")One(panLang.Load One(increment(strlit "del") (n2w 24)))Ykr8.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykr9:Ykql Ykr4(strlit "i")fixed_loop(rest_of Ykr4).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YkrA(p:prog 64):bool:=match p with Seq _ b=>Ykr6 b|_=>false end.
Lemma YkrB:(forallb(Yrn Ykr6 Ymt)(functions guestAst)=true/\YeM(Yjw Ykr6)QG.entry_call=[Ykr8;YLJ]) /\ YqC YkrA Ykr7/\Ykr6 YLJ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkrC:framed_stride(strlit "i")Ykr5=Some 1/\framed_stride(strlit "i")deletion_row=Some 1/\framed(strlit "dcap")deletion_row=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem YkrD row:YbY QG.entry_call start Ykr5 row ->YbY QG.entry_call start fixed_loop(scan_cost(below(strlit "i")eighteen)Ykr5 row 18).
Proof.
apply YkqG;[discriminate|exact(proj1 YkrC)|vm_compute;reflexivity|intros st u pos r _ E _;exact E|].
intros q u s R E No.
destruct(loop_entry Ykr4(strlit "i")_ _ _ start u s q Ykr9(proj1 M)R E No ltac:(vm_compute;discriminate))as(Z&_).
split;[exact Z|exists(n2w 18);split;[reflexivity|vm_compute;discriminate]].
Qed.
Definition YkrE cap:Prop:=forall u,reached QG.entry_call start Ykr7 u ->mapped u ->Ye5m u(strlit "del")cap.
Theorem YkrF cap row:cap<2^63 ->YkrE cap ->YbY QG.entry_call start deletion_row row ->YbY QG.entry_call start YLJ(scan_cost(below(strlit "i")YPE)deletion_row row cap).
Proof.
intros Small Count;destruct YkrC as(_&St&Fr).
apply YkqG;[discriminate|exact St|exact Small| |].
- intros st u pos r Way E Run;exact(YceE(strlit "dcap")deletion_row st u r pos Fr Way E Run).
- intros q u s R E No;destruct YkrB as((D&Only) &Par&Hit).
pose proof(Ykqm Ykr6 u s q _ D(YJ _ _(proj1 M)_ _ R)E Hit)as Mk.
pose proof(Yc3 _ _ _ _ _(proj1 M)R Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|exfalso;exact(No eq_refl)].
destruct(YkT _ _ _ _ _ Par(proj1 M)R Hit)as(x&Rx&Step).
rewrite deletion_shape in Step;inversion Step as[? ? ? ? ? v V Sh| | | | | | | | |];subst.
destruct(Count x Rx(path_mapped _ _ _ _ M Rx))as(tab&pos&Tab&Slot&Le).
pose proof(YKc _ _ _ _ _ Tab Slot V)as ->.
unfold Ykr8 in E;inversion E as[| |? ? ? w Run| | | | | | |];subst.
unfold set_i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[apply YaT|exists pos;split;[|exact Le]].
unfold YPE;apply Ykr0;[discriminate|apply YaT].
Qed.
End Loops.
End QdOk.
Module QdOl.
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
Import QN QT QJ Qe4 QiD Qfy Qgf QkA QjG QVt.
Open Scope N_scope.
Import QN QT QJ Qe4 QiD Qfy QkA QVt QfO QdIu QdJ4 QdJ5 QjG Qgf.
Open Scope N_scope.
Import QbY QdJ4 QdJ6 QdJC Qi2 Qbf Qew QkA FrameIterationWork.
Import QdJQ Qa5j Qa5k Qa5C Qa3S Q7i.
Local Opaque inner_limit YgE evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkrG:list(mlstring*N):=(strlit "compute_jumpdests",5856480360445)::(strlit "state_restore",675953420154443502297263307556)::(strlit "frame_open",5856480364847)::YkSJ++YkSH.
Definition YkrH c f p:=if bool_decide(f=strlit "set_delegation")then match YmB c 2 Yzq with Some i=>normal_quote_using(Yauv i)c p|None=>None end else YmB c 2 p.
Definition YkrI:list(mlstring*N):=[(strlit "set_delegation",67740600621004221777058060383492414165919374006394); (strlit "set_code",1093706311324933169474189638170002); (strlit "acct_copy",3825909825731); (strlit "get_pre_state_account",1143700735139263404826); (strlit "acct_empty",122); (strlit "acct_new",112); (strlit "charge_gas",33); (strlit "htab_has",1255862677188); (strlit "charge_state_gas",82); (strlit "add_sat",13); (strlit "account_exists",1143700788033244370489); (strlit "validate_authorization_checks",1143700853268117398644); (strlit "is_valid_delegation",36); (strlit "warm_address",51638118288557); (strlit "recover_authority",261336857795280741363831215156672179345938); (strlit "rlp_list_header_len",128); (strlit "rlp_header_len",126); (strlit "rlp_put_u256",1235931856764449784831); (strlit "heap_release",5); (strlit "heap_mark",2); (strlit "u256_lt",65); (strlit "u256_fits_word",15); (strlit "u256_is_zero",17); (strlit "htab_new",441); (strlit "alloc",84); (strlit "trap_with",26)].
Fixpoint root_layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>match FLOOKUP Yi f with Some(_,(p,_))=>match YkrH(listed(r++YkrG))f p with Some m=>m<=?n|None=>false end|None=>false end&&root_layered r end.
Definition root_base st dr:list(mlstring*N):=(strlit "frame_start",st)::(strlit "run_frames",dr)::YkrI++YkrG.
Definition YkrJ(l:list(mlstring*N))f:=match FLOOKUP Yi f with Some(_,(p,_))=>match YmB(listed l)2 p with Some n=>(f,n)::l|None=>l end|None=>l end.
Definition YkrK:=List.map strlit["htab_get";"ws_account_has_storage";"account_has_storage";"account_deployable";"state_snapshot";"mark_account_created";"frame_state_gas_used";"is_account_alive";"get_delegated_code_address";"is_warm_address";"prepare_dispatch";"depth0_prepare";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt";"process_message";"ceil32";"words_of";"create_finish";"process_create_message"].
Definition YkrL st dr:=List.fold_left YkrJ YkrK(root_base st dr).
Definition YkrM st dr:=YmB(listed(YkrL st dr))2 message_body.
Lemma YkrN:FLOOKUP Yi(strlit "compute_jumpdests")=Some(params_of(strlit "compute_jumpdests"),(Yh guestFn_compute_jumpdests,One)) /\ FLOOKUP Yi(strlit "state_restore")=Some(params_of(strlit "state_restore"),(Yh guestFn_state_restore,One)) /\ FLOOKUP Yi(strlit "frame_open")=Some(params_of(strlit "frame_open"),(Yh guestFn_frame_open,One)) /\ FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)) /\ FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)) /\ FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)).
Proof. refine(conj _(conj _(conj _(conj _(conj _ _)))));vm_compute;reflexivity. Qed.
Lemma YkrO:YahT=5856480360445/\Yaq5=675953420154443502297263307556.
Proof. split;vm_compute;reflexivity. Qed.
Section Root.
Local Opaque YkSJ YkSH YkrI listed YmB Yi.
Context {F:Type}.
Lemma YkrP:@Yds F(listed YkrG).
Proof.
destruct YkrN as(J&R&O&_);destruct YkrO as(Jv&Rv);unfold YkrG.
refine(YkSL _ _ _ _ _ _(YkSL _ _ _ _ _ _(YkSL _ _ _ _ _ _ YF9 O _)R _)J _).
- exact(YahZ _ _ _ _ _ O(f_equal snd checked_constructor_prices)).
- rewrite<-Rv;exact Yaq6.
- rewrite<-Jv;exact YahU.
Qed.
Variable root:prog 64. Variable start:state 64 F.
End Root.
  Record start_values(row st:N):={start_message:N;start_system:N;start_checked:N;start_requests:N;start_transaction:N;start_iteration:N;start_message_is:YkrM st(YhyA row YEc)=Some start_message;start_system_is:YkQa start_message=Some start_system;start_checked_is:checked_quote start_system=Some start_checked;start_requests_is:YkQ8 start_checked=Some start_requests;start_transaction_is:YkVu start_message=Some start_transaction;start_iteration_is:Yb4X start_transaction=Some start_iteration}.
End QdOl.
Module QdOm.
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
Import QN QT QaP QJ Qaf QaT QkC QbY QaEx Qh5 Qbt Qap Qab.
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
Import Qe4 Qfy QkA QvS Qy4 QwR QXI Qbb Qao Qa6 QuX Qab QbZ QaR QfR Qbt Qap QN QT.
Import FrameIterationWork QJ Qbr.
Import QdX Qfb Qik Qga Qoe Qxi QkI Qgf Qxe QbQ Qbf QxM QdK9 QdJ8 QdJY QdJf QdJN QdOh QdOl Qmg QfO QbR QxI Qlx QcM QfH.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate guestAst panSem.evaluate evaluate_decls.
  Definition YkrQ:list(mlstring*N):=((strlit "u256_mod",mod_price)::(strlit "u256_mulmod",YkXU)::(strlit "u256_addmod",YkXU)::(strlit "fn_mul",YkXX)::(strlit "u256_divmod",YkRx)::(strlit "u256_div",YkRy):: (strlit "decode_transaction",YbrF)::(strlit "decode_access_list",records_price)::(strlit "decode_blob_hashes",hashes_price)::(strlit "decode_authorizations",grants_price):: (strlit "tx_put_access_list",YkqW)::(strlit "tx_put_blob_hashes",put_hashes_price)::(strlit "tx_put_authorizations",YkqU)::YkYV)%list.
Definition least(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Definition YkrR(a b c:list(mlstring*N))f:option N:=least(Ybp a f) (least(sharp_listed b f) (QdIu.listed c f)).
Definition YkrS(m:YoJ)f(o:option N):YoJ:=match o with Some n=>m|+ (f,n)|None=>m end.
Definition YkrT names a b c:YoJ:=List.fold_left(fun m f=>YkrS m f(YkrR a b c f))names YkW1.
Definition YkrU(sm m:YoJ)f:option N:=match FLOOKUP Yi f with None=>None|Some(ps,(p,_))=>least(YaN sm f) (least(YmB(YaN m)2 p) (least(traversal_quote f ps(YaN m)p) (cell_body m p)))end.
Definition YkrV sm(m:YoJ)f:YoJ:=YkrS m f(YkrU sm m f).
Definition YkrW names(sm:YoJ):YoJ:=List.fold_left(YkrV sm)names YkW1.
Definition YkrX:list mlstring:=List.map strlit["trap_with";"alloc";"memzero";"htab_new";"state_fresh_tx";"rlp_be_len";"rlp_header_len";"rlp_list_header_len";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";"rlp_put_be";"rlp_encode_word";"heap_mark";"u256_limb";"u256_to_be_min";"rlp_write_header";"memcpy";"rlp_encode_bytes";"heap_release";"tx_put_u256";"tx_put_to";"rlp_encode_list_header";"tx_put_access_list";"tx_put_blob_hashes";"tx_put_authorizations";"tx_encode_generic";"encode_transaction";"u256_fits_word";"u256_sub";"u256_shr";"tx_chain_id";"u256_is_zero";"u256_lt";"u256_gt";"keccak_f1600";"keccak_absorb_block";"keccak256";"tx_signing_hash_mode";"signing_hash_pre155";"u256_add";"u256_eq";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"u256_add_carry";"secp_accel_modmul_p";"fp_sqr";"fp_mul";"fp_add";"secp_accel_fp_pow4";"fp_sqrt";"fp_neg";"ec_set_affine";"secp256k1_decompress_r";"bswap64";"u256_from_be";"secp_accel_modmul_n";"fn_mul";"secp_accel_fn_pow4";"fn_inv";"ec_set_infinity";"ec_double";"u256_bit";"fp_inv";"secp_accel_normalize";"secp_accel_init_block";"secp256k1_init";"ec_add_affine";"ec_mul";"fp_sub";"ec_add";"max";"ec_is_infinity";"ec_mul2";"ec_to_affine";"st_be32";"st_be64";"u256_to_be32";"secp256k1_recover";"recover_transaction_public_key";"sender_address_from_public_key";"recover_sender_with_chain_id";"count_tokens_in_data";"memeq";"calculate_intrinsic_cost";"validate_transaction";"min";"calculate_total_blob_gas";"htab_hash";"htab_find_slot";"htab_insert_raw";"htab_grow";"htab_set";"htab_get";"record_pre_state_read";"key_to_nibbles";"mpt_fail";"trie_walk";"trie_lookup";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";"scratch_alloc";"_rlp_validate_items_body";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"mul64x64";"u256_mul_full";"fee_mul";"u256_from_word";"u256_mul";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"sk_make";"nodedb_lookup";"ws_get_code";"get_code";"is_valid_delegation";"check_transaction";"acct_copy";"jset";"set_account";"acct_is_empty";"htab_slot";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"increment_nonce";"set_account_balance";"te_new";"tx_has_access_list";"tx_is_blob";"tx_is_setcode";"msg_new";"compute_contract_address";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"state_snapshot";"mark_account_created";"frame_mem_mark";"frame_mem_alloc";"compute_jumpdests";"lst_new_scratch";"htab_new_scratch";"htab_count";"frame_new";"frame_open";"rlp_put_u256";"recover_authority";"warm_address";"validate_authorization_checks";"account_exists";"add_sat";"charge_state_gas";"htab_has";"charge_gas";"get_pre_state_account";"set_code";"set_delegation";"frame_state_gas_used";"is_account_alive";"ext_code_of";"get_delegated_code_address";"is_warm_address";"prepare_dispatch";"depth0_prepare";"frame_mem_release";"state_restore";"refill_frame_state_gas";"frame_halt";"frame_start";"run_frames";"process_message";"ceil32";"words_of";"create_finish";"process_create_message";"process_message_call";"udiv";"udiv_small5";"create_ether";"lst_new";"logs_encoded_bound";"add_to_bloom";"logs_bloom";"rlp_finish_list";"encode_logs";"encode_receipt";"lst_push";"clear_account_preserving_balance";"st_le32";"st_le64";"get_pre_tx_account";"idx_start_account";"bal_ensure_account";"lst_upsert_idx";"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"add_code_change";"stor_lookup";"compact_to_nibbles";"node_new_leaf";"node_new_branch";"_decode_step";"node_new_hashed";"_resolve_step";"node_new_ext";"_decode_witness_node_body";"_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage";"add_storage_write";"remove_storage_write";"update_builder_from_tx";"htab_union_into";"merge_tx_into_block";"incorporate_tx_into_block";"process_transaction";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"process_withdrawals"].
Definition YkrY:YoJ:=YkrW YkrX(YkrT YkrX YkrQ QxM.sharp_rows YkrG).
Definition YkrZ(m:YoJ)names:list N:=List.map(fun f=>match YaN m f with Some n=>n|None=>0 end)names.
Definition Ykra:list N:=Eval vm_compute in YkrZ YkrY YkrX.
Definition Ykrb:list(mlstring*N):=List.filter(fun a=>negb(snd a=?0)) (List.combine YkrX Ykra).
Definition Ykrc(m:YoJ)l:bool:=List.forallb(Y8J(YaN m))l.
Lemma Ykrd:Ykrc YkrY Ykrb=true.
Proof. vm_compute;reflexivity. Qed.
Section Fine.
Context {F:Type}.
Local Opaque YkW1 Yi YkYV QxM.sharp_rows YkrG YmB traversal_quote cell_body Ykrb YkrY YkrX.
Lemma Ykre(a b:mlstring ->option N):@Yds F a ->@Yds F b ->@Yds F(fun f=>least(a f) (b f)).
Proof.
intros A B f ps p sh n D Q;destruct(a f)as[x|]eqn:X,(b f)as[y|]eqn:Y;cbn[least]in Q;try discriminate Q;injection Q as<-.
- destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A f ps p sh x D X)|exact(B f ps p sh y D Y)].
- exact(A f ps p sh x D X).
- exact(B f ps p sh y D Y).
Qed.
Lemma Ykrf p(a b:option N)n:(forall x,a=Some x ->@Yb7 F YE p x) ->(forall x,b=Some x ->@Yb7 F YE p x) ->least a b=Some n ->@Yb7 F YE p n.
Proof.
intros A B Q;destruct a as[x|],b as[y|];cbn[least]in Q;try discriminate Q;injection Q as<-;auto.
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];auto.
Qed.
Lemma Ykrg l:List.Forall(@YPX F)l ->@Yds F(Ybp l).
Proof.
intros G f ps p sh n D Q;unfold Ybp in Q;destruct(List.find _ l)as[[g m]|]eqn:E;[|discriminate Q];injection Q as<-.
apply List.find_some in E as[In Eq];cbn[fst]in Eq;apply bool_decide_spec in Eq;subst g.
exact(proj1(List.Forall_forall _ _)G _ In ps p sh D).
Qed.
Lemma known f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit f))=Some p ->@Yb7 F YE p n ->@YPX F(strlit f,n).
Proof. intros D B ps q sh E;cbn[fst snd]in*;rewrite E in D;injection D as<-;exact B. Qed.
Lemma Ykrh:List.Forall(@YPX F)YkrQ.
Proof.
unfold YkrQ.
repeat apply List.Forall_cons;[..|exact(YkYZ F)];(eapply known;[vm_compute;reflexivity|]).
- exact(YkXT F). - exact(YkXV F). - exact(YkXW F). - exact(YkXY F). - exact(word_work F). - exact(YkRz F).
- exact(YkYq F _ _ _ _ _ transaction_decl YhyD). - exact(records_work F). - exact(hashes_work F). - exact(grants_work F).
- exact(YkqX F). - exact(put_hashes_work F). - exact(YkqV F).
Qed.
Lemma empty_env:@Yds F(YaN YkW1).
Proof. exact YkW3. Qed.
Lemma Ykri m f o:@Yds F(YaN m) ->(forall ps p sh n,FLOOKUP Yi f=Some(ps,(p,sh)) ->o=Some n ->@Yb7 F YE p n) -> @Yds F(YaN(YkrS m f o)).
Proof. intros E P;destruct o as[n|];[|exact E];refine(YwX m f n E _);intros ps p sh D;exact(P ps p sh n D eq_refl). Qed.
Lemma Ykrj:@Yds F(YkrR YkrQ QxM.sharp_rows YkrG).
Proof. exact(Ykre _ _(Ykrg _ Ykrh) (Ykre _ _(sharp_sound F)YkrP)). Qed.
Lemma Ykrk names:@Yds F(YaN(YkrT names YkrQ QxM.sharp_rows YkrG)).
Proof.
unfold YkrT;refine(Ypn _(fun m=>@Yds F(YaN m))_ names YkW1 empty_env).
intros m f E;refine(Ykri m f _ E _);intros ps p sh n D Q;exact(Ykrj f ps p sh n D Q).
Qed.
Lemma Ykrl sm m f:@Yds F(YaN sm) ->@Yds F(YaN m) ->@Yds F(YaN(YkrV sm m f)).
Proof.
intros S E;refine(Ykri m f _ E _);intros ps p sh n D Q;unfold YkrU in Q;rewrite D in Q.
refine(Ykrf p _ _ n(fun x X=>S f ps p sh x D X)_ Q);intros x X.
refine(Ykrf p _ _ x(fun y Y=>Y9M _ 2 E p y Y)_ X);intros y Y.
exact(Ykrf p _ _ y(fun z Z=>YaKH f ps p sh _ z E D Z) (fun z Z=>Ykba F m p z E Z)Y).
Qed.
Lemma Ykrm sm names:@Yds F(YaN sm) ->@Yds F(YaN(YkrW names sm)).
Proof. intro S;unfold YkrW;exact(Ypn(YkrV sm) (fun m=>@Yds F(YaN m)) (fun m f E=>Ykrl sm m f S E)names YkW1 empty_env). Qed.
Local Transparent YkrY.
Lemma full_env:@Yds F(YaN YkrY).
Proof. unfold YkrY;exact(Ykrm _ YkrX(Ykrk YkrX)). Qed.
Local Opaque YkrY.
Theorem Ykrn:List.Forall(@YPX F)Ykrb.
Proof.
pose proof full_env as E;pose proof Ykrd as K;unfold Ykrc in K;rewrite List.forallb_forall in K.
apply List.Forall_forall;intros[f n]In ps p sh D;specialize(K _ In);unfold Y8J in K;cbn[fst snd]in K,D|- *.
destruct(YaN YkrY f)as[k|]eqn:Q;[|discriminate K];apply N.eqb_eq in K;subst k;exact(E f ps p sh n D Q).
Qed.
End Fine.
  Definition Yi3(l:list(mlstring*N))f:option N:=match Ybp l f with Some n=>Some n|None=>Ybp Ykrb f end.
Definition Ykro(l:list(mlstring*N))f:=match Ybp l f with Some _=>l|None=>match FLOOKUP Yi f with None=>l|Some(_,(p,_))=>if uses(Ybp l)p then match YmB(Yi3 l)2 p with Some n=>(f,n)::l|None=>l end else l end end.
Definition Ykrp l:=List.fold_left Ykro YkrX l.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yi Ykrb YmB uses YkrX.
Lemma YAO l:List.Forall(Ya0 root start)l ->YhX root start(Yi3 l).
Proof.
intros G f ps p sh n D Q;unfold Yi3 in Q;destruct(Ybp l f)as[m|]eqn:R.
- injection Q as<-;unfold Ybp in R;destruct(List.find _ l)as[[g k]|]eqn:E;[|discriminate R];injection R as<-.
apply List.find_some in E as[In Eq];cbn[fst]in Eq;apply bool_decide_spec in Eq;subst g.
exact(proj1(List.Forall_forall _ _)G _ In ps p sh D).
- exact(Ydy root start p n(Ykrg _ Ykrn f ps p sh n D Q)).
Qed.
Lemma Ykrq l f:List.Forall(Ya0 root start)l ->List.Forall(Ya0 root start) (Ykro l f).
Proof.
intro G;unfold Ykro;destruct(Ybp l f);[exact G|];destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(uses _ p);[|exact G];destruct(YmB _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in*;rewrite D in D0;injection D0 as<- <- <-.
exact(YQ3 root start _ 2(YAO l G)p n Q).
Qed.
Theorem Ykrr l:List.Forall(Ya0 root start)l ->List.Forall(Ya0 root start) (Ykrp l).
Proof. intro G;unfold Ykrp;exact(Ypn Ykro(List.Forall(Ya0 root start))Ykrq YkrX l G). Qed.
End Over.
End QdOm.
Module QdOn.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QDJ QEB QdJ8 QdJ7.
Import Qpi QdIj IRBackCapDecoderItems QdIl QdJM.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QsA QcJT QdJN QdOh QdOm.
  Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl"))) (DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)] (Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]))) (panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=3825909825783.
Definition log_loop_price:N:=16*10^21.
Definition push_specs:specs:=[(strlit "lst_push",Yfg push_price)].
Lemma Ykrs:List.In(strlit "lst_push",push_price)Ykrb.
Proof. assert(H:List.existsb(fun a=>bool_decide(a=(strlit "lst_push",push_price)))Ykrb=true)by(vm_compute;reflexivity).
apply List.existsb_exists in H as(a&In&E);apply bool_decide_spec in E;subst a;exact In. Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[body sh]]|]eqn:D.
- refine(YuX _ _ ps body sh push_price D _);exact(proj1(List.Forall_forall _ _)Ykrn _ Ykrs ps body sh D).
- intros ps body sh D';congruence.
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiN,Yg9 in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Yb7 F YE log_loop log_loop_price.
Proof.
refine(Ypu F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(16*10^21)with 16000000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(YeY(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+3825909827000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkqI _ 8 m eq_refl Ch)as Top;unfold Yg9 in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkqH _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(YeY(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End QdOn.
Module QdOo.
Import Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 Qh1 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN Qkf QccK Qaj Qab Q0s Qaq Qbp.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qab Qav QAP QY1 QeL Qcr Q1N QVJ QaM Qkp Qcqu Qcqw.
Import QE2 QcrC Qcr8 QaU QRH Qaga QcrM QcrS QcrN QbD Qaq QcrV QcrI QdO Qdu QacV QcrL QcrH QcrJ QcrK QcmL QcrX.
  Section Walk.
Variables(K:list mlstring)(mark:prog 64->bool)(allow:funname->bool)(leaf cut:prog 64->bool)(effect:funname->list(exp 64)->bool).
Context {F:Type}(root:prog 64)(start:state 64 F)(L:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis coded:code start=Yi.
Hypothesis closed:forallb(YaF mark allow)(functions guestAst)=true.
Hypothesis same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Hypothesis cut_sites:forall p s,cut p=true ->reached root start p s ->L s ->forall q t,reached p s q t ->mark q=true ->Site q t.
Local Abbreviation YjBs:=(Qcqi.YjBs K leaf effect root start L same leaves effects).
Local Abbreviation YjBq:=(Qcqi.YjBq K L same).
Local Abbreviation YjBo:=(Qcqi.YjBo effect root start L effects).
Theorem Ykrt p:walk K mark allow leaf cut effect(fun _ _=>false)p=true ->forall s q t,reached root start p s ->L s ->reached p s q t ->mark q=true ->Site q t.
Proof.
induction p;intros Check st site fin Root Init At Mark;cbn[walk]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Root)Safe At);congruence];match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;try exact(cut_sites _ st Stop Root Init site fin At Mark);apply andb_true_iff in Check as(Off&Check);apply Bool.negb_true_iff in Off;try discriminate Check;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path;pose proof(YJ _ _ coded _ _ Root)as Cs;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;destruct Check as(Free&Body).
exact(IHp Body _ _ _ Path(YjBq m val st Free Init)Tail Mark).
- destruct Check as((A&B) &Prefix);inversion Edge;subst.
+exact(IHp1 A _ _ _ Path Init Tail Mark).
+apply orb_true_iff in Prefix as[Bad|Keep].
{ pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence. }
exact(IHp2 B _ _ _ Path(YjBs p1 Keep _ _(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _))Init ltac:(eassumption))Tail Mark).
- destruct Check as(A&B);inversion Edge;subst.
match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end; [exact(IHp1 A _ _ _ Path Init Tail Mark)|exact(IHp2 B _ _ _ Path Init Tail Mark)].
- destruct Check as((Body&Ord) &Keep).
clear x u Edge Tail Path Cs.
remember(clock st)as fuel eqn:Fuel;revert st Fuel Root Init At.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->Root Init At.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence.
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
inversion Edge;subst.
+exact(IHp Body _ _ _ Path Here Tail Mark).
+match goal with B:evaluate(p,dec_clock st)=(?r,u),R:_ \/_|- _=>pose proof(YfF p Ord _ _ _ B)as Flow;pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl;destruct R as[->| ->];[|contradiction Flow];refine(IH(clock u)ltac:(lia)u eq_refl Path(YjBs p Keep _ u _ Here B)Tail);eapply reached_child;[exact Root|eapply while_body_run;eassumption]end.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
rewrite orb_false_r in Check.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ Cs E Check)as Bad;pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence end.
- destruct Check as(((Allowed&Free) &Rest) &Effect);rewrite orb_false_r in Allowed;inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allow closed _ _ _ _ _ _ Cs E Allowed)as Bad;pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence end.
+apply orb_true_iff in Effect as[Bad|Eff].
{ pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence. }
match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return ?w),?z) |- _=>refine(IHp Rest _ _ _ Path(YjBq m w _ Free(YjBo _ st m0 l _ _ _ w z Root Eff _ Init E B))Tail Mark);split;reflexivity end.
Qed.
End Walk.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Scratch:Yb6 caller Yc1 Yc0 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKT O item bs arr tx msg(Yy0 bo rcs j).
Hypothesis Facts:YjDW O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Local Abbreviation credit_live:=(QcrV.credit_live O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation credit_address:=(QcrV.credit_address O bs bo log caller rcs j).
Local Abbreviation YjGF:=(QcrV.YjGF O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation YjGH:=(QcrV.YjGH O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation YjGG:=(QcrV.YjGG O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts Writers).
Theorem credit_sites:Pk caller ->forall q u,reached Yb4 caller q u ->YjGD q=true ->credit_live u/\YjDS q=true.
Proof.
intros P q u At0 Mark0.
destruct create_walk as(Closed&Walk).
refine(Ykrt YWD YjGD late(fun _=>false)YjDS YjGE Yb4 caller credit_live(fun q u=>credit_live u/\YjDS q=true) (proj1(path_mapped _ _ _ _ M0 Root))Closed YjGF _ YjGG _ Yb4 Walk caller q u(reached_root _ _) (conj(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(YjDq caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p s Cut At Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[YjDS]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya5 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP YjGD late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yi)Quiet Next);congruence. }
destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.
Lemma credit_memory:Pk caller ->forall p args,YN p(strlit "create_ether")args ->forall a,credit_address a ->forall u b ls rt r t,reached Yb4 caller p u ->QJ.entry_call u(strlit "create_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->memory t a=memory u a.
Proof.
intros P p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:YjGD p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites P p u At Mark)as(Inv&Cut).
assert(Effect:YjGE(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with YjDS(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true&&sender_args args=true)in Cut;cbn in Cut.
change(sender_args args&&true=true);rewrite Cut;reflexivity. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(YjGG p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(YjGH _ a After Addr)(eq_sym(YjGH _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed&Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(YeP _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(YdTw _ _ Closed(b,set_locals ls(dec_clock u))Cu Good err t E).
Qed.
Theorem credit_frames out logs:Pk caller -> (forall a,YjFo caller out logs a ->credit_address a) ->YjG9 caller out logs/\ forall p args,YN p(strlit "create_ether")args ->YcR Yb4 caller(field_word bo rcs)p(strlit "create_ether")args.
Proof.
intros P Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold YjFs in*;rewrite(credit_memory P p args Here a(Cells a In)u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_&_&_&_& (_&Steady) &_).
unfold field_word in*;rewrite(credit_memory P p args Here _(or_introl Steady)u b ls rt r t At Enter E Finish);exact Same.
Qed.
  Theorem Ykru out logs hp:Pk caller ->Ya caller(strlit "out")out ->Yl caller out 16=panSem.Word logs ->Yn caller hp ->w2n out+96<=w2n hp<=w2n Yy ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out -> (forall a,YjFo caller out logs a ->credit_address a) ->YjFl caller out logs hp.
Proof.
intros P Out Slot H Fit Front Above Room Cells.
destruct(credit_frames out logs P Cells)as(Logs&_).
destruct Facts as(Bo&_).
assert(Apart:forall a,YjFo caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_&Off)|(Hi&_)].
- assert(W:Yy0 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yo in Hi by(pose proof(w2n_lt hp);lia);lia. }
refine(YjGA caller bo out logs hp(path_mapped _ _ _ _ M0 Root)Out Slot _ Bo Apart Logs).
exists hp;split;[exact H|lia].
Qed.
End Before.
  Theorem Ykrv {F}(s:state 64 F)out logs base:mapped s ->logs<>n2w 0 ->YEx s logs(YrT YG base) ->YjFl s out logs base ->forall en,reached Yb4 s(Yh guestFn_encode_receipt)en ->YjFk en.
Proof.
intros M Nz Data Carry en At.
destruct(YjFZ s en M At)as(u&v&ls&rt&U&V&Enter&Eq).
destruct(Carry u U)as(Out&Slot&(hp&Hp&Low&Hi)&Keep).
destruct(YjFg u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
pose proof(YJ _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")logs)by(rewrite Eq;exact(YjFa v logs ls rt Cv L Enter)).
assert(He:Yn en hp)by(unfold Yn;rewrite Eq;change(Yn v hp);unfold Yn;rewrite G;exact Hp).
assert(Ke:forall a,YjFh s logs a ->memory en a=memory s a).
{ intros a In;rewrite Eq;change(memory v a=memory s a);rewrite Mem;exact(Keep a In). }
destruct(YjFj s en logs _ _ hp Data Low Ke)as(Rows&_).
intros h Hh _.
assert(h=hp)by(unfold Yn in Hh,He;rewrite He in Hh;now injection Hh);subst h.
exists logs;exact(conj Le Rows).
Qed.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Section Closed.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
  Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma prefix_query s key ret t:reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
exact(YjBM O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(Ends _ _ _ _(YdV5 start caller s(evaluate_decls_functions _ guestAst s0 D)Root At)Ev)World Ps A K).
Qed.
Lemma prefix_held:YjGP O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in*.
assert(In0:reached Yb4 caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:YyB start caller b en)by(split;[exact In0|exact(reached_trans _ _ _ _ _ _ Root(Y7m _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(YjCJ bs tx log msg fence first u ls key K)as Ke.
pose proof(YjE9 input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,YyB start caller(Yh guestFn_get_account)s ->Pk s ->Ya s(strlit "addr")key0 ->Key s key0 ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
exact(YjE8 O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0(YjE9 input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(Ends _ _ _ _(proj2 Ats)Es)). }
refine(YjDt u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y5B u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(YjE6 O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(Y5B u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(YjE7 O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem Ykrw:del<>n2w 0 ->forall en,reached Yb4 caller(Yh guestFn_encode_receipt)en ->YjFk en.
Proof.
intros Nz;destruct Storage as(Scr&_&Early0&_& (Out&_) &Pub).
destruct(Pub Nz)as(logs&hp&Slot&Nonzero&High&H&Fit&Data&Front&Above&Room&Cells).
refine(Ykrv caller out logs hp(path_mapped _ _ _ _ M0 Root)Nonzero Data _).
exact(Ykru O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr prefix_query be0 rcs skey fee j(YjGQ O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0 prefix_held out logs hp P Out Slot H Fit Front Above Room Cells).
Qed.
End Closed.
End Exit.
End QdOo.
Module QdOp.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu Qbv QbBK QahK ProtectedGlobal Qcrr Qcy QcA QcD QZ QT Qan Qah QQ QbM Qac Qai QJ QN Qat QG Qae Qa5 QcmF QcmD QaT Qay QaE Qby Qas Qau Qg7 QccK Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM QcrX QaQ Q5h QcrY Q6D Qd0b.
Import Qhj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrn QOY Q84 QTS Qj5 QbS QcvA QSJ Qwr QCd QuD QEA QSr QV6 QIg Qcsq Qd8s Qd8v Qd8z Qd0c.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd90.
  Definition Ykrx(start:S)lower:=forall site ls ret out,reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in reached QG.entry_call start Yd4 caller ->lower+13<=clock ret ->exists bs pl rows n bo arr tx log buf msg fence first,payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\w2n tx<=w2n out/\ Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96).
Theorem Ykry input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yoz start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjpX start(lower+1+1+1+1+1) ->Ykrx start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(Yay _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(YLO input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YJ1 input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjpZ _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YIl start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjpY _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Hit)as Ten.
destruct(YMu input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yl b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjIw start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Q84.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(Yyk input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
  destruct(YjLx input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yl sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm2.YcG bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
  pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjLy input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(YjpE input ctxt s0 k(lower+1)(lower+1+1+1)b en sc e bo arr pl rows n bs c raw stb rcs D U P Sponge CodeBo BsBo CBs Mb Seed Rcs RawEnd ArrStb At Guard Entry Linked Hit Indexed ltac:(lia)Fee FeeLinks)as(tx1&msg1&rd1&rn1&rc1&sd1&sn1&cap1&j1&Ts1&_&_&_&Bound&_&Away&_& ((_&Vr1&_) & (_&Vs1&_) &_)).
destruct(YjpD start en sc pub count M At Hit Pub Count)as(j&Index&Lt).
pose proof Facts as((Msg&_&_&_&_&Sk&Jl&_) &_&_& (Tabs&_&_&_&Warm&_) &_& (_&_&_& (Vr&_) & (Vs&_) &_) & (MsgP& (_&LogBo&BoArr&ArrTx&_) &_&SKO&_)).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YD bs)))in Sk;change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
rewrite Sk in Sk1;injection Sk1 as<-;rewrite Jl in J1;injection J1 as<-.
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
rewrite Ts in Ts1;injection Ts1 as<-.
set(V:=Yh6 raw rd rc stb sd scap)in*.
assert(Heap:exists hp:word 64,w2n rd+8*rc<=w2n hp/\w2n sd+8*scap<=w2n hp).
{ destruct Facts as(_&_&_&_&_& (_&_&_& (_&_&_&_&F1&_) & (_&_&_&_&F2&_) &_) &_);exists packet;exact(conj F1 F2). }
assert(Same:rd1=rd/\rc1=rc/\sd1=sd/\cap1=scap).
{ destruct Vr as(A1&_&A3);destruct Vr1 as(B1&_&B3);destruct Vs as(E1&_&E3);destruct Vs1 as(F1&_&F3).
rewrite A1 in B1;rewrite A3 in B3;rewrite E1 in F1;rewrite E3 in F3.
injection B1 as ->;injection F1 as ->;apply(f_equal(fun v=>match v with Word x=>w2n x end))in B3;apply(f_equal(fun v=>match v with Word x=>w2n x end))in F3;cbn beta iota in B3,F3.
destruct Heap as(hp&H1&H2);pose proof(w2n_lt hp);pose proof(w2n_lt tx).
pose proof(proj1(proj2(proj2(Bound rd1(8*rc1)ltac:(right;right;right;left;auto)))));pose proof(proj1(proj2(proj2(Bound sd1(8*cap1)ltac:(do 5 right;auto))))).
rewrite !w2n_n2w,!N.mod_small in B3 by lia;rewrite !w2n_n2w,!N.mod_small in F3 by lia;auto. }
destruct Same as(-> & -> & -> & ->).
assert(VB:forall b0 len,V b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n tx/\w2n bs+80<=w2n b0)by(intros b0 len I;apply Bound;right;right;exact I).
destruct(Position env Be)as(EnvBo&_&EnvLog);specialize(EnvLog log Jl).
assert(EnvTx:w2n(env+n2w 32)%w+24<=w2n tx)by lia.
  destruct Admit2 as(e2&pl2&rows2&n2&bo2&arr2&tx2&log2&buf2&Route2&Ts2&J2&Ac)eqn:AdmitE;clear AdmitE.
rewrite Ts in Ts2;injection Ts2 as<-;rewrite Jl in J2;injection J2 as<-.
destruct(Yiav start sc e2 _ bs pl rows n bo arr tx log buf msg fence first _ pl2 rows2 n2 bo2 arr2 buf2 M Route2 Sponge Tabs(proj1(proj1(proj2(proj2 Facts))))Warm Ac)as(world&item&Gaps&_&Live&JGap&_).
pose proof Cache as(hp&world0&item0&Hpc&_&Wc&_&Split).
assert(One:forall w q,Yaz sc w q ->w=world0/\Yq q=Yq item0/\forall p i,YV q p i ->YV item0 p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Wc as(N1& (_&A1) &_&_&R1).
assert(h2=hp)by(unfold Yn in Hpc,Hh2;rewrite Hpc in Hh2;now injection Hh2);subst h2.
assert(w=world0)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yq q=Yq item0)by(rewrite A1 in A2;now injection A2).
split;[reflexivity|split;[exact Addr|]].
rewrite(Ya9 sc hp hp q item0(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
assert(Low:forall w q,Yaz sc w q ->forall p i,YV q p i ->w2n p+i<=w2n bs \/w2n arr+128<=w2n p)by(intros w q L p i Sg;destruct(Split p i(proj2(proj2(One w q L))p i Sg))as[B|(B&_)];auto).
assert(VClear:forall w q,Yaz sc w q ->forall b0 len,V b0 len ->forall p i,YV q p i ->YU b0 len p i).
{ intros w q L b0 len I p i Sg;destruct(Low w q L p i Sg)as[B|B].
- pose proof(VB b0 len I);unfold YU;lia.
- destruct L as(h&Hh&_&_&_&Wq);refine(Away h w q Hh Wq b0 len p i _ Sg B);right;right;exact I. }
assert(AtItem:forall w q,Yaz sc w q ->forall p i,YV q p i ->YV item p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Live as(h&Hh&_&_&_&N1& (_&A1) &_&_&R1).
assert(h2=h)by(unfold Yn in Hh,Hh2;rewrite Hh in Hh2;now injection Hh2);subst h2.
assert(w=world)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yq q=Yq item)by(rewrite A1 in A2;now injection A2).
rewrite(Ya9 sc h h q item(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
set(A:=fun(b0:word 64)(len:N)=>V b0 len \/(b0=log/\len=YP) \/(b0=tx/\len=72)).
assert(Jb:16<=YP)by(vm_compute;discriminate).
assert(Sp:88<=w2n YG)by(vm_compute;discriminate).
destruct(Clears bo arr pl rows n bs c en sc els ret packet tx msg A Places State At Hit Enter Body ltac:(lia)Ts Msg)as(fence2&first2&Exit&After).
{ intros b0 len[I|[(-> & ->)|(-> & ->)]];[pose proof(VB b0 len I);lia|lia|lia]. }
{ intros w q L b0 len[I|[(-> & ->)|(-> & ->)]]p i Sg;[exact(VClear w q L b0 len I p i Sg)|exact(JGap p i(AtItem w q L p i Sg))|exact(proj1(proj2(Gaps p i(AtItem w q L p i Sg))))]. }
assert(RcsArr:w2n rcs+16*j+24<=w2n arr)by lia.
assert(RcsRaw:w2n rcs+16*j+24<=w2n raw)by lia.
assert(VTx:forall b0 len,V b0 len ->w2n b0+len<=w2n tx)by(intros b0 len I;exact(proj1(proj2(proj2(VB b0 len I))))).
destruct(YjpW input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j world item fence2 first2 D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Rc Enter Body ltac:(lia)Cont Facts Places Admit2 FeeLinks Bo Be Index Cf FeeKey EnvBo EnvLog EnvTx PlHi RowLo RowHi KeyLo KeyLog1 ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx Live)as(fence1&first1&Packet& (Top&Own) &_).
- intros b0 len[(-> & ->)|[I|(-> & ->)]]p i Sg.
+destruct(Low _ _ Live p i Sg);unfold YU,Ydl;lia.
+exact(VClear _ _ Live b0 len I p i Sg).
+destruct(Low _ _ Live p i Sg);unfold YU;lia.
- exact Exit.
- exact After.
- exact(Results en sc els ret packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j Places State At Hit Enter Body ltac:(lia)Facts Index ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx(fun w q L b0 len I=>proj2(After w q L)b0 len(or_introl I))).
- exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence1,first1;exact(conj Packet(conj Top Own)).
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcD QZ QT Qan Qq7 QQ Qai QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa8 Qat QZ QaP QaM QJ Qab Qa5 QQ Qac Qxb Qiz QzM.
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
Import QZ QaM QQ QbM Qbv Qac QJ Qa5 QN QG Q1f Qtu Qay QU8 QC9 QO2 QnI QqU Qms Qsg QcD QrT QzX QsN Qah Qu8 Qnq QIw QW2 QL1 Qby Qcrd QH7 QVP Qcrb QDo QM7 QPM Qcro Qcrn QOY QSO Qcsi Qcsc QuD QF1 QAm QbS QaJ Q84.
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
Import QG QN Qai QQ QZ QaM QcO Qa5 Qbv QJ Qab QzM Q9S QEA QV6 Q75 QrT Qah Qac Qcv8 Qcv9 QAK QH7 QOY QUU Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX Qhj QF1 QCn Qd3i Qd3h Qd65 Qd2Z Q9g Qd9A Qd9B Qiu Qd9C Qd9D QUJ Q5h Qd0b Qd98 Qd9E QdBY QdBZ QdBw QdC7 QdC8 Qrn QdDV QdDW Qd3Z Qd3W Qd90 QdBW QuZ Qfa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd90.
Local Opaque evaluate Yi guestAst.
Theorem Ykrz input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yoz start ->YIO start ->forall lower,lower<=clock start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Ykrx start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbR start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YwI input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(YjxW input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Y5V start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiC _ _ Setters) (Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjpX start(lower+1+1+1+1+1))by exact(YjxV input ctxt s0 k(lower+1)D(YjTH start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(YiC _ _ Setters) (Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(Yjl8 input ctxt s0 k(lower+1)D U P Seeds(Yk0Q start _(Yk0R input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(Yjkm input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk3e input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(Ykry input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdOp.
Module QdOq.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QdX QhP Qs1 QBz QBT QdJ7 QrO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y65.
Import QdJz QTf Qnc QagO.
Definition Y9h:prog 64:=match bloom_log_row with|Dec _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end.
Definition Yks0:=While(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y9h.
Lemma topic_round_budget F:@Yb7 F YE Y9h 1000000.
Proof.
refine(Ypu F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Y9h in change Y9h with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
Theorem Yks1 {F}(s:state 64 F)nt:mapped s ->Ya s(strlit "nt")nt ->Ya s(strlit "j")(n2w 0) ->w2n nt<=1048576 ->Qb4.Ybr s Yks0 1100000000000.
Proof.
intros M Nt J Le r t k E Good W.
pose proof(Yaap s(strlit "j")(strlit "nt")Y9h nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YDx nt)in B.
pose proof(YkTx nt 1048576 Le ltac:(vm_compute;reflexivity));lia.
Qed.
End QdOq.
Module QdOr.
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
Import Qb4 QaR Qe7 QU Qaz QbZ Qap QT QN QQ Qbt QdX QhP Qs1 QBz QBT QdJ7 QrO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y65.
Import QdJz QagO QdOq QxN.
Definition Yks2:=match bloom_log_row with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Definition Yks3:=match bloom_log_row with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Yks4:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "log");Const(n2w 16)]).
Definition next_row:prog 64:=Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]).
Definition Yks5:=Dec(strlit "nt")One Yks4(Dec(strlit "j")One(Const(n2w 0))(Seq Yks0 next_row)).
Example whole_row:bloom_log_row=Dec(strlit "log")One Yks2(Seq Yks3 Yks5).
Proof. reflexivity. Qed.
Lemma Yks6 F:@Yb7 F YE Yks3 1000000.
Proof.
refine(Ypu F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Yks3 in change Yks3 with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
Lemma next_row_price F:@Yb7 F YE next_row 4.
Proof.
refine(Ypu F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];unfold next_row;open_step;gwalk;unfold after;lia.
Qed.
Definition Yks7 {F}(s:state 64 F):=forall v u n,eval s Yks2=Some v ->evaluate(Yks3,set_var(strlit "log")v s)=(None,u) ->eval u Yks4=Some n ->exists nt,n=ValWord nt/\w2n nt<=1048576.
Theorem Yks8 {F}(s:state 64 F):mapped s ->Yks7 s ->Qb4.Ybr s bloom_log_row 1200000000000.
Proof.
intros M Count;rewrite whole_row.
set(k:=declaration_work Yks5(1+(1100000000000+4))).
assert(B:Qb4.Ybr s(Dec(strlit "log")One Yks2(Seq Yks3 Yks5)) (declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YT2;intros v V.
apply YxV;[intros r t j;apply(Yks6 F);exact M|].
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
unfold k;apply YT2;intros n N z[= <-].
destruct(Count v u n V Run N)as(nt& -> &Small).
apply YxV.
- apply(Yks1 _ nt);[exact Mu| | |exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdOr.
Module QdOs.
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
Import QN QT QU Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import QagL QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0.
Import SiteTracker QJ Qagp Qagq.
Import QcC Qav QTJ QcrF.
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Local Abbreviation bl:=(Yh guestFn_logs_bloom).
Definition Yks9(p:prog 64):bool:=match p with|Seq(panLang.Call _ f[Var Local k;Const n])(Dec j _ _ _)=>bool_decide(f=strlit "memzero" /\ k=strlit "out" /\ n=n2w 256/\ j=strlit "n") |_=>false end.
Definition YksA(f:funname):=bool_decide(f=strlit "logs_bloom").
Definition YksB(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YksA f|_=>false end.
Definition YksC f:=receipt_callee f&&negb(bool_decide(f=strlit "encode_receipt")).
Example bloom_checks:forallb(Yrn Yks9 YksA)(functions guestAst)=true/\ forallb(YaF(Yip Yks9(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip Yks9(fun _=>false))(fun _=>true)enc=true/\ forallb(YaF YksB YksC)(functions guestAst)=true/\ forallb(YaF(fun _=>false)YksC)(functions guestAst)=true/\ excludes_site(fun _=>false)YksC enc=true/\ List.filter YksB(Qcf.subs enc)=[YdUo].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YksD {F}(s t:state 64 F):code s=Yi ->reached enc s bl t ->exists u ls rt,lreach enc s YdUo u/\ QJ.entry_call u(strlit "logs_bloom")[loc "logs";loc "bloom"]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct bloom_checks as(D&P&Top&T&Fm&H&Only).
destruct(Ygi Yks9(fun _=>false)YksA D P enc s t bl C Top eq_refl At eq_refl)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold YksA in N;apply bool_decide_spec in N;subst f.
assert(Mk:YksB p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YNU YksB YksC enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter YksB(Qcf.subs enc)))by(apply List.filter_In;split;[exact(Qcf.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdOs.
Module QdOt.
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
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import Qae QagL Qad QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0.
Import SiteTracker QJ Qax Qagp Qagq.
Lemma YksE {F}(s en:state 64 F)key e tail n hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->lreach(DecCall key One(strlit "alloc")[e]tail)s YdUo en ->exists b,mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yy/\ lreach tail b YdUo en/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w n))).
Proof.
intros M H Fit Small V E.
destruct(QeL.Yl9 _ _ _ _ _ _ _ _ E)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Body)];[discriminate Bad|].
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with lreach _ ?x _ _=>exists x end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body Gl))).
Qed.
Ltac no_bloom R:=exfalso;pose proof(Qcf.lreach_sub _ _ _ _ R)as X;vm_compute in X;repeat destruct X as[X|X];discriminate X||contradiction.
Lemma YksF {F}(s en:state 64 F)g y no:lreach(Seq YdUo(YdUm g y no))s YdUo en ->s=en.
Proof.
intros R;destruct(QeL.lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|(m&_&Right)]];[discriminate Bad| |no_bloom Right].
destruct(QeL.lreach_first _ _ _ _ Left)as[(_&E)|(p&u&E&_)];[symmetry;exact E|inversion E].
Qed.
End QdOt.
Module QdOu.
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
Import QaA.
Import Parameters.
Import QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QaA.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0 QdOr QaA.
Definition YNn {F}(s:state 64 F)hp out st pad front:=mapped s/\Ya s(strlit "out")out/\Yn s hp/\ Yb6 s st pad front/\ w2n hp<=w2n Yy/\w2n out<=heapEnd/\w2n out+256<=w2n hp.
Theorem YksG {F}(s:state 64 F)hp out st pad front data i n:YNn s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->i<n ->YjEi s data n ->YrT front out(Yqc s data i+n2w 16)%w ->Yks7 s.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(YjEn s data i v P I Read)as ->.
set(row:=Yqc s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:QagO.bloom_inv s hp out st pad front a u).
{ refine(QagO.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(QagJ.Y31 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QcrB.bloom_inv s hp out st pad front a u).
{ refine(QcrB.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QagJ.Y31 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qbu.Y8(memory s)row 16);split;[|exact(proj1(Rows i Active))].
rewrite(YjEo u row 16 z L Field);unfold Qbu.Y8;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
End QdOu.
Module QdOv.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import QagL Qad QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0.
Import QdOu QdL.
Lemma YksH {F}(s t:state 64 F)hp out st pad front:YNn s hp out st pad front ->evaluate(QagO.bloom_log_row,s)=(None,t) ->YNn t hp out st pad front/\ forall a,YrT front out a ->memory t a=memory s a.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)Run.
assert(High:forall a,w2n front<=w2n a ->w2n Yy<=w2n a ->QcrB.bloom_inv s hp out st pad front a t).
{ intros a A B.
assert(Safe:QcrB.bloom_safe s hp out st pad front a QagO.bloom_log_row).
{ unfold QagO.bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply QcrB.bloom_dec;[discriminate|]|apply QcrB.bloom_seq|apply QcrB.bloom_while;[reflexivity|]|apply QcrB.bloom_assign;discriminate|apply QcrB.bloom_add;[exact Hi|exact Cap|exact A|exact B|lia|vm_compute;reflexivity]]. }
exact(Safe s t(conj M(conj O(conj H(conj S eq_refl))))Run). }
assert(Low:forall a,w2n front<=w2n a ->w2n a+8<=w2n out ->QagO.bloom_inv s hp out st pad front a t).
{ intros a A B.
assert(Safe:QagO.bloom_safe s hp out st pad front a QagO.bloom_log_row).
{ unfold QagO.bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply QagO.bloom_dec;[discriminate|]|apply QagO.bloom_seq|apply QagO.bloom_while;[reflexivity|]|apply QagO.bloom_assign;discriminate|apply QagO.bloom_add;[exact Hi|exact Cap|exact A|lia|exact B|vm_compute;reflexivity]]. }
exact(Safe s t(conj M(conj O(conj H(conj S eq_refl))))Run). }
split.
- destruct(High(n2w(2^64-1))ltac:(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt front);change(dimword 64)with(2^64)in*;lia)ltac:(vm_compute;discriminate))as(Mt&Ot&Ht&St&_).
exact(conj Mt(conj Ot(conj Ht(conj St(conj Hi(conj Cap Fit)))))).
- intros a(A& [B|B]);[exact(proj2(proj2(proj2(proj2(Low a A B)))))|exact(proj2(proj2(proj2(proj2(High a A B))))) ].
Qed.
End QdOv.
Module QdOw.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO.
Import ast.
Import QagL QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0 QdOr.
Import QdOu QdL QdOv Qbt QlD QaO Qdx QdO Qap Qaz.
Local Abbreviation row:=QagO.bloom_log_row.
Local Abbreviation rows:=QagO.bloom_rows.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=YNn s hp out st pad front/\ YEx s logs(YrT front out) /\ Ylg s logs=n/\ Ya s(strlit "p")(Yl8 s logs) /\ Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma rows_work {F}(s:state 64 F)hp out st pad front logs n:row_inv s hp out st pad front logs n n ->Qb4.Ybr s rows(YE rows+(YE rows+1200000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(Yn7 YE(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>row_inv s hp out st pad front logs n fuel)1200000000000); [|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(Yeio x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yeim in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(Yks8(dec_clock x) (proj1 Setup) (YksG(dec_clock x)hp out st pad front(Yl8 x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L))))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfF row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YksH(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
pose proof(proj1(Y32 x u logs _ Layout Keep))as LayoutU.
assert(Cn:Ylg u logs=Ylg x logs)by(unfold Ylg,Qbu.Y8;rewrite Keep by exact C;reflexivity).
assert(Cp:Yl8 u logs=Yl8 x logs)by(unfold Yl8,Qbu.Y8;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybf(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybf(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(Yhx(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
End QdOw.
Module QdOx.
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
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import Qae QagL Qcr QaP QagM QagN QpZ QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0.
Import QdOu QdL QdOv Qbt QlD Qap Qaz.
Local Abbreviation row:=QagO.bloom_log_row.
Local Abbreviation rows:=QagO.bloom_rows.
Import QdOw QxN Qb4 QhP Qs1 QBT QdJ7 QdJz QdX.
Definition clear_bloom:=YGF(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Yb7 F YE clear_bloom 1000000.
Proof.
refine(Ypu F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YGF,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YYx;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Yb7 F YE(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Ypu F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:YNn s hp out st pad front ->Ya s(strlit "logs")logs ->YEx s logs(YrT front out) ->Qb4.Ybr s(Yh guestFn_logs_bloom)5200000000000000000000.
Proof.
intros Setup Logs Data;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=5200000000000000000000-2000000).
assert(Q:Qb4.Ybr s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply YxV;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQv s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YEx u logs(YrT front out)).
{ refine(proj1(Y32 s u _ _ Data _));intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
apply YT2;intros n Nv p Pv i[= <-].
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg u _ _(n2w 8)Lu)(Qbu.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg d _ _(n2w 0)Ld)(Qbu.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yl8 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yl8 u logs))d)).
assert(Init:row_inv head hp out st pad front logs(Ylg u logs)(Ylg u logs)).
{ assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H).
assert(Su:Yb6 u st pad front)by(unfold Yb6;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ylg;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(YxV rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YE rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdOx.
Module QdOy.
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
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Import QcrC Qcr1 Qcr0.
Import SiteTracker QJ Qagp Qagq.
Import QdOt QdOx QdOu Qb4.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->Qb4.Ybr(set_locals ls(dec_clock en))p 5200000000000000000000.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YEx s logs(YrT front buf) ->lreach(YdUp g yes no)s YdUo en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data R.
destruct(YksE s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YksF _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb6 en st pad front)by(unfold Yb6 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qb4.Ybr ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _).
destruct(Y32 s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &_).
assert(Shift:forall a,YrT front buf a ->YrT front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y30 in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QdOy.
Module QdOz.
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
Import QN QT QU QQ Qbb QZq Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QaO.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp Qagq QagJ Qago.
Import QcrC Qagr Qcr8 Qcr2 Qcr5.
Import QcrD QdOt QdOy SiteTracker.
Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:mapped s ->Yn s hp ->w2n buf<=w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YEx s logs(YrT front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->lreach(receipt_fields guard g yes no)s YdUo t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yy+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yo;lia).
destruct(QeL.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(QeL.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjFG s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdSX "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yo;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(QeL.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(QeL.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(Y1p(loc "cumulative_gas"),v)=(None,y))by(exact(YdUu _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YI _ _ _ _ Status M).
destruct(YbEp v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yo;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybf(strlit "start")(Y1p(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yn y hp)by(unfold Yn;rewrite Gy';exact H).
assert(Layout:Yb6 y st pad front)by(unfold Yb6;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybf(strlit "logs")(Y1p(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,YrT front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y30 in Free;rewrite Area by lia;apply W;lia. }
destruct(Y32 s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YI _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY Scope).
Qed.
End QdOz.
Module QdP0.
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
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp Qagq Qago Qagr Qbc.
Import QVJ QcrD Qcr8 Qcr2 QcrC Qcr5.
Import QdOt QdOy QdOz SiteTracker QJ.
Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "logs")logs ->YEx s logs(YrT front hp) ->lreach(Yh guestFn_encode_receipt)s YdUo t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(QeL.Yl9 _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Bound M).
assert(Hb:Yn b hp)by(unfold Yn;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y32 s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YjEt entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdUw=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdUw;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(YksE b t(strlit "buf")YdUw _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb6 c st pad front)by(unfold Yb6 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybg _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybg _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(QrD.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdUx "succeeded")(YdUx "tx_type")YdUy YdUz)head YdUo t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,YrT front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y32 s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdP0.
Module QdP1.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qac Qbb.
Import Qc7 Qdr ProtectedGlobal Qea.
Import QE2 QVJ QaP.
Import QAP QcrF QcrC Qcr8.
Import QcrK QdOs QdP0 QdOy.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:mapped s ->Ykg(Ylf(w2n out+96))s ->YdUI s out ->reached Yb4 s(Yh guestFn_encode_receipt)en ->YjFk en ->forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->Qb4.Ybr t(Yh guestFn_logs_bloom)5200000000000000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdVL s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdVK s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YksD en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdP1.
Module QdP2.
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
Import QaR Qe7 Qaz QbZ Qap QT QN Qbt QdX QhP Qs1 QBz QBT QdJ7 QrO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y65.
Import QsA.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiN(w2n(p-(d+n2w 9))%w)|_=>800 end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(Yhwe F)|exact(Y8m F)|exact(Yhwk F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiN ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsB(w2n n)|_=>0 end)YNd);(strlit "rlp_finish_list",priced finish_steps(fun _ _=>True))].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(Yhwn F)|exact(finish_list_spec F)]. Qed.
Definition enc_price:N:=100000000000000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000000000000*i.
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t); (strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r); (strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q); (strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\ w2n t<=Ycp+100/\b<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh Yd0 str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body ZIP map List.map fst snd List.app rev List.rev YhsE YdxF priced returns Yfg pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with|- _/\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:YiN n<=1000000000000.
Proof. unfold YiN,Yg9;lia. Qed.
Lemma short_string n:YsB n<=1000000000000.
Proof. unfold YsB,Yg9;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with|- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with|- 800+YiN ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=unfold after,enc_price,Ycp in*;repeat match goal with|H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H|H:?c<=YsB ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H end;repeat match goal with|H:?c<=1100000000000|- _=>revert H|H:?c<=1000000000000|- _=>revert H end;clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Yb7 F YE(Yh guestFn_encode_logs)enc_price.
Proof.
refine(Ypu F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(Ygw w(lg+n2w 0)%w) (Ygw w(lg+n2w 8)%w);intros p n.
apply(YeY(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i&q&In& -> &Pay);reduce;pose proof(Y3N _ _ In)as Top;unfold Yg9 in Top.
assert(Rest:a<=50000000000000000000000)by lia.
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in*;try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsB,Yg9 in*;lia].
values.
match goal with|- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(Yhvw T m p l w a kx kb kn kr eq_refl _)end.
match goal with|- context[Seq(While _ _) ?q] =>set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsB,Yg9 in*;lia].
change(w2n(n2w 20:word 64))with 20 in*.
cbn[YNd]in H3.
destruct H3 as(L&_&_&Hi&Fit).
apply(YeY(topics_state p n lg d i q(Ygw u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(Ygw w' (Ygw u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,Ycp in*;lia.
- unfold after,YsB in*;lia. }
intros l v b(j&t&old& -> &Small&Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,Ycp in*;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,Ycp,YsB,Yg9 in*;lia].
destruct v0 as[[x]|?|? ?];cbn[YNd]in H6;try solve[tauto].
destruct H6 as(_&_&Lo&_&Safe).
change(w2n(n2w 32:word 64))with 32 in*.
enc_reduce;split;[apply Hx;unfold after,Ycp,enc_price,YsB in*;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,Ycp in*;lia).
unfold after,YsB in*;lia.
- unfold tail;enc_reduce.
abstract(repeat first[progress values|unknown|match goal with|- _/\ _=>split| |- forall _,_=>intro end];try exact I;try solve[apply Hx;tail_pay Cost Small Rest Pay];exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]];tail_pay Cost Small Rest Pay).
Qed.
End QdP2.
Module QdP3.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK ProtectedGlobal Qcrr QbM QcmF QcmD QaT Qas Qau Qg7 QccK Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QcrX Q5h QcrY Qd0b.
Import QN QT QG QQ QJ QaM QcC QaW Qav QA4 Qa5 QbV QkD QdV Qbv Qea Qdr QE2 QcrK Q6D Qaf Qd8 QfV Qcqj.
Import Basic HostMemory.
Import QcK QcL Qgf Qxp Qdk QeT IRBackCapBuilderShift.
Import QdOo QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition after_message(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition YksI(p:prog 64):=match p with DecCall k _ f _ q=>bool_decide(k=strlit "out")&&bool_decide(f=strlit "process_message_call")&&after_message q|_=>false end.
Example after_message_sites:forallb(Yrn after_message(fun _=>false))(functions guestAst)=true/\ forallb(YaF(Yip after_message YksI)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip after_message YksI)(fun _=>true)QG.entry_call=true/\ after_message QG.entry_call=false/\after_message Yd4=true/\after_message Ybfo=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yd4 Ybfo Ybe YhS.
Lemma message_decl:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)).
Proof. exact output_wrapper_decl. Qed.
Theorem YksJ(start caller:S):mapped start ->reached QG.entry_call start Yd4 caller ->exists site ls ret out,reached QG.entry_call start YcQ site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One/\ evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) /\ caller=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret).
Proof.
intros M At;destruct after_message_sites as(A&B&E&N&Y&Sysn).
destruct(Ygi _ _ _ A B _ _ _ _(proj1 M)E N At Y)as(p&u&Rp&Edge& [Par|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Par.
cbn[YksI]in Par;apply andb_true_iff in Par as(Par&Q);apply andb_true_iff in Par as(K&Fn).
apply bool_decide_spec in K;apply bool_decide_spec in Fn;subst.
match type of Rp with reached _ _ ?b _=>assert(Hit:invokes_name(strlit "process_message_call")b=true)by(cbn[invokes_name];apply bool_decide_spec;reflexivity);pose proof(Yc3(invokes_name(strlit "process_message_call"))QG.entry_call start u b(proj1 M)Rp Hit)as Found;change(List.In b(YUM(strlit "process_message_call")))in Found end.
destruct route_callers as(_&_&_&_&_&Only&_);rewrite Only in Found.
destruct Found as[Sys|[Ord|[]]].
{ pose proof(eq_trans(eq_sym(f_equal YdJO Sys))YdJP)as T;cbn[YdJO]in T;subst;congruence. }
rewrite<-Ord in Rp;rewrite<-Ord in Edge;clear Ord Hit.
unfold YcQ in Edge;inversion Edge;subst.
- exfalso;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>rename H into Enter end.
pose proof(Yb32 _ _ A u _ _ _ _ _(YJ _ _(proj1 M)_ _ Rp)Enter Y)as Z;discriminate Z.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>rename H into Enter end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename H into Run end.
pose proof(YJ _ _(proj1 M)_ _ Rp)as Cu.
destruct(Y5B u _ _ _ _ _ _ _ _ Cu Enter message_decl)as(Eb&_);subst.
assert(In0:reached QG.entry_call start Ybe _)by(eapply reached_child;[exact Rp|eapply bound_run;exact Enter]).
destruct(Yzc _ _ _(YJ _ _(proj1 M)_ _ In0)Run)as(out& -> &_).
match type of Run with evaluate(_,set_locals ?ls _)=(_,?z)=>exists u,ls,z,out end.
split;[exact Rp|split;[|split;[exact Run|reflexivity]]].
match goal with H:shape_of _=_|- _=>idtac end.
exact Enter.
Qed.
  Definition YksK(caller:S)(good:word 64->Prop):Prop:=exists out,Ya caller(strlit "out")out/\Ykg(Ylf(w2n out+96))caller/\YdUI caller out/\ (good out ->forall en,reached Yb4 caller(Yh guestFn_encode_receipt)en ->YjFk en).
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
  End Facts.
End QdP3.
Module QdP4.
Import QU QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QaH Qlr QcB QN Qae Qbs Qbq QaR Qa4 QY Qaf Qab Qad Qao Qha.
Import HostMemory.
Import Qcb3 Qyc QwE QRa Qcd3 Qcd5 QcU Qas QT Qdv QQ Qac QJ QcST QcSQ QcSR Qnt QcB QN Qak.
Import alignment.
Import Qcd6 Qcd0 Qcd7 QcWW Qcd5 QclZ Qclb Qckt Qcks Qcko QceP QhQ QfY Qccz Qas Qdv QZ.
Import SourceSemantics.
Import QbRC QZ QT QU Qaa Qao QQ Qac QJ QaV QcB QY Qat Qae Qbs Qad QcdD QwE QRa QcdE Qcke Qyc Qckn QJ5 Qab Qas Qfp Qcko QN Qckr Qcks Qcki Qckp Qckq Qdv Qckk Qckm QcU QcF QcGi.
Import extra.
Import asm.
Import Qaa Qab QN Qat Qau Qae.
Import lemmas.
Import QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcaj.
Import Qai Qao ProtectedGlobal QU QG Qaf Qab QY.
Import Qyc Qas QT QQ Qac QJ QcWW QcB QN Qat Qae Qak Qui Qcd0 QX6 Qcd7 Qcam QcST QQN Qcb3 Qad Qcks Qckt Qclc Qd1F Qcd8 Qdv QcwX Qah Qb4g QcWr Qd9F Qxw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QT QQ QcU Qac QJ Qckj QcB QN Qak.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc Qdv QJ5 Qckk Qfp QU4 Qckn Qxw Qmq QcGi Qcko Qckp Qcki.
Import QcU QJ Qaf QT QN QcF QQ QG QY Qac Qbs Qae Qao Qad Qaa ProtectedGlobal QU.
Import Qdu Qab QbR9 Qckg QZ QlD.
Import extra.
Import QbR9 QcGi QEm QaM QjP QcU QdV QCQ Qfv QaWV QdR Qdu Qab QQ QG Qac QY QJ Qaf Qao Qae Qad Qbs QN QT QU Qak QaV QbL Qbv QaH.
Import SourceSemantics.
Import Qcke Qyc Qckh QcGl Qai QcF Qah.
Import QcWX Qckh Qckr Qckp Qckg Qcki Qd8J Qcod Qd6A Qd69 Qd6e Qd6f Qd72 Qd73 Qd74 Qd75.
Import Qd77.
Import Qd78 Qcx3 Qcm1 Qcx2 Qc7 QcwX Qcx4 Qcx5 Qcx6 Qln Qa8 Qd1C Qckt Qclc Qckc Qcks Qd1E Qcd0 Qd8G Qd8H.
Import Qcwb Qd1F Qcd8 QVH QWR Qhx Q4A Q2U QSX QXN QVh QEP QT6 QGy QcO QWq Qaw Qah QfG QyC Qai QO1 Qj5 Qfv QG QQN QcxV QnI Qms QYr Q0A QX6 QcvO Q2V QQR QL9 Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qcvv QcvP Qfa Qcvy Qcvz QjB QcPg QcTj QRs Qa3 Qau QYg QcwZ Qcwa QSJ Qcvw QdV QaX Qa5 QY7 Qnq Qic QkT QaJ Qcm0 Qcx1 QcyB Qcz6 Qd1G Qd67 Qqs Qbv Qd68 Qd79 Qcx7 Qd7A Qd7x Qd8A Qd8M Qd8L Qd8F Qd8J Qd8N Qd8H Qd76 Qd82 Qd8E Qd8O Qd8I Qd8B Qd8P Qd7w QcxW QcxU QlH QcxS QcxZ QcxX Qd8R Qd8S Qd8T Qd8d Qd8c Qd8e Qd8Q.
Import FrameIterationWork.
Import QaH Qlr Qbq QaR Qa4 Qaf Qha Qcb3 Qcd3 QcST QcSQ QcSR Qnt Qak Qcd6 Qcd0 Qcd7 QcWW Qcd5 QclZ Qclb Qckt QceP QhQ QfY Qccz.
Import QbRC QZ QT QU Qaa Qao QQ Qac QJ QaV QcB QY Qat Qae Qbs Qad QcdD QwE QRa QcdE Qcke Qyc Qckn QJ5 Qab Qas Qfp Qcko QN Qckr Qcks Qcki Qckp Qckq Qdv Qckk Qckm QcU QcF QcGi.
Import asm.
Import Qaa Qab QN Qat Qau Qae.
Import lemmas.
Import QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcaj.
Import Qai Qao ProtectedGlobal QU QG Qaf Qab QY.
Import Qyc Qas QT QQ Qac QJ QcWW QcB QN Qat Qae Qak Qui Qcd0 QX6 Qcd7 Qcam QcST QQN Qcb3 Qad Qcks Qckt Qclc Qd1F Qcd8 Qdv QcwX Qd8f Qd8O QuW Qiu.
Import SourceSemantics.
Import Qad QVe QbY QaR QaM QIS QJk Qc7 QVH QWR Qhx Q4A Q2U Qas QSX QXN Qaa QcF QVh Qak QEP QT6 QGy.
Import QcO QWq QZ QT QU Qaw Qah QQ QaH QfG QyC Qac Qai QJ Qab QO1 QcB Qj5 Qfv QY QN QG Qae Qbs Qiu QuW Qtf QcTo QcT9 Qcr5 QRa QQN QYr Q0A QX6 Qat Qao.
Import QcvO Q2V QQR QwE QL9 Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qaf Qcvv QcvP Qfa.
Import Qcvy Qcvz QjB QcPg QfY QcTj QJ5 QRs Qa3 QlH.
Import Qau QYg Qcwa Qcx7 QSJ Qcvw QdV QaX Qa5 QY7 Qnq Qic QkT QaJ Qcm0 Qcx1 QcyB QcxX Qcz6 Qd1G Qd67 Qyc QaV Qqs Qbv Qd68 Qdv Qnh QdAo QcxT QcrJ Qcr2 Qcr0 Qd8t QcwZ Qd9F QdA1 QdA2 QdAn QdAp QdAq QdA3 Qcr8 QcrC QCQ QbRC QcxV QdAw Qd8c Qd8d Qd8f Qd8S QdB0 QdAr QdAs QdAt QdAu Qd0m.
Import QdB4 QdB6 Qd7w Qd82 QdB7 QdB8 QdBB Qb4g QbRi Qd9H QdBF QdBG QaT Qd9k QdBH QdBI QdBX Qd90.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdBY.
Local Example body_message_site:prefix_target(YoX(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjc).
Proof. vm_compute;reflexivity. Qed.
Definition YksL(start:S)cut:=forall site els msg packet c frame last,reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->Ya(set_locals els(dec_clock site))(strlit "msg")msg ->Yn site packet ->reached Ybe(set_locals els(dec_clock site))creation_body c ->Ya c(strlit "msg")msg ->evaluate(creation_body,c)=(Some(panSem.Return(ValWord frame)),last) ->cut<=clock last ->Yl last packet 16=Yl c packet 16.
Theorem YksM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->YksL start(lower+1+1+1+1).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits site els msg packet c child last Rsc Enter Me Top AtC Mc Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybe(set_locals els(dec_clock site)))by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(reached_trans _ _ _ _ _ _ At0 AtC)as Rc.
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
assert(Timed:forall p a r z,reached creation_body c p a ->evaluate(p,a)=(r,z) ->clock last<=clock z).
{ intros p a r z V E;pose proof(YaP _ _ _ _ V)as T;rewrite Run,E in T;exact T. }
destruct(Yhd _ _ _ _ body_message_site creation_body c c last _(reached_root _ _)Run)as(w&end_&Path&At&Slots&Eval).
destruct(Ykr _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
change(reached creation_body c Yfp w)in At.
destruct(YSa _ _ _ _ _ creation_body c w end_ _ At Eval)as(vs&q&lw&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ Mpc At)as Ms.
pose proof(Yak w _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0x _ _ _ _ _ _ _ _ Eval)as Tick.
assert(EnterW:QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Yco lw rt)by(exists vs;repeat split;try assumption;lia).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Mc).
assert(Men:Ya(set_locals lw(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Mw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Timed _ _ _ _ InTail Tail)as TimeT.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals w)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mw. }
pose proof(reached_trans _ _ _ _ _ _ Rc InTail)as Ren.
assert(FrL:Yj last=Yj last_)by(rewrite Close,End;reflexivity).
  pose proof(reached_trans _ _ _ _ _ _ Rc At)as Rw.
pose proof(YbD Yfp w Yfp w _ _ Yco lw rt(reached_root _ _)ltac:(split;reflexivity)EnterW)as WP.
change(reached Yfp w Yco(set_locals lw(dec_clock w)))in WP.
pose proof(reached_trans _ _ _ _ _ _ Rw WP)as Rp0.
destruct(YjNo _ mid msg fr(YJ _ _(proj1 M)_ _ Rp0)Men Child)as(o&ls&rt1&ch&t&fin&OpenAt&Mo&Mso&Ent&Open&EP&TailP&FrEnd& ->).
set(p:=set_var(strlit "child")(ValWord fr)(set_locals(locals o)t))in*.
pose proof(reached_trans _ _ _ _ _ _ Rp0 OpenAt)as Ro.
pose proof(reached_trans _ _ _ _ _ _ Rp0 EP)as Rp.
pose proof(YaP _ _ _ _ EP)as Tr.
rewrite Child,TailP in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ TailP)as Tl.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt1 fr msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open eq_refl Mso Mw Men Mo WP EP Rw)as(sc&c1&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&pk&stop&base&wide&_&_&_&Rc1&Path1&Entry&Inc&OpenS&_&_&_&WarmP&ReadsP).
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ AtC(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ WP EP))))as Tsite.
change(clock p<=clock site-1)in Tsite.
assert(pk=packet).
{ destruct(YjmV start site p(lower+1)YaA msg pk els M Base U P Rsc ltac:(lia)Enter Me(proj1 OpenS))as(H&_).
unfold Yn in H,Top;rewrite Top in H;now injection H. }
subst pk.
pose proof(Y9N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
pose proof OpenS as(_&NamesP& (Layout&_&_&Links&_) & ((Own0&_) &_) &_).
assert(c1=c).
{ pose proof Entry as(_&_&_&_&_&_&_&Src&_).
destruct(YjmV start site c1(lower+1)creation_body msg packet els M Base U P Rsc ltac:(lia)Enter Me Src)as(_&Down).
exact(YjxQ _ c1 c(YJ _ _(proj1 M)_ _ At0)Down AtC). }
subst c1.
pose proof Orders as(Nib&SpPl&PlBs&Cover&Geo&_&KeyLog&Room&Span&_&_&_&_&_&Lim).
set(e0:=set_locals lw(dec_clock w))in*.
set(a:=(packet+n2w 16)%w).
assert(Off:w2n a=w2n packet+16)by(apply Yo;pose proof(w2n_lt stop);lia).
assert(Cell:YC packet 40 a)by(split;lia).
  assert(W1:memory e0 a=memory c a).
{ pose proof Entry as(_&_&_&CoverB&_&BsKey&_&Src&_&_&_&Seed&Ln&_&_&_&Reg&_).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorB).
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ WP EP))as Tw.
refine(YjwX input ctxt s0 k(lower+1)c w e0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)CoverB Geo Src Rc Room Mc Seed Ln Path1 ltac:(lia)eq_refl Reg a _).
split;lia. }
assert(W2:memory p a=memory e0 a).
{ assert(U1:YB QG.entry_call start(lower+1+1))by(intros pp x f args b ls0 sh Pair R Here En Cu Aren;exact(U pp x f args b ls0 sh Pair R Here En ltac:(lia)Aren)).
assert(P1:YA QG.entry_call start(lower+1+1))by(intros tag x sp0 fp0 R Cu;exact(P tag x sp0 fp0 R ltac:(lia))).
change(w2n Yy)with scratchStart in Lim.
destruct(YTc input ctxt s0 k o ls rt1 t fr(lower+1)D U1 P1 Ro Ent Open ltac:(change(clock p)with(clock t)in*;lia)msg Mso ltac:(lia))as(_&HeapT).
change(memory t a=memory e0 a);rewrite HeapT by lia;exact(f_equal(fun m=>m a)(f_equal fst Mo:memory o=memory e0)). }
destruct(YjxS input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP TailP ltac:(lia))as(RowsF&W3).
destruct(Yjoc input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr(fun _ _=>False)D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP ltac:(intros ? ? [])ltac:(intros ? ? ? ? ? [])TailP ltac:(lia))as(Held&_).
assert(Fmid:Yj en=Yj fin)by(etransitivity;[|exact FrEnd];reflexivity).
assert(NamesC:YbF c log)by(pose proof Entry as(_&_&_&_&_&_&_&_&_&_&_& (_&Nm&_) &_);exact Nm).
unfold Yl;fold a.
rewrite(creation_packet_exit input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide c w mid last fr _ a D U P Cover Room Span Geo Nib SpPl ltac:(lia)KeyLog NamesC Rc Mc Run ltac:(lia)InTail(proj1(held_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(fun _=>False)fin fin en Fmid(conj Held(fun q(F:False)=>match F with end)))) (YjxL _ _ _ _ _ _ _ _ _ _ _ fin en Fmid RowsF)Cell).
transitivity(memory en a);[reflexivity|]. now rewrite(f_equal(@memory _ _)Fmid:memory en=memory fin),(W3 a Cell),W2,W1.
Qed.
End QdP4.
Module QdP5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import QU QhS QaM QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ Qbv QbL.
Import lemmas.
Import finite_map.
Import extra.
Import Qbv QnS QaX QaM Qgb Qbs QaH QZ QU Qac Qaa Qad QQ QN QT QJ Qab.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import Qas QZ QT QU Qa4 Qbq QaR QQ QaH QnS Qbv Qac QbL QJ Qab Qfv QN Qau Qbs.
Import alist.
Import option.
Import QN QT QU QQ Qbb Qaa Qcr2 QVJ Qcr8 QcrC Qcr5 Qcr0 Qao Qd1x Qd1y QcrJ QD7 Q2f Qad Qan QZ Qd9F QdA0 Qfv QbL.
Import panLang.
Import panSem panProps.
Import QdA0 Qd9F QdA2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdAq.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
  Lemma YksN {F}(s t en mid post last:state 64 F)(msg packet stop frame:word 64)O:mapped s ->reached Ybe s Yk1 post ->Yj post=Yj mid ->Ya post(strlit "out")packet ->Ya post(strlit "frame")frame ->evaluate(Yk1,post)=(Some(panSem.Return(ValWord packet)),last) ->Yj t=Yj last ->w2n msg+176<=w2n packet ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->w2n YG<=w2n msg -> (forall i,i<12 ->memory en(packet+n2w(8*i))%w=Word(n2w 0)) ->Yjrj en mid packet stop frame O ->Yl mid packet 16=Yl en packet 16 ->Yl t packet 24=Word(n2w 0) ->Yl t packet 16=Word(n2w 0).
Proof.
intros M ResultAt Post Out Named Result Final Room Layout Span96 Front Zero(Record&_&Facts)Kept Pub.
pose proof(table_heap_span _ _ _ _ Layout)as Span.
pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(w2n Yy)with 2952790016 in Span;change scratchStart with 2952790016 in Lo.
assert(Small:forall b i,w2n b+i<18446744073709551616 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i I;apply Yo;exact I).
assert(Apart:YjrV frame packet).
{ intros i j I J Eq;apply(f_equal w2n)in Eq.
rewrite !Small in Eq by(destruct I as[<-|[<-|[<-|[]]]];lia).
destruct I as[<-|[<-|[<-|[]]]];lia. }
pose proof(path_mapped _ _ _ _ M ResultAt)as Mp.
pose proof(Yjra post last packet frame _(proj1 Mp)Out Named Apart Result)as Fields.
assert(Pm:memory post=memory mid)by exact(f_equal(@memory _ _)Post).
assert(Tm:memory t=memory last)by exact(f_equal(@memory _ _)Final).
unfold YjrW,Yl in Fields;rewrite Pm,<-Tm in Fields;fold(Yl mid frame 160)(Yl t packet 16)(Yl t packet 24) (Yl mid frame 88)(Yl mid frame 136)(Yl mid packet 16)(Yl mid packet 24)in Fields.
destruct Fields as[(Quiet&_&Del)|(Same&_)].
- exfalso;destruct(Facts Quiet)as(hp&_& (tab&Slot&Table) &_).
destruct Table as(k1&k2&k3&k4&k5&k6&k7&_&_&_&_&_&_&_&_&_&_&_&_&_&Hold&_).
rewrite Slot,Pub in Del;apply(f_equal(fun v=>match v with panSem.Word x=>x end))in Del;cbv beta iota in Del.
destruct(Hold 0 ltac:(lia))as(H0&_);rewrite<-Del in H0.
vm_compute in H0;exact(H0 eq_refl).
- rewrite Same,Kept;exact(Zero 2 ltac:(lia)).
Qed.
End QdP5.
Module QdP6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QhS QaM QaX QZ Qa3 Qax Qa6 Qgq Qad Qaa Qbb Qbv QbL.
Import lemmas.
Import Qpl QjV QxA.
Import finite_map.
Import extra.
Import Qbv QxA QnS QjV Qd8 Qpl Qul QDX Qgq QaX QaM Qgb Qak Qba Qae Qbs Qb2 QjP QaV QaH QRE QZ QTX QU Qaa Qad QG QN QT QJ Qaf QY Qab QwB.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import Qas QZ QT QU Qa4 Qbq QaR QjV QaH QnS Qbv QbL Qaf QJ QaV Qab Qfv QY QN Qau QG Qbs Qbqf.
Import alist.
Import option.
Import QY QN QT QU Qbb Qax Qaa Qcr2 Qae QVJ Qcr8 QcrC Qcr5 Qcr0 Qao Qd1x Qd1y QcrJ QD7 Q2f Qad Qul Qbqf QZ Qd9F Qfv QbL.
Import panLang.
Import panSem panProps.
Import Qd9F QdA2 Qb4H QGe QCk QRE QcGl Qv9 QaB QbK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdAv.
Lemma YksO {F}(s t:state 64 F)base ret:Ya s(strlit "out")base ->empty_word s ->w2n base+96<=dimword 64 ->evaluate(Ytv,s)=(Some(panSem.Return ret),t) ->Yl t base 16=Yl s base 16.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YX4 ->scalar_field[]e).
{ intros d e H;cbn[YX4 List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSC _ _ _ _ _ Out Empty Flds Run)as(_&Keep).
apply Keep;intros d e D Eq.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YX4 List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as<- <-;auto. }
apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
Theorem YksP {F}(s t:state 64 F)msg packet:code s=Yi ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=Word(n2w 0) ->Yn s packet ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route stop ls rt dep v,reached Ybe s YdR route/\reached YdR route create_branch route/\ Ya route(strlit "msg")msg/\Ya route(strlit "out")packet/\ w2n msg+176<=w2n packet/\table_heap_frame s route packet stop/\w2n packet+96<=w2n stop/\ (forall i,i<12 ->memory route(packet+n2w(8*i))%w=Word(n2w 0)) /\ QJ.entry_call route(strlit "account_deployable")YEt(Yh guestFn_account_deployable)ls rt/\ evaluate(Yh guestFn_account_deployable,set_locals ls(dec_clock route))=(Some(panSem.Return v),dep) /\clock t<=clock dep/\ ((empty_word dep ->Yl t packet 16=Yl dep packet 16) \/creation_result route t dep msg packet).
Proof.
intros C Msg Region Cell Top Run.
destruct(Yhd _ _ _ _(proj1 YrZ)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route Ypo YhK s YdR route)in Steps.
destruct(YR1 s route YdR msg _ C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQi(strlit "out")YdR ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
pose proof(Yepv route last msg _ Arg Read E)as Guard.
pose proof(YJ _ _ C _ _ Visit)as Cr.
destruct(Ykr _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
assert(Ticks:clock t<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,E in T;exact T).
destruct Region as(hp&fp&sp&Arena&Ordered&Room0).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H,Top;rewrite Top in H;now injection H. }
subst hp.
destruct(YMQ s route YdR packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
pose proof(Yjrh s route YdR packet fp sp C Arena Ordered Steps)as Zero.
set(stop:=Yab packet(n2w 96))in*.
pose proof(proj1 Ptrs:Yn route stop)as TopR.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBi key(Reflected key In)s route YdR packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbJ _ _ _ _ Visit).
- exact(QTX.reached_byte_order _ _ _ _ Visit). }
assert(Room96:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
pose proof E as E0;rewrite(proj2 YrZ)in E.
set(sel:=If YM4 create_branch YLb)in*.
assert(Route:evaluate(sel,route)=evaluate(create_branch,route)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel Yk1,route)=(Some(panSem.Return(ValWord packet)),last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
assert(Left:reached YdR route create_branch route).
{ rewrite(proj2 YrZ);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ Guard). }
destruct(evaluate(create_branch,route))as[r post]eqn:Make.
assert(Good:finishes r).
{ destruct r as[r|];[|now left].
destruct(evaluate(create_branch,route))as[r0 p0]eqn:X in Make;injection Make as -> ->.
injection E as ->_;right;exists(ValWord packet);reflexivity. }
destruct(Yjvq route post r Cr Make Good)as(ls&rt&dep&v&u&Enter&Body&Sh1&Sh2&Tail& ->).
set(after:=set_var(strlit "dep")v(set_locals(locals route)dep))in*.
assert(Ea:reached create_branch route(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
assert(Td:clock t<=clock dep).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Left Ea)))as T;rewrite Run,Body in T;exact T. }
assert(OutA:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(MsgA:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg).
exists route,stop,ls,rt,dep,v.
refine(conj Visit(conj Left(conj Arg(conj Out(conj Room0(conj Layout(conj Span(conj Zero(conj Enter(conj Body(conj Td _))))))))))).
destruct(Yjvs after u r Tail Good)as[(w& -> &Stores)|(-> &Step&Call)].
- left;intro Empty;injection E as -> <-.
transitivity(Yl u packet 16);[exact(f_equal(fun m=>m(packet+n2w 16)%w)(f_equal(@memory _ _)Final))|].
exact(YksO after u packet _ OutA Empty Room96 Stores).
- right;cbn iota in E.
set(post:=YcU route u(strlit "dep"))in*.
destruct(YbDN post last _ E)as(o&frame&Wo&Fr).
destruct(Yqm _ _ _ _ _ Call)as(vals&p&binds&sh&ret&m&A&L&Exec& ->).
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)Cr)).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Ca D L)as ->.
assert(Value:ret=ValWord frame).
{ unfold post,Ya,YcU in Fr;cbn[set_locals locals]in Fr;rewrite FLOOKUP_pan_res_var_thm in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;injection Fr as ->;reflexivity. }
subst ret.
assert(Mc:Ya(set_locals binds(dec_clock after))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in MsgA;rewrite MsgA in A;injection A as<-.
unfold lookup_code in L;rewrite Ca,D in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as LocalShape _;rewrite<-LocalShape;reflexivity. }
exists(set_locals binds(dec_clock after)),m,frame,post,last.
split.
{ eapply reached_trans;[exact Left|].
rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact Body|exact Sh1|exact Sh2]]|exact Step]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YA6 _ _ _ _ _ Call). }
split;[reflexivity|split;[exact Mc|split;[exact Exec|]]].
split.
{ rewrite(proj2 YrZ);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel Yk1 route post Route). }
split;[reflexivity|split;[|exact(conj Fr(conj E(conj Final Ticks)))]].
unfold post;apply Ycy;[discriminate|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact OutA.
Qed.
End QdP6.
Module QdP7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QT QQ Qac QJ Qckj QcB QN.
Import alignment.
Import HostMemory.
Import Qcd0 Qyc QJ5 Qckk Qfp QU4 Qckn Qxw Qmq QcGi Qcko Qckp Qcki.
Import QJ QT QN QcF QQ QG QY Qac Qbs Qae Qao Qad Qaa QbJ ProtectedGlobal QU.
Import Qdu Qab QbR9 Qckg QZ QlD.
Import extra.
Import QbR9 QcGi QEm QaM Qfv Qdu Qab QQ QG Qac QY QJ Qao QbJ Qae Qad Qbs QN QT QU QaV QbL Qbv QaH.
Import SourceSemantics.
Import Qcke Qyc Qckh QcGl Qai QcF Qah.
Import QcWX Qckh Qckr Qckp Qckg Qcki Qd8J Qcod Qd6A Qd69 Qd6e Qd6f Qd72 Qd73 Qd74 Qd75.
Import Qd77.
Import Qd78 Qcx3 Qcm1 Qcx2 Qc7 Qcv QcwX Qcx4 Qcx5 Qcx6 Qln Qa8 Qd1C Qckt Qclc Qckc Qcks Qd1E Qcd0 Qd8G Qd8H.
Import Qcwb Qd1F Qcd8 QVH QWR Qhx Q4A Q2U QSX QXN QVh QEP QT6 QGy QcO QWq Qaw Qah QfG QyC Qai QO1 Qj5 Qfv QG QQN QcxV QnI Qms QYr Q0A QX6 QcvO Q2V QQR QbJ Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qcvv QcvP Qfa Qcvy Qcvz QjB QcPg QcTj QRs Qa3 Qau QYg QcwZ Qcwa QSJ Qcvw QaX Qa5 QY7 Qnq Qic QkT Qcm0 Qcx1 QcyB Qcz6 Qd1G Qd67 Qqs Qbv QjV Qd68 Qd79 Qcx7 Qd7A Qd7x Qd8A Qd8M Qd8L Qd8F Qd8J Qd8N Qd8H Qd76 Qd82 Qd8E Qd8O Qd8I Qd8B Qd8P Qd7w QcxW QcxU QlH QcxS QcxZ Qd8R Qd8S Qd8T Qd8d Qd8c Qd8e Qd8Q.
Import FrameIterationWork.
Import QbK QaH Qlr Qbq QaR Qa4 Qha Qcb3 Qcd3 QcST QcSQ QcSR Qnt Qcd6 Qcd0 Qcd7 QcWW Qcd5 QclZ Qclb Qckt QceP QhQ QfY Qccz.
Import QbRC QZ QT QU Qaa Qao QQ Qac QJ QaV QcB QY Qat Qae Qbs Qad QcdD QwE QRa QcdE Qcke Qyc Qckn QJ5 Qab Qas Qfp Qcko QN Qckr Qcks Qcki Qckp Qckq Qckk Qckm QcF QcGi.
Import asm.
Import Qaa Qab QN Qat Qau Qae.
Import lemmas.
Import QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcaj.
Import Qai Qao ProtectedGlobal QU QG Qab QY.
Import Qyc Qas QT QQ Qac QJ QcWW QcB QN Qat Qae Qui Qcd0 QX6 Qcd7 Qcam QcST QQN Qcb3 Qad Qcks Qckt Qclc Qd1F Qcd8 QcwX Qd8f Qd8O QuW Qiu.
Import SourceSemantics.
Import QVe QbY QaR QIS QJk Qc7 Qcv Qyf QVH QWR Qhx Q4A Q2U Qas QSX QXN QcF QVh QEP QT6 QGy.
Import QcO QWq QT QaH QfG QyC QO1 QcB Qj5 Qfv QG Qiu QuW Qtf QcTo QcT9 Qcr5 QRa QQN QYr Q0A QX6 Qat.
Import QcvO Q2V QQR.
Import QbJ.
Import QwE Q37 QWk Q3B QcvT QclO Qcli Q1l Qcvu Qclj Qcvv QcvP Qfa.
Import Qcvy Qcvz QjB QcPg QfY QcTj QJ5 QRs Qa3 QlH.
Import Qau QYg Qcwa Qcx7 QSJ Qcvw Qa5 QY7 Qnq Qic QkT.
Import Qcm0 Qcx1 QcyB Qcz6 Qd1G Qd67 Qyc QaV Qqs.
Import Qd68 QdAo QcxT QcrJ Qcr2 Qcr0 Qd8t QcwZ Qd9F QdA1 QdA2 QdAn QdAp QdAq QdA3 Qcr8 QcrC QbRC QcxV QdAw Qd8c Qd8d Qd8f Qd8S QdB0 QdAr QdAs QdAt QdAu Qd0m.
Import Qhz QtJ Qoa QY.
Import QGe Qao Qac Qai QaT Qah Qaw Qxj QaX QaM QQ QjV Qbv QJ QN Qae Qbs Qad QcH0 Qab QbR9 QcHU Qaa QZ QU.
Import panSem.
Import QaV QBa QbJ Qaw Q7L QTc Qj5 QcB QT QG QQ QJ Qac Qae Qat Qas Qai QY QU Qad.
Import panProps.
Import Qah.
Import Ast HostMemory.
Import QSS Qbkz Qbfg QdA Qas QT QU Qah QQ QbM Qai QJ Qab QcR6 Qmq Qfp Qpf QY QN Qat QG Qlf QjE Qau Qac.
Import finite_map alist.
Import QN QT QJ QaH QG QU QhS QaM QaX QZ Qa3 Qa6 Qbb QQ QbL Qaa QcoA QAA Qyf Qat QjV Qa5 Qqs Qfa QkT Qic Qau Qad QaT Qbv Qd7A Qd7w Qd76 Qcx7 QcH0 Qd68.
Import Qcqs Qcqq Q8t Qcqu Qcqy Q7h QcrX QcrW Qwr QcrV Q6D Qd8u.
Import Qd8v QcrJ Qcr8 QcrC.
Import QN QT QU QfR Qgn Qa6 QZ Qa5 Qbv QY QaM QQ QaH QJ Qgb QbK.
Import QGe Qad QG QbJ Qah Qhl Qgv Qab Qae Qaw QaP.
Import ffi.
Import Qbv QjV QaX QaM Qgb Qae Qbs QaV QaH QZ QU Qac Qaa Qad QQ QG QN QT QJ QY Qab.
Import words alignment.
Import Qas QZ QT QU Qaw Qa4 Qah Qbq QaR QQ QjV QaH Qbv Qac Qai QbL QJ QaV Qab Qfv QY QN Qat Qau QG Qbs.
Import alist.
Import option.
Import QY QN QT QU QQ Qbb Qaa Qcr2 Qae QVJ Qcr8 QcrC Qcr5 Qcr0 Qao Qd1x Qd1y QcrJ QD7 Q2f Qad QZ Qfv QbL Qd9F QdA1 QdA2 QGe QcGl Qac QbK QdB4 QdAw QdB5 Qd0m Qd0h Qtu QV6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd90 QEA Qwr QSr Qd8v.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdB6 QdP5 QdP6 QdP4.
Theorem YksQ input ctxt s0 k lower(site ret:S)els msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->YjXz start(lower+1) ->YjY0 start(lower+1) ->YksL start(lower+1+1+1+1) ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock site)in Ya e(strlit "msg")msg ->YpK e msg ->Yl e msg 24=Word(n2w 0) ->Yn e packet ->evaluate(Ybe,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->YjwQ start(lower+1+1+1+1) ->Yl ret packet 24=Word(n2w 0) ->Yl ret packet 16=Word(n2w 0).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Kept Rsc Enter e Me Region Null Top Run Time Kept24 Cell.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At0)as Mape.
destruct(YksP e ret msg packet(proj1 Mape)Me Region Null Top Run)as(route&stop&ls&rt&dep&v&AtR&ToB&Mr&Outr&Room&Layout&Span&Zero&EnterD&RunD&Td&Kind).
pose proof(reached_trans _ _ _ _ _ _ AtR ToB)as VisB.
pose proof(reached_trans _ _ _ _ _ _ At0 VisB)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mroute.
assert(Sub:reached create_branch route(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]. }
assert(Empty:empty_word dep)by exact(YtR _ _ dep _(strlit "evm_empty") (YeV _ _ _ _ _ _ _(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Rb Sub) (or_introl eq_refl))RunD).
pose proof(range_payload_package input ctxt s0 k lower D U P Rest)as Pack.
pose proof(YLY start(lower+1)M Base U P)as Sources.
destruct(YjXn input ctxt s0 k(lower+1)route msg packet ls rt v dep D U P Sources Pack Rb Mr Outr EnterD RunD ltac:(lia))as(Fit&KeepD).
pose proof(w2n_lt Yy)as Limit.
assert(Off:forall i,i<=88 ->w2n(packet+n2w i)%w=w2n packet+i)by(intros i I;apply Yo;lia).
assert(Route16:Yl route packet 16=Word(n2w 0))by exact(Zero 2 ltac:(lia)).
assert(Dep16:Yl dep packet 16=Word(n2w 0)).
{ rewrite<-Route16;unfold Yl;apply KeepD;unfold YC;rewrite Off by lia;lia. }
destruct Kind as[Coll|(c&mid&frame&post&last&ToC&FrC&Mc&Exec&Post&FrPost&Out&Named&Results&Final&Ticks)].
{ rewrite(Coll Empty);exact Dep16. }
pose proof(reached_trans _ _ _ _ _ _ AtR ToC)as VisC.
pose proof(reached_trans _ _ _ _ _ _ AtR Post)as VisPost.
pose proof(YaP _ _ _ _ VisC)as Tm;rewrite Run,Exec in Tm;cbn[snd]in Tm.
assert(Mid16:Yl mid packet 16=Yl route packet 16).
{ rewrite Route16,(Kept site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yl in*;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);exact Dep16. }
assert(Mid24:Yl mid packet 24=Yl route packet 24).
{ rewrite(Kept24 site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yl;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);apply KeepD;unfold YC;rewrite Off by lia;lia. }
destruct(YjwK input ctxt s0 k lower site c mid els msg packet frame D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Rsc Enter Me Top VisC Mc Exec ltac:(lia))as(Rec&Low&Package).
assert(HeapC:exists hc,Yn c hc/\w2n stop<=w2n hc<=w2n Yy).
{ destruct(Yh2(Yh guestFn_account_deployable)(set_locals ls(dec_clock route))dep(w2n stop)v(proj1 Mroute)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ stop(conj(table_heap_after _ _ _ _ Layout)(conj(N.le_refl _)(proj2(table_heap_span _ _ _ _ Layout)))))RunD)as(h&H&L1&L2).
exists h;split;[unfold Yn;rewrite(f_equal(@globals _ _)FrC:globals c=globals dep);exact H|exact(conj L1 L2)]. }
destruct HeapC as(hc&Hc&StopHc&HcLim).
destruct(classic(Yl mid frame 160=Word(n2w 0)))as[Good|Bad].
- destruct(Package Good)as(bs&tx&fence&first&front&hp&owns&rr&item&Front& (_&_&_&_&Pub&_) &_).
pose proof(N.le_trans _ _ _ StopHc(Front hc Hc HcLim))as StopFront.
pose proof(YjwP mid frame front stop hp _ StopFront Pub)as Fp.
exact(YksN e ret route mid post last msg packet stop frame(Yjrl owns msg item)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero(conj Rec(conj Mid24(fun _=>ex_intro _ hp Fp)))Mid16 Cell).
- refine(YksN e ret route mid post last msg packet stop frame(fun _ _=>True)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero _ Mid16 Cell).
exact(conj Rec(conj Mid24(fun G=>False_ind _(Bad G)))).
Qed.
End QdP7.
Module QdP8.
Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaa QcF QVh QEP QJ QT6 QGy QwE QQR QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QZ QT Qa2 QU Qah QQ QaH QfG QyC Qac Qai QJ QaV Qab QO1 QcB Qj5 Qfv QY QN QG Qae Qbs Qiu QuW Qtf QcTo QcT9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qaf Qcvv QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qcvy Qcvz QjB QcPg QfY QcTj QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH Qan.
Import Qau QYg QcwY QcwZ Qcwa Qcx7 Qcx8 QcvA QSJ Qcvw QaX Qa5 QaV QY7 Qnq Qic QkT Qbx QaJ QRq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcm0 Qcx1 QcyB QcxX Qcz6 Qd1G Qd67 QcwY Qyc QaV QcvA Qqs Qbv QjV Qd68 Qnh QdAo QcxT QcrJ Qcr2 Qcr0 Qd8t QcwZ Qd9F QdA1 QdA2 QdAn QdAp QdAq QdA3 Qcr8 QcrC QCQ.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
  Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yy)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdAr QdP5.
Local Example open_keeps_heap_top:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")10)YfN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YksR input ctxt s0 k lower(sc ret:state 64 HostMemory.HostMemory)els msg ptr packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YcQ sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock sc)in Ya e(strlit "msg")msg ->YpK e msg ->Yl e msg 24=Word ptr ->sourceBase<=w2n ptr ->Yn e packet ->evaluate(Ybe,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->   (forall bo arr pl rows n bs ws key tx log buf dir floor fence first stop p child front s z x y head finish out,reached QG.entry_call start YaA p ->QSJ.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->Yn p front ->YjvG p s z x y head finish out ->lower+1+1+1+1<=clock finish ->YjvH bs tx msg fence first front pl bo arr log buf packet head) ->Yl ret packet 24=Word(n2w 0) ->Yl ret packet 16=Word(n2w 0).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rc Enter e Msg Region Cell Low Top Run Time Rows Pub.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YjvX e ret msg ptr packet(proj1 Me)Msg Region Cell Low Top Run)as(w&lw&mid&frame&post&res&brim&Route&Mw&WP&Men&Body&Post&FrPost&Out&Results&Final&Room&Layout&Span96&Zero&Named).
set(en:=set_locals lw(dec_clock w))in*.
pose proof(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Route)WP)as Down.
change(reached Ybe e Yco en)in Down.
pose proof(reached_trans _ _ _ _ _ _ At Down)as Ren.
destruct(YjNo en mid msg frame(YJ _ _(proj1 M)_ _ Ren)Men Body)as(o&ls&rt&child&t&last&OpenAt&Mo&Mso&Ent&Open&EP&Tail&FrMid& ->).
set(p:=set_var(strlit "child")(ValWord frame)(set_locals(locals o)t))in*.
pose proof(reached_trans _ _ _ _ _ _ Ren OpenAt)as Ro.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Down EP))as Tr.
rewrite Run,Tail in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ Tail)as Tl.
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ Down EP))as Te.
assert(Tp:lower+1+1<=clock p)by lia.
assert(Tsc:lower+1+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
pose proof(YLO input ctxt s0 k sc lower D U P Systems Txs Rest Rc Tsc)as Facts.
destruct(YJ1 input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YC0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mi&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mi,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YQR input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjRF input ctxt s0 k lower sc els w lw o ls rt frame t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Mo Mso Ent Open EP ltac:(change(lower+1+1<=clock p);lia) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&pk&stop&Pk&OpenS& (Order&ChildLinks) & (b&Rb&_&Pl) &Ts&Dir&Later).
assert(pk=packet)by(pose proof(eq_trans(eq_sym Pk)Top)as E0;injection E0 as E1;exact E1).
subst pk.
change(QSJ.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p frame)in OpenS.
destruct(Y3R input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))as(tx1&dir1&Ts1&DirS&Area).
pose proof(eq_trans(eq_sym Ts)Ts1)as E1;injection E1 as<-.
assert(dir1=dir).
{ destruct Later as(_&_&_&Names);pose proof(Names(strlit "bal_accounts")ltac:(cbn;tauto))as Nd.
pose proof(eq_trans(eq_sym(eq_trans Nd DirS))Dir)as E;now injection E. }
subst dir1.
  assert(WsN:exists world,FLOOKUP(globals p)(strlit "ws")=Some(ValWord world)).
{ destruct OpenS as(_&_&_&_& (_& (w9&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w9;exact Wn. }
destruct WsN as(world&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun _ _=>True)world bs).
assert(Clear:@Qcx1.reads_clear W bs tx msg p)by(intros h9 os fs wrs _ _ _ _ r _ _ b9 len c9 k9 Pc;destruct Pc).
assert(Bounds:forall b9 len,@read_piece W b9 len ->88<=w2n b9/\24<=len/\w2n b9+len<=w2n tx)by(intros b9 len Pc;destruct Pc).
assert(Kept:@reads_kept W log(@Qcx1.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b9 len Pc;destruct Pc|split;[intros b9 len a Pc;destruct Pc|split;[exact Wn|]]].
destruct OpenS as(_&_&_&_& (((h9&_&_&_&_&_&_&_&_&_&_&_&BsN&_) &_) &_) &_);exact BsN. }
  pose proof(table_heap_after _ _ _ _ Layout)as Brim.
assert(FrontAt:Yn p brim).
{ unfold Yn in Brim|-*.
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord brim));rewrite(YbN(strlit "heap_ptr")_(YbK(strlit "heap_ptr")10)YfN open_keeps_heap_top(set_locals ls(dec_clock o))t _(proj1 Mobs)Open).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord brim));rewrite(f_equal snd Mo:globals o=globals en);exact Brim. }
pose proof OpenS as(Places&_&_&Slots&_).
pose proof(eq_trans FrPost FrMid)as Fr.
assert(Lower:w2n YG<=w2n msg).
{ pose proof OpenS as(_&_&_&_& ((Gp&_) &_) &_).
pose proof Places as(_&_&PlLo&PlBs&KBo&KArr&ArBuf&BufTx&_&BsKey&_).
pose proof Gp as(_&_&_&_&_&_&_&TxHi&TxFe&FeMsg&_).
clear -PlLo PlBs KArr ArBuf BufTx BsKey TxHi TxFe FeMsg;lia. }
assert(PacketKept:YjvM p packet(lower+1+1+1+1)).
{ exact(@YjvN W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p frame D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)). }
assert(Keep:forall q,q=16 \/q=24 ->Yl mid packet q=Yl en packet q).
{ intros q Q;pose proof Room as RoomE;pose proof Span96 as SpanE.
assert(TopLow:w2n brim<=scratchStart)by exact(proj2(table_heap_span _ _ _ _ Layout)).
assert(Slot:w2n(packet+n2w q)%w=w2n packet+q)by(apply Yo;pose proof(w2n_lt brim);lia).
destruct(YTc input ctxt s0 k o ls rt t frame lower D U P Ro Ent Open ltac:(change(lower+1+1<=clock t)in Tp;lia)msg Mso ltac:(lia))as(_&HeapT).
unfold Yl.
transitivity(memory last(packet+n2w q)%w);[exact(f_equal(fun m=>m(packet+n2w q)%w)(f_equal(@memory _ _)FrMid))|].
transitivity(memory p(packet+n2w q)%w).
- exact(YjvO input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p last frame D U P Seeds Rp OpenS Tail ltac:(lia) (fun s z x y head finish out Route Late=>PacketKept s z x y head finish out Route ltac:(lia))_ ltac:(split;rewrite Slot;lia)).
- change(memory t(packet+n2w q)%w=memory en(packet+n2w q)%w).
rewrite HeapT by(rewrite Slot;lia);exact(f_equal(fun m=>m(packet+n2w q)%w)(f_equal fst Mo:memory o=memory en)). }
pose proof(Keep 16 ltac:(auto))as Kept16;pose proof(Keep 24 ltac:(auto))as Kept24.
assert(Rec:YH frame)by exact(proj1(proj1 Slots)).
assert(Tables:Yl last frame 160=Word(n2w 0) ->YjvR bs tx msg fence first brim last frame/\YjvP last bs tx msg fence first packet/\YjvQ last bs tx msg fence first brim frame/\YjvS last brim frame).
{ intro Good.
exact(@YjvW W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p last frame D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)Tail ltac:(lia)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)Good). }
destruct(classic(Yl mid frame 160=Word(n2w 0)))as[Good|Bad].
- assert(GoodL:Yl last frame 160=Word(n2w 0))by(unfold Yl in Good|-*;rewrite<-(f_equal(@memory _ _)FrMid:memory mid=memory last);exact Good).
destruct(Yjvc last mid bs tx msg fence first brim frame FrMid(proj1(Tables GoodL)))as(w0&item&owns&hp&Cache&Own&_&Fp&_).
exact(YksN e ret en mid post res msg packet brim frame(Yjrl owns msg item)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero(conj Rec(conj Kept24(fun _=>ex_intro _ hp Fp)))Kept16 Pub).
- refine(YksN e ret en mid post res msg packet brim frame(fun _ _=>True)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero _ Kept16 Pub).
exact(conj Rec(conj Kept24(fun G=>False_ind _(Bad G)))).
Qed.
End QdP8.
Module QdP9.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu Qbv Qd8 QbBK QahK ProtectedGlobal Qcrr QZ QT Qah QQ QbM Qac Qai Qaf QJ QN QG Qae Qa5 QcmF QcmD QaT Qas Qau Qg7 QccK Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM QcrX Q5h QcrY Q6D Qd0b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrn QOY Q84 Qj5 QbS QcvA QSJ Qwr QCd QuD QEA QSr QV6 QIg Qcsq Qd8s Qd8v Qd8z Qd0c.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd90.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qq7 QQ Qai Qaf QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa8 QZ QaP QaM QJ Qab Qa5 QQ Qac Qxb Qiz QzM Qaf.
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
Import QZ QaM QQ QbM Qbv Qac QJ Qa5 QN QG Q1f Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qah Qu8 Qnq QIw QW2 QL1 Qcrd QH7 QVP Qcrb QDo Qd8 QM7 QPM Qcro Qcrn QOY QSO Qcsi Qcsc QuD QF1 QAm QbS QaJ Q84.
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
Import QG QN Qai QQ QZ QaM QcO Qa5 Qbv QJ Qab QzM Q9S QEA QV6 Q75 QrT Qah Qac Qcv8 Qcv9 QAK QH7 QOY QUU Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QCn Qd3i Qd3h Qd65 Qd2Z Q9g Qd9A Qd9B Qiu Qd8 Qd9C Qd9D QUJ Q5h Qd0b Qd98 Qd9E QdBY QdBZ QdBw QdC7 QdC8 Qrn QdDV QdDW Qd3Z Qd3W Qd90 QdBW QuZ Qfa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBI QdBX Qd8 QdP4 QdP7 QdP8 Qd90 QdBY QdB6.
  Definition YksS(start:S)lower:=forall site ls ret out,reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower+13<=clock ret ->Yl ret out 24=Word(n2w 0) ->Yl ret out 16=Word(n2w 0).
Theorem YksT input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yoz start ->YnL start(lower+1) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjwQ start(lower+1+1+1+1+1) ->YksL start(lower+1+1+1+1+1) ->YksS start lower.
Proof.
intros D start(Transfers&Bank)Hist0 U P Vectors Clears Kept24 Kept16 sc els ret packet Rc Enter Body Tfin Del.
set(caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals sc)ret)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(Yay _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(YLO input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YJ1 input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjpZ _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YIl start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjpY _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Hit)as Ten.
destruct(YMu input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yl b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjIw start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Q84.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(Yyk input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
  destruct(YjLx input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yl sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm2.YcG bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
  pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjLy input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as(Layout&_).
destruct(Later(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbR start(lower+1+1))by(intros h9 G9;exact(Seeds h9 ltac:(lia))).
pose proof Layout as(Me&Region&Cell& [Zero|Else] &_).
all:assert(Visit:reached QG.entry_call start Ybe(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
all:assert(HpE:Yn(set_locals els(dec_clock sc))packet)by(destruct(Yzc _ ret(ValWord packet) (YJ _ _(proj1 M)_ _ Visit)Body)as(q&E&H);injection E as<-;exact(proj1 H)).
- rewrite Zero in Cell.
exact(YksQ input ctxt s0 k(lower+1)sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(YiC _ _ Setters)(Ym2 start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1(YjxI input ctxt s0 k(lower+1)D Hist0 U1 P1)(Yjwr input ctxt s0 k(lower+1)D Hist0 U1 P1)Kept16 Rc Enter Me Region Cell HpE Body ltac:(lia)Kept24 Del).
- refine(YksR input ctxt s0 k(lower+1)sc ret els msg ptr packet D U1 P1 Seeds1 Systems Txs Rest(YiC _ _ Setters)(Ym2 start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1 Rc Enter Me Region Cell Else HpE Body ltac:(lia)_ Del).
intros bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 tx9 log9 buf9 dir9 floor9 fence9 first9 stop p child front s z x y head finish out Rp Open Hp Route Time.
refine(QdB3.YjwG input ctxt s0 k(lower+1)bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 msg tx9 log9 buf9 dir9 floor9 fence9 first9 packet stop front p s z x y head finish out child D U1 P1 Seeds1(YiC _ _ Setters)(Ym2 start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Rp Open Route _ Hp).
destruct Route as(_&_&_&_&_&_&_&_&_&_&Run9);pose proof(evaluate_clock _ _ _ _ Run9)as Le;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qq7 QQ Qai Qaf QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa8 QZ QaP QaM QJ Qab Qa5 QQ Qac Qxb Qiz QzM Qaf.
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
Import QZ QaM QQ QbM Qbv Qac QJ Qa5 QN QG Q1f Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qah Qu8 Qnq QIw QW2 QL1 Qcrd QH7 QVP Qcrb QDo Qd8 QM7 QPM Qcro Qcrn QOY QSO Qcsi Qcsc QuD QF1 QAm QbS QaJ Q84.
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
Import QG QN Qai QQ QZ QaM QcO Qa5 Qbv QJ Qab QzM Q9S QEA QV6 Q75 QrT Qah Qac Qcv8 Qcv9 QAK QH7 QOY QUU Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QCn Qd3i Qd3h Qd65 Qd2Z Q9g Qd9A Qd9B Qiu Qd8 Qd9C Qd9D QUJ Q5h Qd0b Qd98 Qd9E QdBY QdBZ QdBw QdC7 QdC8 Qrn QdDV QdDW Qd3Z Qd3W Qd90 QdBW QuZ Qfa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd90.
Local Opaque evaluate Yi guestAst.
Theorem YksU input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yoz start ->YIO start ->forall lower,lower<=clock start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YksS start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbR start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YwI input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(YjxW input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Y5V start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiC _ _ Setters) (Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(Yjl8 input ctxt s0 k(lower+1)D U P Seeds(Yk0Q start _(Yk0R input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(Yjkm input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk3e input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(YksT input ctxt s0 k lower D Meter(YjTH start(lower+1)Meter)U P Vectors Clears(YjxU input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(YiC _ _ Setters)(Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1) (YksM input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(YiC _ _ Setters)(Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1)).
Qed.
End QdP9.
Module QdPA.
Import Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QaQ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa5 QkD QaM QcmF QcmD QaT Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s Qak.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qea Qab QY1 QeL QVJ QaM Qkp Qdr Qcqu Qcqw QcrC Qcr8 QcrM QcrN QcrV QcrI Qdu QacV QcrH QcrJ QcrK QcrG QcmL QcrX.
Import Qcrr Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QaQ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa5 QkD QcmF QcmD QaT Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s.
Import Q8t Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM Qkp.
Import QcrX QeP Qkf QaQ QcrY Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QaQ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa5 QkD QcmF QcmD QaT Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s.
Import Q8t Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM Qkp.
Import Q7h QcrX QeP Qkf QaQ Qab.
Import alist.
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
Import QN QT QU QQ QaP Qad Qaa Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qdo QmM Qai QG Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qa5 Qhf QaM Qdu QkD Qak Qac Qbb Qaf.
Import Qdo Qc7 Qdr ProtectedGlobal Qea QaeZ.
Import QVJ Qan QaP QcrF QcrG Qkp QcrH Qb3b Qb9H.
Import Qcr2 Qcr0 Qcr5 QcrC Qcr8 Qgb QbB Qje QdOo Q6D QcrY QB1 QcrI QcrN.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guestAst Yi.
  Lemma YksV(s v:S)out hp:mapped s ->Ya s(strlit "out")out ->Yl s out 16=panSem.Word(n2w 0) ->Yn s hp ->w2n hp<=w2n Yy ->caller_path YjFQ YjFR v Y8j s ->Ya v(strlit "logs")hp/\Yl v hp 0=panSem.Word(Yab hp(n2w 24)) /\Yl v hp 8=panSem.Word(n2w 0) /\ exists top,Yn v top/\w2n hp+24<=w2n top<=w2n Yy.
Proof.
intros M Out Slot Hp Lim Path;rewrite YjFe in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(Qb9H.loaded_word s _ _ _ _(Ybg s _ out(n2w 16)Out)Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
set(s1:=set_var(strlit "logs")(ValWord(n2w 0))s)in*.
assert(G:eval s1 YjFb=Some(ValWord(n2w 1))).
{ unfold YjFb,s1;cbn[eval set_var set_locals locals lookup_kvar];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;rewrite G in Test.
change(evaluate(YjFc,s1)=(None,a))in Test.
destruct(Yqm _ _ _ _ _ Test)as(vs&pc&ls&sh&val&z&A&L&Run&Ea).
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(Yak s1 _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YdJZ(set_locals ls(dec_clock s1))z hp val(proj1 M)Hp Lim Run)as(esz&cap&_&_&Top& (Lo&Hi) & -> & (Fit&_) &C0&C8&_).
assert(Ha:Ya a(strlit "logs")hp/\memory a=memory z/\globals a=globals z)by(rewrite Ea;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]).
destruct Ha as(La&Ma&Ga).
assert(Hv:Ya v(strlit "logs")hp/\memory v=memory a/\globals v=globals a).
{ destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(YUx _ _ _ _ Last eq_refl)as ->.
destruct(Yb55 _ _ _ _ _ Status)as[Yes|No].
- destruct(YcZ _ _ _ _ Yes)as(w&_&->).
split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact La|auto].
- rewrite evaluate_eqn in No;injection No as<-.
split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact La|auto]. }
destruct Hv as(Lv&Mv&Gv).
split;[exact Lv|unfold Yl in*;rewrite Mv,Ma;split;[exact C0|split;[exact C8|]]].
exists(Yab(Yab hp(n2w 24))(esz*cap)%w).
split;[unfold Yn;rewrite Gv,Ga;exact Top|lia].
Qed.
Section Empty.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Hypothesis Writes:forall b len,Yhz bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Hypothesis After:w2n tx<=w2n out.
Hypothesis Own:Y7 caller bs tx msg fence first(fun p l=>p=out/\l=96).
Hypothesis Slot:Yl caller out 16=panSem.Word(n2w 0).
Let Y:=fun(b:word 64)(len:N)=>O b len \/(b=out/\len=96).
Lemma YksW:w2n out+96<=w2n Yy.
Proof. pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit);pose proof(proj2(proj2(Fit out 96(conj eq_refl eq_refl))));lia. Qed.
Lemma YksX:forall u,caller_path YjFM Y8j u Yb4 caller ->memory u(out+n2w 16)%w=memory caller(out+n2w 16)%w.
Proof.
pose proof YksW as Room.
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:Y7 caller bs tx msg fence first Y).
{ refine(Yd3 caller bs tx msg fence first _ Y _(YId caller bs tx msg fence first O O(fun p l=>p=out/\l=96)_ Own)).
- intros b len[A|A];[now left|right;now right].
- exact(Yd3 caller bs tx msg fence first O _(fun b len A=>or_ind(fun H=>H)(fun H=>H)A)(proj1(proj2 P))). }
assert(L:YqI Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(QcrY.YjGd O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
assert(PY:Yoj Y ws item bs pl rows n bo arr tx log buf msg fence first caller)by exact(conj(proj1 P)(conj J(proj2(proj2 P)))).
pose proof St as(Scr&_&Early0&_).
assert(Off:w2n(out+n2w 16)%w=w2n out+16)by(apply Yo;pose proof(w2n_lt Yy);lia).
assert(Old:forall b len,Yy0 bo rcs j b len ->w2n b+len<=w2n out)by(intros b len B;pose proof(Writes b len(or_introl B));lia).
assert(Addr:QcrV.credit_address Y bs bo log caller rcs j(out+n2w 16)%w).
{ left;destruct Layout as((K1&K2) &_&_&LogTx&_).
split;[exists out,96;split;[right;split;reflexivity|split;[lia|split;[lia|unfold YC;rewrite Off;lia]]]|].
intros b len B;right;rewrite Off;pose proof(Old b len B);lia. }
intros u Path.
refine(YjFw caller bo(out+n2w 16)%w(path_mapped _ _ _ _ M0 Root)(proj1 Early0)_ _ u Path).
- intros i In Eq.
assert(B:Yy0 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
pose proof(Old _ _ B)as Bad;rewrite<-Eq,Off in Bad;lia.
- intros p args _ Here w b ls rt r t At Same Enter E Finish.
unfold YjFs in*;rewrite<-Same.
exact(credit_memory Y ws item bs pl rows n bo arr tx log buf msg fence first L(proj1 World)start caller M0 Base Root Scr(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World L Ends)be0 rcs skey fee j(YjGQ Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller St)Early0(prefix_held Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World L Ends)PY p args Here _ Addr w b ls rt r t At Enter E Finish).
Qed.
Theorem YksY:forall en,reached Yb4 caller(Yh guestFn_encode_receipt)en ->YjFk en.
Proof.
intros en At.
pose proof(path_mapped _ _ _ _ M0 Root)as Mc;pose proof YksW as Room.
destruct(YjFZ caller en Mc At)as(u&v&ls&rt&Up&V&Enter&Eq).
assert(Out:Ya u(strlit "out")out)by(unfold Ya;rewrite(path_local _ _ _ _ _ _ Up(proj1 YjFn));destruct Storage as(_&_&_&_& (Out&_) &_);exact Out).
assert(Floor:Ykg(Ylf(w2n out+96))caller).
{ pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
exists h;split;[exact Hh|split;[exact(proj2(proj2(Fit out 96(conj eq_refl eq_refl))))|exact Lh]]. }
destruct(YpQ YjFM Yb4 caller u Y8j _(proj2 YjFn) (proj1 Mc)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Up)eq_refl)as(hp&Hp&Low&Hi).
assert(Su:Yl u out 16=panSem.Word(n2w 0))by(unfold Yl;rewrite(YksX u Up);exact Slot).
pose proof(path_mapped _ _ _ _ Mc(cut_path_reaches _ _ _ _ _ Up))as Mu.
destruct(YksV u v out hp Mu Out Su Hp Hi V)as(Lv&_&C8&top&Ht&Fit&HiT).
pose proof(YJ _ _(proj1 Mu)_ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")hp)by(rewrite Eq;exact(YjFa v hp ls rt Cv Lv Enter)).
assert(Front:w2n YG<=w2n out)by(destruct Layout as((K1&K2) &_&B1&B2&_&Fr&_);lia).
intros h Hh _.
assert(h=top)by(unfold Yn in Hh,Ht;rewrite Eq in Hh;change(FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord h))in Hh;rewrite Ht in Hh;now injection Hh);subst h.
exists hp;split;[exact Le|].
assert(Count:Ylg en hp=0).
{ rewrite Eq;change(w2n(Qbu.Y8(memory v)hp 8)=0);unfold Qbu.Y8;unfold Yl in C8;rewrite C8;reflexivity. }
pose proof(w2n_lt Yy)as Bound.
assert(Safe:forall i,i<=8 ->YrT YG top(hp+n2w i)%w).
{ intros i I;split;[|left];rewrite Yo by lia;lia. }
unfold YEx,YjEi;rewrite Count.
split;[exact(Safe 0 ltac:(lia))|split;[exact(Safe 8 ltac:(lia))|split;[split;[lia|intros i I;lia]|intros i I;lia]]].
Qed.
End Empty.
End QdPA.
Module QdPB.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK ProtectedGlobal Qcrr QZ QbM QcmF QcmD QaT Qas Qau Qg7 QccK Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QcrX Q5h QcrY Qd0b.
Import QN QT QG QQ QJ Qah Qaw QcE Qb7 Qai QaM Qa5 QbV QdV Qbv QE2 QbS Q6D Qcqj.
Import Basic HostMemory.
Import QcK QcL Qgf Qxp Qdk QeT IRBackCapBuilderShift.
Import QdOo QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yd4 Ybfo Ybe YhS.
Import QdP3 QdP9 QdPA.
  Theorem YksZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Ykrx start lower ->YksS start lower ->forall caller,reached QG.entry_call start Yd4 caller ->YksK caller(fun _=>True).
Proof.
intros D start Ends U P Packets None caller At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(YksJ start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(YdUJ start _ ret out M Base In0 Run)as Sponge.
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&Writes) &After&Tables).
rewrite<-Eq in Storage,Pk,Tables.
exists out;split;[exact Out|split].
{ pose proof Tables as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
exists h;split;[exact Hh|split;[exact(proj2(proj2(Fit out 96(conj eq_refl eq_refl))))|exact Lh]]. }
split;[rewrite Eq;exact Sponge|].
intros _ en Re.
assert(Out1:o=out/\Yl caller out 24=panSem.Word del).
{ pose proof Storage as(_&_&_&_& (Out1&Cell&_) &_).
assert(E:o=out)by(unfold Ya in Out,Out1;rewrite Out in Out1;now injection Out1).
split;[exact E|rewrite<-E;exact Cell]. }
destruct Out1 as(-> &Cell).
assert(Late:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+1<=clock t)by(intros p s r t A E;pose proof(Ends p s r t A E);lia).
destruct(classic(del=n2w 0))as[Zero|Nz].
- assert(Slot:Yl caller out 16=panSem.Word(n2w 0)).
{ rewrite Eq;refine(None site ls ret out Rs Enter Run ltac:(lia)_).
rewrite Eq,Zero in Cell;exact Cell. }
exact(YksY O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k(lower+1)caller D M Base At U P World Layout Storage Pk Late Writes After Tables Slot en Re).
- exact(Ykrw O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k(lower+1)caller D M Base At U P World Layout Storage Pk Late Nz en Re).
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
  Theorem Yksa:covered_starts(fun _ _ s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yd4 caller ->YksK caller(fun _=>True)).
Proof.
refine(YWT 14(fun input ctxt s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yd4 caller ->YksK caller(fun _=>True))_ _ _).
- refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
refine(YksZ input ctxt s0 k 0 D _ U1 P1(Ykrz input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)(YksU input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)).
intros p s r t A E;exact(Ykjk 14 s0 k p s r t Late A E).
- intros input ctxt s0 k _ All caller At.
destruct(All(raised 14 caller)(YxA 14 _ _ _ _ At))as(out&Out&Floor&Sponge&Logs).
exists out;split;[exact Out|split;[exact Floor|split;[exact Sponge|]]].
intros Del en Re;exact(Logs Del(raised 14 en)(YxA 14 _ _ _ _ Re)).
Qed.
End Facts.
End QdPB.
Module QdPC.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qaz Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz Q1f Qtu Qms QzX QL1 Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK ProtectedGlobal Qcrr QbM Qac Qbg QaT Qas Qau Qg7 QnN Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqs Qcqt Qcqu Qcqy Q7h QcrX QcrY.
Import QN QT QG QJ QY QaM QcC QaW Qav QA4 Qa5 QkD Q6D Qaf Qcqj.
Import Basic HostMemory.
Import QcL Qgf Qdk QeT IRBackCapBuilderShift.
Import QdOo QdP1 QdP2 QdPB QdOm QfO Qxe QcC Qav Qbg QaW QY QkD Qa5 QA4 QdFN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",5200000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match YmB(Yi3 receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:YmB(Yi3 receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F): (forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qb4.Ybr t(Yh guestFn_logs_bloom)5200000000000000000000) ->YbY enc en enc receipt_price.
Proof.
intro Bloom;refine(YQ3 enc en _ 2(YAO enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ydy,enc_work.
Qed.
  Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=YyP f&&negb(enc_name f).
Lemma encoder_checks: (forallb(Yrn enc_header enc_name)(functions guestAst)=true/\forallb(YaF(Yip enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip enc_header(fun _=>false))(fun _=>true)QG.entry_call=true/\enc_header enc=true/\enc_header QG.entry_call=false) /\ (forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true/\Yfu out_mark enc_call calls_no_enc QG.entry_call=true) /\ YeM out_mark QG.entry_call=[Yd4] /\ (forallb(YaF enc_call later_calls)(functions guestAst)=true/\ forallb(fun p=>excludes_site enc_call later_calls p)(YeM YJD QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yi ->reached QG.entry_call start enc en ->exists caller,reached QG.entry_call start Yd4 caller/\reached Yb4 caller enc en.
Proof.
intros C At;destruct encoder_checks as((D&P&Top&Hit&Off) & (Closed&Init) &Only&Ex&Tail).
destruct(Ygi enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)as(site&v&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> &_);exact N).
assert(Bad:Yfu out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> &_).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yfz _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q&u&Cut&Ru&Way).
pose proof(Yc3 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YJ _ _ C _ _ Ru)as Cu.
destruct(Yk9e YJD _ _ _ _ Way)as[(site1&R1&K1)|(m&t&Mm&R1&R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(Qko.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(reached_trans _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc3 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaU enc_call later_calls Ex _ _ _ _(YJ _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:Yjy enc receipt_price.
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw(Yksa Ycw YeF)));intros input ctxt s0 k(Facts&Callers).
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
End QdPC.
Module QdPD.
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
Import QN QT QaP QJ QaT Qch QkC QbY QaEx Qh5 Qaz Qap Qab.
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
Import QN QT Qe4 Qfy Qgf QvS Qy4 QwR QXI Qxe QfO Qbf Qap QJ QcM QfH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition Yksb(l:list((prog 64->bool)*N))c g b:option N:=match List.find(fun a=>fst a(While g b))l with Some a=>Some(snd a)|None=>counted_loop_extra c 2 g b end.
Definition YIC l c:=normal_quote_using(Yksb l c)c.
Section Marked.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Yksc(l:list((prog 64->bool)*N)):Prop:=List.Forall(fun a=>forall p,fst a p=true ->YbY root start p(snd a))l.
Theorem YS7 l c:YhX root start c ->Yksc l ->forall p n,YIC l c p=Some n ->YbY root start p n.
Proof.
intros Env Ls p n;apply YVZ;[exact Env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
- intros extra E;unfold Yksb in E;destruct(List.find _ l)as[a|]eqn:Hit.
+injection E as<-;apply List.find_some in Hit as(In&Mk).
pose proof(proj1(List.Forall_forall _ _)Ls a In _ Mk)as B;intros s r t k R M Ev Ok W;pose proof(B s r t k R M Ev Ok W);lia.
+cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(YaqH(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(YQ3 root start c 1 Env p price P)].
- destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Marked.
Section Row.
Variables(plain:prog 64->option N) (prices rate:mlstring->option N).
Definition flat_call key sh f args:option N:=if floor_ok(DecCall key sh f args panLang.Skip)then prices f else None.
Fixpoint row_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>if uses rate p then match p with|Seq a b=>plus(Some 1) (plus(row_quote fuel a) (row_quote fuel b)) |If _ a b=>match row_quote fuel a,row_quote fuel b with Some x,Some y=>Some(YE p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YE p)) (row_quote fuel b) |DecCall key sh f args b=>plus(Some(YE p)) (plus(match YkVQ prices rate f with Some n=>Some n|None=>flat_call key sh f args end) (row_quote fuel b)) |panLang.Call kind f _=>if Yg5 p then plus(Some(YE p)) (plus(YkVQ prices rate f)match kind with Some(_,Some(_,(_,h)))=>row_quote fuel h|_=>Some 0 end)else None|_=>None end else if floor_ok p then plain p else None end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YNS:forall p n,plain p=Some n ->YbY root start p n.
Hypothesis YIK:YhX root start prices.
Hypothesis rate_ok:Ycq C root start rate.
Theorem row_quote_ok fuel:forall p n,row_quote fuel p=Some n ->Ybv C root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|cbn[row_quote]in Q].
destruct(uses rate p);[|destruct(floor_ok p)eqn:Fl;[exact(YrG C root start p n Fl(YNS p n Q))|discriminate Q]].
destruct p;try discriminate Q.
- apply YgJ in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(row_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(row_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
refine(paid_call C _ _ _ _ _ _ _(YZr C prices rate root start YIK rate_ok _ _ Qa)Pure _);intros dst tag key h ->;exact(IH _ _ Qb).
- apply YgJ in Q as(x&y& [= <-] &Q& ->);apply YgJ in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkVP C _ _ _ _ _ _ _ _ _(YZr C prices rate root start YIK rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qw3.YkVT C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(YIK _ _ _ _ _ D Qa).
Qed.
End Row.
  Definition row_price loops c l p:=row_quote(YIC loops c)c(Ybp l)400%nat p.
Fixpoint row_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match row_price loops c l p with Some n=>row_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque row_quote YIC Ybp.
Theorem Yksd loops c l p n:YhX root start c ->Yksc root start loops ->Ycq C root start(Ybp l) ->row_price loops c l p=Some n ->Ybv C root start p n.
Proof. intros E L R Q;unfold row_price in Q;exact(row_quote_ok _ c(Ybp l)C root start(YS7 root start loops c E L)E R 400%nat p n Q). Qed.
Theorem Ykse loops c names:YhX root start c ->Yksc root start loops ->forall l m,Ycq C root start(Ybp l) ->row_table loops c l names=Some m ->Ycq C root start(Ybp m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[row_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(row_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YzH C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(Yksd loops c l p n E L R W).
Qed.
End Table.
End QdPD.
Module QG8.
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
Import QN QT QaP QJ QG QaT QkC QbY QaEx Qh5 Qbt Qaz Qap Qab.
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
Import QN QT QbR QG Qe4 Qfy QcK QcL Qgf QjG Qap QJ QcM QfH.
Import QdOm QdPD Qkw QkI QGY QdKf QcK Qgf QjG Qbr QJ QxI QbQ Qlx.
Import Q6q Q5v Qrf Qdk QcL FrameIterationWork QoG Qtg QtK QXO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition heap_rate:N:=YkhL.
  Definition Yksf:list(mlstring*N):=List.filter(fun a:mlstring*N=>negb(bool_decide(fst a=strlit "htab_union_into")))Ye6.
Definition Yksg:list(mlstring*N):=[(strlit "frame_start",376945599698225476800);(strlit "frame_prologue",376945599698225476687);(strlit "run_precompile",3921434485086841549); (strlit "move_ether",373024143639906246867);(strlit "emit_transfer_log",20484558859338);(strlit "create_finish",186512136777168706994)].
Definition listed_in(m:YoJ) (l:list(mlstring*N)):bool:=List.forallb(Y8J(YaN m))l.
Lemma Yksh:listed_in(YbW Yksf)Yksg=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition Yksi:list(mlstring*N):=(Yksf++Yksg++YkrQ)%list.
Definition late_names:list mlstring:=List.map strlit["recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition Yksj names l:=List.fold_left Ykro names(Ykrp l).
Definition YrP:list(mlstring*N):=Eval vm_compute in Yksj late_names Yksi.
Lemma Yksk:Yksj late_names Yksi=YrP.
Proof. vm_cast_no_check(eq_refl YrP). Qed.
Definition chain_names:list mlstring:=List.map strlit["depth0_prepare";"process_message";"process_create_message";"process_message_call"].
Definition paid_seed:list(mlstring*N):=[(strlit "run_frames",Ykku);(strlit "set_delegation",YkhM)].
Definition message_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yi3 YrP)paid_seed chain_names with Some l=>l|None=>[]end.
Lemma Yksl:row_table[] (Yi3 YrP)paid_seed chain_names=Some message_rows.
Proof. vm_cast_no_check(eq_refl(Some message_rows)). Qed.
Definition message_body:prog 64:=Yh guestFn_process_message_call.
Lemma message_decl:exists ps rt,FLOOKUP Yi(strlit "process_message_call")=Some(ps,(message_body,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Lemma run_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "run_frames"))=Some(Yh guestFn_run_frames).
Proof. vm_compute;reflexivity. Qed.
Lemma YfuC:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "set_delegation"))=Some(Yh guestFn_set_delegation).
Proof. vm_compute;reflexivity. Qed.
Section At.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque YbW YaN YkrQ Yksf Ykrp Ykro YrP row_table Yi3 Ybp.
Lemma Yksm l:List.Forall(@YPX F)l ->List.Forall(Ya0 root start)l.
Proof. intro H;refine(List.Forall_impl _ _ H);intros a P ps p sh D;exact(Ydy root start p(snd a) (P ps p sh D)). Qed.
Lemma Yksn:List.Forall(Ya0 root start)Yksf ->List.Forall(Ya0 root start)Yksg.
Proof.
intro G;pose proof(YEk root start Yksf G)as E;pose proof Yksh as K;unfold listed_in in K;rewrite List.forallb_forall in K.
apply List.Forall_forall;intros a In ps p sh D;specialize(K a In);unfold Y8J in K.
destruct(YaN(YbW Yksf) (fst a))as[n|]eqn:Q;[|discriminate K];apply N.eqb_eq in K;rewrite<-K;exact(E _ ps p sh n D Q).
Qed.
Lemma Ykso names l:List.Forall(Ya0 root start)l ->List.Forall(Ya0 root start) (Yksj names l).
Proof. intro G;unfold Yksj;exact(Ypn Ykro(List.Forall(Ya0 root start)) (Ykrq root start)names _(Ykrr root start l G)). Qed.
Theorem Yksp:List.Forall(Ya0 root start)Yksf ->List.Forall(Ya0 root start)YrP.
Proof.
intros G;rewrite<-Yksk;apply Ykso;unfold Yksi.
apply List.Forall_app;split;[exact G|apply List.Forall_app;split;[exact(Yksn G)|exact(Yksm _ Ykrh)]].
Qed.
Theorem Yksq:List.Forall(Ya0 root start)YrP ->Ybv heap_rate root start(Yh guestFn_run_frames)Ykku ->Ybv heap_rate root start(Yh guestFn_set_delegation)YkhM ->Ycq heap_rate root start(Ybp message_rows).
Proof.
intros G R D;refine(Ykse heap_rate root start[] (Yi3 YrP)chain_names(YAO root start YrP G) (List.Forall_nil _)paid_seed message_rows _ Yksl).
refine(YzH heap_rate root start[(strlit "set_delegation",YkhM)]_ _ _ _);[refine(YzH heap_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof YfuC as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End At.
  Definition YDS:prog 64:=Yh guestFn_destroy_storage.
Definition YI3:Prop:=forall F,@Yb7 F YE(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Definition Yksr:Prop:=covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0)YDS e -> (exists h,reached QG.entry_call(set_clock k s0)YR h/\reached YR h YDS e) \/Qb4.Ybr e YDS Ykhk).
Lemma Ykss:Ykhk<=YDp.
Proof. vm_compute;discriminate. Qed.
Theorem Ykst:Ymh YR YDS YDp ->Yksr ->Yjy YDS YDp.
Proof.
intros I O;refine(Ybk _ _ _(Yad _ _ I O)).
intros input ctxt s0 k(Hi&Ho)s r t j At M E Good W;destruct(Ho s At)as[(h&Rh&Way)|Out].
- exact(Hi h Rh s r t j Way M E Good W).
- pose proof(Out r t j E Good W);pose proof Ykss;lia.
Qed.
Lemma Yksu p n:(forall F,@Yb7 F YE p n) ->Yjy p n.
Proof. intro H;refine(Ybk _ _ _ Ycw);intros input ctxt s0 k _;exact(Ydy _ _ _ _(H _)). Qed.
Theorem Yksv:Yjy YDS YDp ->YI3 ->Ykeq Yksf.
Proof.
intros A C;refine(Ybk _ _ _(Yad _ _ A(Yad _ _ YkfG(Yad _ _ state_restore_covered(Yad _ _(Yksu _ _ C)decoder_capped))))).
intros input ctxt s0 k(Ha&Hd&He&Hf&Hg).
repeat(apply List.Forall_cons;[intros ps p sh D;vm_compute in D;injection D as _<- _;eassumption|]);apply List.Forall_nil.
Qed.
Theorem Yksw:Yjy YDS YDp ->YI3 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(Ya0 QG.entry_call start)YrP/\Ycq heap_rate QG.entry_call start(Ybp message_rows)).
Proof.
intros A C;pose proof(Ykkv(YkiO(Y9E YR _ _ A)C))as R.
pose proof(Ykhy(YkiP(Y9E(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Ybk _ _ _(Yad _ _(Yksv A C)(Yad _ _ R D))).
intros input ctxt s0 k(G&Hr&Hd);cbv zeta;pose proof(Yksp _ _ G)as L;split;[exact L|exact(Yksq _ _ L Hr Hd)].
Qed.
End QG8.
Module QdPE.
Import QaX QaCn.
Import Qe4 Qfy QvS Qy4 QwR QVt QXI QdJ5 Qgf QbY QdJ4 QdJ6 Qi2.
Import ProtectedGlobal Qaz QbZ.
Import Qawm Qa8 Qau QaK Qbi QT QU QQ QN Qhl Qab QaT Qaq QJ Qat Qaf QY Qawn QIz Qeg Qawp Q5J.
Import SiteTracker.
Import Qawt Qaws Qawk Qit QZ QaP.
Import Qor Qac.
Import QG QbL QwA QaM Qb4 QaO Qti QuA QAt QD7 Q2f Qbq QhQ QfY.
Import Qa4 Qao FrameIterationWork QaH QaR.
Import words.
Import lemmas.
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
Import Submission.
Import Qaf QZ Qab QaM QaX QaP Qau Qaq QaCn Qac.
Import QN QT QJ Qe4 Qfy QvS Qy4 QwR QVt QXI QdJ5 Qgf.
Import QbY QdJ4 QdJ6 Qi2 QY FrameIterationWork QG.
Import QU QaO QQ ProtectedGlobal Qaz QbZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qawm Qa8 Qau QaK Qbi QT QU QQ QN Qhl Qab QaT Qaq QJ Qat Qaf QY.
Import Qawn QIz Qeg Qawp Q5J.
Import QwA SiteTracker.
Import Permutation.
Import Qawt Qaws Qawk.
Import lemmas.
Import Qit QZ QaP.
Import Qor Qac.
Import QG QbL QwA QaM.
Import Qb4 QaO.
  Import Qasa Qll.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qau QZ QJ Qaf QQ Qac QY QbY Qab Qiz QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QcZ Qat QaT Qau QU QJ Qeg.
Import alignment.
Import QaK.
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
Import QN QT QU QQ QcZ QaO QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 QZ.
Import QaZ Qat QwA Qj7 QRi Qa8 Qau QaT QaX QJ.
Import Qsj QeL QdL3 Qawt Qaws Qb9I Qc5m Qb9O Qb9L Qb9M Qb9K Qw1 QpS Qawp Qqf QXO QdL4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9H QZ Qb9N QwA QbL Q5J QdL9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Lemma Yksx {F}(u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf2q owns bs ts arr o b key src(Yj u2) ->evaluate(miss_arm,u2)=(None,w2) ->exists h old others,YhU w2 h owns bs ts arr old others/\Y3L others src.
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YQj,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf2t x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf39 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcI x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YC in Cw;lia. }
destruct(YX0 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yq qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybi x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YC c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGQ in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf38 w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YG1 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YG1 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:YhN w1(Yq rb)(n2w 20*n2w 8)%w Q).
{ apply(YVQ w1 _ _ P Q);[|apply(Y4e x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysp x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiE w1(Yq qt)key)by(apply(YeGN x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YDw w1 rb)by exact(YYB x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf37 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
exists stop,(pre++YdP rb new::post),(dst::others);split;[exact(Yf39 fs(set_locals(locals w1)fs)stop owns bs ts arr _ _ eq_refl T2)|].
destruct(SrcP src Psrc)as((q&Iq&Aq&Bq) &_);exists q;split;[right;exact Iq|exact(conj Aq Bq)].
Qed.
Lemma Yksy {F}(u w:state 64 F)f v:FLOOKUP(locals u)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord v]) ->evaluate(If YJw miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),u)=(None,w) ->evaluate(miss_arm,u)=(None,w) \/Yj w=Yj u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval u YJw=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YJw;cbn[eval];rewrite L;reflexivity).
rewrite G in E;cbn[ValWord]in E;destruct(negb _);[now left|right].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval u _)as[z|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[injection E as<-;reflexivity|discriminate E].
Qed.
Definition Yksz(f:mlstring)(_:list(exp 64)):=negb(bool_decide(f=strlit "htab_union_into")).
Example branch_calls:calls_ok Yksz(If YJw miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykt0 {F}p(s:state 64 F)site c args:calls_ok Yksz p=true ->lreach p s site c ->YN site(strlit "htab_union_into")args ->False.
Proof. intros O L H;pose proof(Ykj0 _ _ _ _ H(Ykiz _ _ _ _ _ L O))as X;vm_compute in X;discriminate X. Qed.
Theorem Ykt1 {F}(s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YJE owns bs ts arr o b(Yj s) ->lreach YRY s site c ->YN site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yl c src 24=panSem.Word n/\w2n n<=inner_limit.
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YRY in At.
destruct(QeL.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeGe s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeGg _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yj u0=Yj en)by exact(YCb(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9J.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2t x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2s x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf2r x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Y8c en ow Src)by exact(Yf2b x0 en ow Src Dm Mm Iv).
destruct(Yf2m en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeGc eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf2q owns bs ts arr o b key src(Yj u)).
{ destruct(Yf2t en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2u en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YGH in Reach.
destruct(QeL.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf2w u _ _ _(proj1 Mu)A)as(-> &bw' &key' &_&_&_&_)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yj g0=Yj eg)by exact(Ywu eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YIh m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold Y5G in Rest.
destruct(QeL.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YI _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yj z2=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y1B by congruence;rewrite Y1B by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y1B by discriminate;rewrite Yf30;reflexivity. }
clearbody z2.
destruct(QeL.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(Ykt0 _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(QeL.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YI _ _ _ _ Br M2)as Mw.
destruct(Ykj8 w2 _ _ _ _ _(proj1 Mw)Into)as(sw&Es&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybf(strlit "s")(If YJw miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.
exists src.
assert(Tables:exists h' old' others',YhU w2 h' owns bs ts arr old' others' /\Y3L others' src).
{ destruct(Yksy z2 w2 f val Lm Br)as[Miss|Hit].
- refine(Yksx z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Miss);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- exists h,old,others;split;[|exact(proj1(SrcP src Psrc))].
refine(Yf39 x0 w2 h owns bs ts arr old others _ Tx).
rewrite Hit,F2,Fu,Fx;reflexivity. }
destruct Tables as(h' &old' &others' &T' &q6&Iq&Aq6&_).
destruct(Ykix w2 h' owns bs ts arr old' others' q6 T' Iq)as(n&Cell&Le).
rewrite Aq6 in Cell;exists n;auto.
Qed.
  Definition seeded {F}owns bs ts arr others Src bw ow(s:state 64 F):Prop:=exists h old,YhU s h owns bs ts arr old others/\YTv s h old others Src bs ts bw ow.
Lemma Ykt2 {F}(initial:state 64 F)owns bs ts arr others Src bw ow:mapped initial ->forall off s t,List.In off YSF ->reached QG.entry_call initial(Yyn off)s ->seeded owns bs ts arr others Src bw ow s ->evaluate(Yyn off,s)=(None,t) ->seeded owns bs ts arr others Src bw ow t.
Proof.
intros M off s t I At(h&old&T&S)Run;destruct(YkjE off I)as(b&x&Ib&Ob&Ix&Ox&Wd&Ne).
destruct(Yf3G initial s t h owns bs ts arr old others off b x Src bw ow M At Ib Ob Ix Ox Wd Ne T S Run)as(h2&old2&_&T2&S2);exists h2,old2;exact(conj T2 S2).
Qed.
  Lemma Ykt3 {F}(y:state 64 F)owns bs ts arr others Src bw ow o b:seeded owns bs ts arr others Src bw ow y ->eval y Yf2d=Some o ->eval(set_var(strlit "outer")o y)Yf2e=Some b ->o=ValWord ow/\b=ValWord bw/\YJE owns bs ts arr o b(Yj y).
Proof.
intros(h&old&T&Cb&Co&SrcP&Own&Iv&Lnk)Eo Eb.
change(eval y Yf2e=Some b)in Eb.
destruct storage_declarations as(_&So&Sb);rewrite So in Eo;rewrite Sb in Eb.
destruct(Qb9N.load_word y _ o Eo)as(ow2& ->);destruct(Qb9N.load_word y _ b Eb)as(bw2& ->).
pose proof T as(_&_&_&Gb&Gt&_).
pose proof(Yf2j y _ bs bw2 Gb Eb)as Cb2;pose proof(Yf2j y _ ts ow2 Gt Eo)as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split;[reflexivity|split;[reflexivity|]].
exists y;split;[reflexivity|exists h,old,others,Src,bw,ow;exact(conj T(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk))))))))].
Qed.
Lemma Ykt4 {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow q c:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->YTv x hp old others Src bs ts bw ow ->YkjC q=true ->lreach merge_program x q c -> (exists off,List.In off YSF/\q=Yyn off) \/exists y,reached merge_program x YtJ y/\seeded owns bs ts arr others Src bw ow y/\lreach YtJ y q c.
Proof.
intros M At T S N L.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkjD(seeded owns bs ts arr others Src bw ow)initial(Ykt2 initial owns bs ts arr others Src bw ow M)YtJ YSF x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old(conj T S)))N L)as[(off&I&E&_)|R];[left;exists off;exact(conj I E)|right;exact R].
Qed.
Lemma Ykt5:storage_loop=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))merge_round/\merge_round=storage_body.
Proof. split;reflexivity. Qed.
Definition field_source(f:mlstring)(xs:list(exp 64)):bool:=negb(bool_decide(f=strlit "htab_union_into"))||match xs with[_;RField _ _]=>true|_=>false end.
Example loop_fields:calls_ok field_source(While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))merge_round)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykt6 {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->YTv x hp old others Src bs ts bw ow ->union_sites x inner_limit/\outer_entries x inner_limit.
Proof.
intros M At T S;pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
split.
- intros u Ru.
destruct(Ykj7 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkjB x u L)|].
assert(Ns:YkjC site=true)by(destruct site;try reflexivity;contradiction).
assert(Goal1:exists src n,FLOOKUP ls(strlit "src")=Some(ValWord src) /\Yl c src 24=panSem.Word n/\w2n n<=inner_limit); [|destruct Goal1 as(src&n&Ls&Cell&Le);exists src,n;split;[exact Ls|exact(conj Cell Le)]].
destruct(YkjI initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En)|].
destruct(Ykt4 initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(YkjI initial x hp owns bs ts arr old others(Yyn off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(Ykiz _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Ykt3 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb9N.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(reached_trans _ _ _ _ _ _ Ry(reached_trans _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YJ _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 Ykt5)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YJE owns bs ts arr o b(Yj st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Ytz _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhUl merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf33 initial owns bs ts arr _ _ M(Qb9M.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)) (dec_clock a)z r(reached_trans _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf2h e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf2h e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(Ykiu _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(Ykt1(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(reached_trans _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En).
*rewrite(Yf2h e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf2h e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
- intros u v Ru Ev.
assert(Ps:Ykj3 merge_stage=true)by(vm_compute;reflexivity).
destruct(Ykj7 x merge_stage u Cx Ps Ru)as[L|(site&c&args&ls&rt&_&_&_&_&E)];[|vm_compute in E;discriminate E].
destruct(Ykt4 initial x hp owns bs ts arr old others Src bw ow merge_stage u M At T S eq_refl L)as[(off&_&E)|(y&Ry&Sy&Ly)];[unfold Yyn in E;rewrite merge_stage_shape in E;discriminate E|].
destruct(tail_entry y merge_stage u eq_refl(or_introl eq_refl)Ly)as(o&b&Eo&_&Eb&Re&Which).
destruct(Ykt3 y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(-> & -> &_).
assert(Eu:u=set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y)).
{ destruct Which as[(_&E)|(v2&_&Lw)];[exact E|exfalso].
pose proof(YkjK _ _ _ _ Lw ltac:(vm_compute;reflexivity))as X;rewrite(proj1(proj2 stage_rest_clean))in X;discriminate X. }
destruct Sy as(h&old2&Ty&_&Co&_).
destruct(Yf2s y h owns bs ts arr old2 others ow Ty Co)as(q&Iq&Aq&Rq).
destruct(Ykiw y h q Rq)as(n&Cell&Le);rewrite Aq in Cell.
exists n;split;[|exact Le].
subst u;pose proof(Yf2r y h q Rq)as _.
destruct(Qb9N.load_word _ _ v Ev)as(n2& ->).
assert(Yl y ow 24=panSem.Word n2).
{ refine(YmF(set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y))_(ow+n2w 24)%w n2 _ Ev).
refine(Ybg _ _ ow(n2w 24)_);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
congruence.
Qed.
Definition Y34:N:=Eval vm_compute in merge_counted inner_limit inner_limit.
Theorem Ykt7 {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->YhU x hp owns bs ts arr old others ->YTv x hp old others Src bs ts bw ow ->Qb4.Ybr x merge_program Y34.
Proof.
intros M At T S;destruct(Ykt6 initial x hp owns bs ts arr old others Src bw ow M At T S)as(U&O).
assert(E:Y34=merge_counted inner_limit inner_limit)by(vm_compute;reflexivity);rewrite E.
exact(merge_counted_work x inner_limit inner_limit(path_mapped _ _ _ _ M At)eq_refl U O).
Qed.
End QdPE.
Module QdPF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QY Qaf Qav Qbg Qak QbV Qcz Qf4 Qfy QaW Qab Qur QdIW QdIi QdL4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Ykt8(p:prog 64):bool:=match p with|Seq(panLang.Call _ a _)(Seq(panLang.Call _ _ _)(Seq(panLang.Call _ _ _)(Seq(panLang.Call _ _ _)(Seq(panLang.Call _ _ _)(Dec _ _ _ _)))))=>bool_decide(a=strlit "htab_union_into")|_=>false end.
Definition Ykt9(f:mlstring):bool:=negb(bool_decide(f=strlit "merge_tx_into_block")) &&Yti f.
Example seed_scope:forallb(YaF Ykt8 Ykt9)(functions guestAst)=true/\ excludes_site Ykt8 Ykt9(panLang.Return(panLang.Const(n2w 0)))=true.
Proof. split;vm_compute;reflexivity. Qed.
Example builder_unmarked:forallb(YaF Ykt8(fun f=>bool_decide(f=strlit "update_builder_from_tx") ||Ykt9 f))(functions guestAst)=true/\ excludes_site Ykt8(fun f=>bool_decide(f=strlit "update_builder_from_tx") ||Ykt9 f)Ybs=true.
Proof. split;vm_compute;reflexivity. Qed.
Example seed_merge_cut:forallb(cut_entry merge_mark Ykt8 Ykt9)(functions guestAst)=true/\ Yfu merge_mark Ykt8 Ykt9 Yaf=true/\ Yfu merge_mark Ykt8 Ykt9 merge_program=false/\ YeM merge_mark Yaf=[Yba;Yba;Yba;Yba].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_marked:Ykt8 merge_program=true.
Proof. vm_compute;reflexivity. Qed.
Example seed_site_marks:merge_mark Yba=true/\Ykt8 Yba=false/\Ykt8 Y8o=false.
Proof. repeat split;reflexivity. Qed.
Example merge_split:exists a q,merge_program=Seq a q/\excludes_site Ykt8 Ykt9 a=true/\excludes_site Ykt8 Ykt9 q=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
Local Opaque merge_program excludes_site.
Lemma YktA {F}(u s:state 64 F):code u=Yi ->reached merge_program u merge_program s ->s=u.
Proof.
intros C R;destruct merge_split as(a&q&E&Xa&Xq).
assert(No:forall p v,code v=Yi ->excludes_site Ykt8 Ykt9 p=true ->reached p v merge_program s ->False).
{ intros p v Cv X G;pose proof(YaU _ _(proj1 seed_scope)p v _ s Cv X G)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
rewrite E in R at 1;destruct(seq_head _ _ _ _ _ R)as[(_&S)|[G|(t&Et&G)]];[exact S| |].
- destruct(No _ _ C Xa G).
- destruct(No _ _(none_code _ _ _ C Et)Xq G).
Qed.
Theorem YktB {F}(sys s:state 64 F):code sys=Yi ->reached Yaf sys merge_program s ->exists inc b final,reached Yaf sys Yba inc/\reached Yba inc Ybs b/\ Yj b=Yj inc/\evaluate(Ybs,b)=(None,final) /\ reached Yba inc merge_program s/\Yj s=Yj final/\clock s<=clock final.
Proof.
intros C R;destruct seed_merge_cut as(Closed&Root&Bad&Only);destruct seed_site_marks as(_&N1&N2).
destruct(Yfz _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yba)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YJ _ _ C _ _ Seen)as Ci.
destruct(YNB _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(merge_program=Yba)in E;rewrite<-E in N1;rewrite merge_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached Yba inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Yba inc Ybs b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
{ exfalso;pose proof(YaU _ _(proj1 builder_unmarked)_ b _ s Cb(proj2 builder_unmarked)In3)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
assert(Ct:code t=Yi)by exact(none_code _ _ _ Cb Et).
pose proof(reached_child _ _ _ _ _ _ Enter(seq_right_run _ _ _ _ Et))as Go.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[In4|(y&Ey&Last)]].
{ exfalso;pose proof merge_marked as Bad1;rewrite E in Bad1;vm_compute in Bad1;discriminate Bad1. }
2:{ exfalso;pose proof(YaU _ _(proj1 seed_scope)_ y _ s(none_code _ _ _ Ct Ey) (proj2 seed_scope)Last)as Bad1;rewrite merge_marked in Bad1;discriminate Bad1. }
pose proof(reached_child _ _ _ _ _ _ Go(seq_left_run _ _ _))as AtMerge.
pose proof(reached_trans _ _ _ _ _ _ AtMerge In4)as Whole.
destruct(YNB _ _ _ _ _ In4)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In5)].
{ exfalso;change(merge_program=Y8o)in E;rewrite<-E in N2;rewrite merge_marked in N2;discriminate N2. }
assert(E2:body2=merge_program).
{ unfold lookup_code in L2;rewrite Ct,merge_root_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2.
assert(s=set_locals ls2(dec_clock t))as Es.
{ exact(YktA(set_locals ls2(dec_clock t))s Ct In5). }
exists inc,b,t;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Et|split;[exact Whole|]]]]].
rewrite Es;split;[reflexivity|change(clock t-1<=clock t);lia].
Qed.
End QdPF.
Module QdPG.
Import QMg QtQ QlP QZ Qaa Qat.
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
Import QWd QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln Qel QWW QVZ QXX QMg.
Import QaK QYQ Qbi Q6R.
Import Qaa.
Import Qa8.
Import QaC Qas Qfy QT QbU QzW QJ Qab QqU Qsg QQX QBv QHB QRR QBB QCv QN Qat QG Qay Qxk QAN QAd QvH QtF Qxc QuB Qcz Qae QdJ Q65 Q5V Qag QQ Qbh QZ QaT Qbl QTt Q3z Q3y Qu8 QdB QWh QZQ Qchs QtQ QOc Q99 QlP Qw1 Qau QcnQ Qac Qoq Qcnb QcnY QUZ QsN Q4o Qciu Qcis QT2 QW1 QsH QXH Qa0 Q3P QMJ Qms Q4g.
Import Q2F Qc4a.
Open Scope N_scope.
Import Qcnc Qcnj QVU QKR.
Open Scope N_scope.
Import Qcnk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Theorem YktC(initial b final s prev:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(Q:word 64->N->Prop)h0 previous prior oldTx oldOwn:mapped initial ->reached QG.entry_call initial Ybs b ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n arr+128 ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->48<=w2n arr ->88<=w2n pl ->w2n bs<=w2n arr ->sourceBase<=w2n ws ->Yb8 b tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YiyJ b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo Q ->Yj s=Yj final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YhU prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->Yt8 prev h0 bs tx previous prior ->Yl s bs 32=Yl prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yl prev bs 32=panSem.Word(Yq br) ->Ycd(YV br)prev s) -> (forall c l,You prev h0 bs prior c l ->Q c l) ->Ycd Q prev b -> (forall c l,Q c l ->w2n buf+64<=w2n c) -> (forall h old,List.Forall2(YaV s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaD s h r) ->forall r,List.In r old ->forall c l,YV r c l ->YilT h0 previous oldOwn c l) ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf Room BufTx TxP Cut48 PlLow BsArr WsLow Fields MsgP PacketStop(mid&last&rv&hp0&outer&sources&Rm&Ws&Dir&Floor&Pair&Late&Tail&Exit&_&KeptQ&_&WarmMid&Kept)En At Prev Prefix Limit Registry Field Dom Byte Outer Covers PrevB QLow Blocks.
pose proof(eq_trans En Exit)as Fs.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(path_mapped _ _ _ _ Mb Rm)as Mm.
pose proof(YI _ _ _ _ Tail Mm)as Ml.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{ exact(Yap _ _(proj1 decoder_keeps_ws)(YbB,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Tail). }
set(W:=fun p k=>Q p k \/Yde sources p k)in Kept.
destruct(YizD b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo W Kept WarmMid MsgP PacketStop)as(X&ws1&item&hp&origin&registry&regions&parts&records&zones&st&ix&Loop&Work&R&Peers&Heads&WX&Name1&Data&Hp&Cat&Group&Accounts&Private&NameS&WidthS&CatS&NameI&ReadyI&RtE&AwayW&ByPacket&LowReads&WReads&Layout&Protected&Based&TxWords&Stable&KeptW&Snap&HighBuf).
rewrite Ws in Name1;injection Name1 as<-.
set(E:=YizC last hp dir registry regions X packet st ix(YdE arr)item parts zones)in*.
specialize(Layout Keys).
pose proof Loop as((Rt&_) &CoverS&_).
pose proof Rt as(hp1&os&fs&warm&H1&Al&Cap&_&TF&FM&MF&FH&Bs1&Ts1&Bl1&Tr1&_&G1&_).
assert(hp1=hp)by(unfold Yn in Hp,H1;rewrite Hp in H1;now injection H1);subst hp1.
assert(SouE:forall r,List.In r sources ->Yau r=32 ->Yav E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
assert(TarE:forall q,List.In q prior ->Yau q=32 ->YaD prev h0 q ->YAG prev bs(Yq q) ->Yav E q).
{ intros q I Wd Rq Tq c l p k J Seg;apply(AwayW c l J p k);left;apply Covers;exists q;exact(conj I(conj Wd(conj Rq(conj Tq Seg)))). }
assert(KeptT:forall q,List.In q prior ->Yau q=32 ->YaD prev h0 q ->YAG prev bs(Yq q) ->Ycd(YV q)prev s).
{ intros q I Wd Rq Tq c l a Seg Cw.
assert(Qc:Q c l)by(apply Covers;exists q;exact(conj I(conj Wd(conj Rq(conj Tq Seg))))).
transitivity(memory last a);[exact(f_equal(fun u=>memory u a)Fs)|].
rewrite(KeptW c l a(or_introl Qc)Cw),(KeptQ c l a Qc Cw);exact(PrevB c l a Qc Cw). }
pose proof Kept as(((_&_&_&_&_&_&_& ((_&ws2&item2&_&_&_&_&Context) &_) &_) &_) &_).
pose proof Context as((RtW&_) &_&_&BandW).
pose proof Rt as(hp2&os2&fs2&warm2&H2&_&_&_&_&_&_&_&_&_&Bl2&Tr2&Wa2&Gr2&ND2&Bounds2).
assert(hp2=hp)by(unfold Yn in Hp,H2;rewrite Hp in H2;now injection H2);subst hp2.
assert(WarmW:forall r,List.In r warm2 ->Yav W r).
{ destruct RtW as(h3&o3&f3&w3&H3&_&_&_&_&_&_&_&_&_&_&_&Wa3&Gr3&_).
assert(w3=warm2).
{ refine(YtE last h3 hp msg _ w3 warm2 Wa3 Wa2 _ _);intros r I.
- exact(proj1(proj1 Gr3 r(List.in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Gr2 r(List.in_or_app _ _ _(or_intror I)))). }
subst w3;intros r I;exact(proj2(proj1 Gr3 r(List.in_or_app _ _ _(or_intror I)))). }
assert(FreshW:forall r,List.In r fs2 ->Yav W r).
{ destruct RtW as(h3&o3&f3&w3&H3&_&_&_&_&_&_&_&_&_&_&Tr3&_&Gr3&_).
assert(f3=fs2).
{ refine(YtE last h3 hp tx _ f3 fs2 Tr3 Tr2 _ _);intros r I.
- exact(proj1(proj1 Gr3 r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Gr2 r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror I)))))). }
subst f3;intros r I;exact(proj2(proj1 Gr3 r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror I)))))). }
set(A:=fun c l=>YV ix c l \/YeK last hp dir parts(Yt6 last hp dir)zones c l).
set(extra:=fun c l=>(c=msg/\l=176) \/((exists r,List.In r warm2/\YV r c l) \/A c l)).
assert(AE:forall c l,A c l ->E c l).
{ intros c l[J|J];[right;right;right;left;exact J|right;right;right;right;right;exact J]. }
pose proof(eq_trans En Exit)as Es.
pose proof(Y5N last s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Es Loop)as Post.
pose proof(proj1(proj1 Post))as RtS.
pose proof(YvG last s bs tx msg fence first E Es RtE)as RtEs.
assert(Hs:Yn s hp)by(change(Yn(Yj s)hp);rewrite Es;exact Hp).
assert(Reps:forall base specs xs,List.Forall2(YaV last base)specs xs ->List.Forall2(YaV s base)specs xs).
{ intros base specs xs J;change(List.Forall2(YaV(Yj s)base)specs xs);rewrite Es;exact J. }
assert(ReadyL:forall r,List.In r((os2++fs2)++warm2) ->Ybi s hp r).
{ intros r I;exact(YyS last s hp r Es(proj1(proj1 Gr2 r I))). }
assert(Rows0:forall h0' old fresh,Yn s h0' ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->(forall r,List.In r(old++fresh) ->Ybi s h0' r) ->h0'=hp/\old=os2/\fresh=fs2).
{ intros h' old fresh P O F' R'.
assert(h'=hp)by(unfold Yn in Hs,P;rewrite Hs in P;now injection P);subst h'.
split;[reflexivity|split].
- refine(YtE s hp hp bs _ old os2 O(Reps _ _ _ Bl2)_ _);intros r I; [exact(R' r(in_or_app _ _ _(or_introl I)))|exact(ReadyL r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))].
- refine(YtE s hp hp tx _ fresh fs2 F'(Reps _ _ _ Tr2)_ _);intros r I; [exact(R' r(in_or_app _ _ _(or_intror I)))|exact(ReadyL r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))]. }
pose proof(w2n_lt hp)as HpLt.
assert(Clear:Yj01 s bs tx extra).
{ split.
- intros h' b0 k P J.
assert(h'=hp)by(unfold Yn in Hs,P;rewrite Hs in P;now injection P);subst h'.
destruct J as[(-> & ->)|[(r&I&Seg)|J]].
+lia.
+destruct(proj1(proj1 Gr2 r(in_or_app _ _ _(or_intror I))))as(Bs0&_&Wd0&Rep0).
exact(YcI last hp _ _ _ _ Rep0 Bs0 Wd0 b0 k Seg).
+destruct RtE as(h9&o9&f9&w9&H9&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B9).
unfold Yn in Hp,H9;rewrite Hp in H9;injection H9 as<-;exact(B9 b0 k(AE b0 k J)).
- intros h' old fresh P O F' R' r I b0 k c l J Seg.
destruct(Rows0 h' old fresh P O F' R')as(-> & -> & ->).
destruct J as[(-> & ->)|[(q&Iq&Sq)|J]].
+pose proof(proj2(proj1 Gr2 r(in_or_app _ _ _(or_introl I)))fence(w2n first-w2n fence)c l ltac:(left;right;split;reflexivity)Seg)as Ap;unfold YU in*;lia.
+refine(proj2 Gr2 r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_intror Iq))_ b0 k c l Sq Seg).
intros Eq;rewrite List.map_app in ND2.
refine(Yj0A _ _(Yq r)ND2(List.in_map _ _ _ I)_);rewrite Eq;exact(List.in_map _ _ _ Iq).
+destruct RtEs as(h9&o9&f9&w9&H9&_&_&_&_&_&_&_&_&_&O9&F9&_&G9&_).
destruct(Rows0 h9 o9 f9 H9 O9 F9(fun q J0=>proj1(proj1 G9 q(in_or_app _ _ _(or_introl J0)))))as(-> & -> & ->).
exact(proj2(proj1 G9 r(in_or_app _ _ _(or_introl I)))b0 k c l(AE b0 k J)Seg). }
assert(ApartW:forall c l,extra c l ->forall p k,W p k ->YU c l p k).
{ intros c l[(-> & ->)|[(r&I&Seg)|J]]p k J0.
- destruct(BandW p k J0)as(_& [B|(_&B)]);unfold YU;lia.
- pose proof(WarmW r I p k c l J0 Seg);unfold YU in*;tauto.
- exact(AwayW c l(AE c l J)p k J0). }
assert(SouX:forall r,List.In r sources ->Yau r=32 ->Yav extra r).
{ intros r I Wd c l p k J Seg;apply(ApartW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
assert(TarX:forall q,List.In q prior ->Yau q=32 ->YaD prev h0 q ->YAG prev bs(Yq q) ->Yav extra q).
{ intros q I Wd Rq Tq c l p k J Seg;apply(ApartW c l J p k);left;apply Covers;exists q;exact(conj I(conj Wd(conj Rq(conj Tq Seg)))). }
pose proof(proj1(proj1 Post))as(hp4&os4&fs4&warm4&_&_&_&_&TF4&_&_&_&_&Ts4&_).
assert(FieldsE:Yb8 s tx).
{ apply(Yih b s tx Fields).
intros spec I;pose proof(YDe spec I).
transitivity(Yl last tx(record_offset spec));[exact(f_equal(fun x=>Yl x tx(record_offset spec))Es)|].
unfold Yl;apply TxWords;unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(Seeded:YWc s bs tx arr extra(w2n hp)(You prev h0 bs prior)).
{ exact(Yj06 initial mid s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X extra prev h0 previous prior oldTx oldOwn(w2n hp)M At Prev Prefix Limit Registry ltac:(intros top P;unfold Yn in P,Hs;rewrite Hs in P;injection P as<-;lia)Field Dom Byte Outer KeptT TarX Blocks(YMg mid s tx hp0 outer sources Dir(YEJ mid last s tx Es Snap)Ts4) (proj1 Post)(Yx6 last s bs tx buf arr msg owns X Es Work) (YhbZ mid last s bs tx sources Es Stable)(YX1 last s bs bo buf _ Es Peers)Order Front Small Before Fit OB OT K L ltac:(lia) (YqJ last s bs _ Es Based)FieldsE(YUX last s hp0 sources X Es R)Floor Pair Clear SouX). }
exact(ex_intro _ extra(ex_intro _ _(ex_intro _ _ Seeded))).
Qed.
End QdPG.
Module QdPH.
Import QcnN.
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
Import asm.
Import QaC Qbl Qas QbU Qay Qae QWh QMQ QaT Qat Qau Qw1 QlP QQ QG QJ QdJ Qab Qa8 QN QT.
Import HostMemory.
Import Q65 QOc QG QL1 QXH QsN Qcmo Qu8 QcD Qab Qfy QcnP Qcnl QcnY Qw1 Qay Qcz Qcnn Q0S Qcng QqU QeD QMg QtQ QlP Qc0 Qat.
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
Import QWd QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln QWW QVZ QXX QMg.
Import QYQ Q6R.
Import QMQ Qc0.
Import QcTM Qa8.
Import QaC QcD QeD Qas Qfy QT QbU QJ Qab QqU Qsg QQX QBv QRR QBB QN Qat QG Qay QAN Qcz Qae QdJ Q65 QQ QaT Qbl QTt Q3z Q3y Qu8 QdB QWh QZQ Qchs QQQ QtQ QOc Q99 QlP Qw1 Qau QcnQ Qcnb QcnY QUZ QsN Q4o Qciu Qcis QT2 Qcnc QXH Q3P QMJ Qms Q4g.
Import QMQ Qc0 QZQ QcTM Qa8.
Import QaC QcD QeD Qas Qfy QT QbU QJ Qab QqU Qsg QQX QBv QRR QBB QN Qat Qau QG Qay QAN Qcz Qae QdJ Q65 QWh QQ Qw1 QlP QaT Qbl QOc Qu8 QtQ QQQ QsN.
Import QMQ QQQ Qc0 QZQ QcTM Qa8.
Import QaC QcD QeD Qas Qfy QT QbU QJ Qab QqU Qsg QBv QRR QBB QN Qat Qau QG Qay QAN Qcz Qae QdJ Q65 QWh QQ Qw1 QlP QaT Qbl QOc QtQ QQX QWd QMJ QUZ Qcnf Qcng.
Open Scope N_scope.
Import Q0S Qcng Qcnm QqU QMg QtQ QlP Qc0 Qat.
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
Import QWd QYs.
Import QnI QFr.
Import QYa.
Import Qnq Qln QWW QVZ QXX QMg.
Import QYQ Q6R.
Import QMQ Qc0.
Import QcTM Qa8.
Import QaC QcD QeD Qas Qfy QT QbU QJ Qab QqU Qsg QQX QBv QRR QBB QN Qat QG Qay QAN Qcz Qae QdJ Q65 QQ QaT Qbl QTt Q3z Q3y Qu8 QdB QWh QZQ Qchs QQQ QtQ QOc Q99 QlP Qw1 Qau QcnQ Qcnb QcnY QUZ QsN Q4o Qciu Qcis QT2 QXH Q3P QMJ Qms Q4g.
Import Q2F Qcnc QqU Q74 Qnq QJE.
Open Scope N_scope.
Import Qd0Z Qcnj QdPG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Theorem YktD(initial b final s prev:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 previous prior oldTx oldOwn:mapped initial ->reached QG.entry_call initial Ybs b ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n arr+128 ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->48<=w2n arr ->88<=w2n pl ->w2n bs<=w2n arr ->sourceBase<=w2n ws ->Yb8 b tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YiyJ b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(You prev h0 bs prior) ->Yj s=Yj final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YhU prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->Yt8 prev h0 bs tx previous prior ->memaddrs s=memaddrs prev ->be s=be prev ->account_snapshot prev b bs tx ->Ycd(You prev h0 bs prior)prev b -> (forall c l,You prev h0 bs prior c l ->w2n buf+64<=w2n c) ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf Room BufTx TxP Cut48 PlLow BsArr WsLow Fields MsgP PacketStop Finished En At Prev Prefix Limit Registry Dom Byte Rows0 PrevB QLow.
pose proof Finished as(mid&last&rv&hp0&outer&sources&_&_&_&_&_&_&_&Exit&_&_&Seen&_&Kept).
pose proof Kept as(((X&_&_&_&_& (St&Marks) &_) &_) &_).
pose proof(eq_trans En Exit)as Fs.
pose proof Prev as(_&_&_&_&_&Rows&_&Ready&_).
assert(Whole:account_snapshot prev s bs tx).
{ refine(Yd5 prev last s bs tx Fs(Ycg prev b last bs tx Rows0(Ycg b mid last bs tx Seen _))).
exact(conj(YiQw mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YAv _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br&Ib& (_&Field) &_).
pose proof(proj1(proj1 Whole spec J prev h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl)))as Final.
refine(YktC initial b final s prev bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(You prev h0 bs prior)h0 previous prior oldTx oldOwn M Rb Order Front Small Before Fit K L ArrBuf Room BufTx TxP Cut48 PlLow BsArr WsLow Fields MsgP PacketStop Finished En At Prev Prefix Limit Registry(eq_trans Final(eq_sym Field))Dom Byte _(fun _ _ T=>T)PrevB QLow _).
- intros o I Name.
exact(proj2(proj1 Whole spec J prev h0 o(Ready o I)Name(fun _ _ _ _ _=>eq_refl))).
- intros h old O D r I c l Seg;destruct(N.lt_ge_cases(w2n c)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y68 prev s bs tx h0 previous Rows Ready Whole h old O D r I c l Seg Early).
Qed.
Theorem YktE(start sys en b final s:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item(Q:word 64->N->Prop)v prev Inner:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped start ->reached QG.entry_call start Ybs b ->reached QG.entry_call start(Yh guestFn_merge_tx_into_block)s ->Yj b=Yj en ->Yj s=Yj final ->evaluate(Ybs,b)=(None,final) ->88<=w2n pl ->88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->sourceBase<=w2n ws ->lo<=w2n bs ->Yb8 b tx ->Yiz2 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q -> (forall mid,reached Ybs b YbB mid ->forall a,YB6 pl bo lo a ->memory mid a=memory b a) ->w2n pl+64<=w2n bs ->88<=lo ->Yaz sys v prev ->YHq sys bs arr(YxG bs prev)Inner -> (forall h,Yn sys h ->w2n h<=w2n tx) ->memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx -> (forall q,Inner q ->target_clear sys bs tx arr q ->Ycd(YV q)sys b/\(forall c k,YV q c k ->Q c k)) -> (forall c l,Q c l ->w2n buf+64<=w2n c) ->FLOOKUP(globals b)Ybw=Some(ValWord buf) ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros owns M Build Site Frame Fe Run PlLo Small Key BO BA Floor ArrBuf Hi Packet Msg Size WsLow L Fields Finished EarlyB PL Lo88 Live(base&h0&previous&prior&oldOwn&oldTx&Top&Low88&More&Prior&Below&Dom&Byte&Slots&Kept&Each)Limit Db Bb Snap Targets QLow KB.
pose proof Live as(h&Ptr&_).
pose proof(N.le_trans _ _ _(Below h Ptr)(Limit h Ptr))as End.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_).
pose proof(YUO base sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
assert(Sub:forall c l,You base h0 bs prior c l ->Q c l/\forall a,YC c l a ->memory b a=memory base a).
{ intros c l(q&I&W&R&T&Seg).
destruct(Targets q(Each q I W R T)(YOY base sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 Live More End Seed I R))as(Keep&In).
split;[exact(In c l Seg)|].
intros a A;exact(eq_trans(Keep c l a Seg A)(Kept q(in_or_app _ _ _(or_intror I))R c l a Seg A)). }
pose proof(Yiz9 b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item(You base h0 bs prior)Q(fun c l J=>proj1(Sub c l J))Finished)as Scan.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
pose proof(w2n_lt arr).
exact(YktD start b final s base bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 previous prior oldTx oldOwn M Build ltac:(lia)Floor Small ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)PlLo ltac:(lia)WsLow Fields Msg ltac:(lia)Scan Fe Site Top Low88 End(Prior tx End) (eq_trans(f_equal memaddrs Fe)(eq_trans Df(eq_trans Db Dom)))(eq_trans(f_equal be Fe)(eq_trans Bf(eq_trans Bb Byte))) (Ycg base sys b bs tx Seed Snap) (fun c l a J=>proj2(Sub c l J)a) (fun c l J=>QLow c l(proj1(Sub c l J)))).
Qed.
End QdPH.
Module QdPI.
Import Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ QlP QCz Qc0 Qzh Qat.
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
Import QY.
Import QWd QYs.
Import QnI QdB QFr QtQ Qc0.
Import Qcb QcY QqU Qer QRR Qvu QCL QuB Qcz QbV QYa QQX Qru Qnq QBv QcD QpI Qln Quj QWW QVZ QBB Qsg Qlt QFU QAN Qb2 Qzh QdJ QXX QAd QBY Qa8 QFx QMg QlL QMJ QUZ QCz QlP QaC QeD Qas Qfy QT QbU Qan Qg8 QAG QDA Qa9 QnO Qai Qab QHB QN Qat QG Qay Qxk Qd3 Qau QaT QU Qae QYQ Qcno Qah QQ QJ QbX QfQ QM7 Qd0Y Qd0Z.
Open Scope N_scope.
Import Qd0a Qcnj QdPG QdPH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Theorem YktF Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX(Q:word 64->N->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybs b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybw=Some(ValWord buf) ->FLOOKUP(globals b)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbI b msg ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock final ->YjK b bs tx buf arr ->Ye7 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya6 start ws ->YbG b msg ->Yj b=Yj en ->Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) ->YlC en dir ->Yaz en ws item ->YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok en dir tx ->96<=w2n stop-w2n packet ->Yom tailfin en tx packet ->YpO(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yaz sys v prev -> (forall w0 i w q,Yaz sys w0 i ->Yaz en w q ->Yo5 tx i q) ->YzX b ->YrI sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev) ->Yb8 b tx ->named_storage_index_covered b initialX ->Ydg b bs tx buf arr msg owns initialX ->YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yfl initialX origin b hp registry regions packet/\YjL b hp dir registry regions initialX/\ Ylx registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymk tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymk tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymk tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybs,b)=(None,final) ->let High:=YdL(YdE arr)item in Ybd start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,YgA pl bo a ->Yfh owns lo bs arr buf a) -> (forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c len) ->YdG b dir(YnY Q) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) -> (forall c len,Q c len ->YjZ b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->w2n bs+80<=w2n bo ->YHq sys bs arr(YxG bs prev)Inner ->memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx -> (forall q,Inner q ->target_clear sys bs tx arr q ->Ycd(YV q)sys b/\(forall c k,YV q c k ->Q c k)) ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->forall s,reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros InputOrder Sponge DirFloor Words Each Limit0 End0 Carry BsBo Registry Dom Byte Snap Targets CellName LogName BufferName.
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
pose proof OldCache as(h&Ptr&_).
pose proof(Yiz4 input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words Each Limit0 End0 Carry)as(Finished&EarlyB).
intros s Site Fe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as Path.
pose proof(proj1 Work)as FloorWs.
assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1 Ord)as Key.
assert(PlLo:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
exact(YktE start sys en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q v prev Inner M(reached_trans _ _ _ _ _ _ Path Build) (reached_trans _ _ _ _ _ _ Path Site)Frame Fe Run PlLo ltac:(lia)Key BO BoArr88 ArrFloor ArrBuf Hi TxPacket FitPacket Size ltac:(change(2701131776<=w2n ws);unfold sourceBase in*;lia)L Name Finished EarlyB PL ltac:(unfold lo;change(w2n YG)with 2701132496;lia)OldCache Registry Limit Dom Byte Snap Targets(fun c l J=>proj1(Each c l J))KB).
Qed.
End QdPI.
Module QdPJ.
Import QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QXH QMg QtQ QlP QCz Qaa Qat.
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
Import QWd QYs Qct.
Import QdB QFr.
Import Qcb QcY QqU QRR QCL QYa QQX Qnq QBv QcD Qln QWW QVZ QBB Qsg Qlt QAN Qb2 QQF QXX Qa8.
Import QMJ QUZ.
Import QaC QeD Qas Qfy QbU Qan Qg8 QAG Qa9 Qai QG Qay Qd3 Qau QaT Qae QYQ QN QT QJ QaP Qcz QbV Qao QY Qab Qeg QeJ QcmU Qcc QaJ Qcmm Qcin QcmV Qcml Q0x QlL Qcmn QnI Qms Qbj Qak Qac QC9 QT2 Qu4 QIN Qaa QfQ QVb Qcmo Qfg Qaj QQ QNr QM7 QLO Qu8 QcnN QcnO QL1 QsN QtQ QXH QMg QlP QCz Qat.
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
Import QaC QcD Qcb Qb2 QeD Qas Qfy QT QbU Qan Qg8 QAG Qa9 QcY Qai QJ Qab QqU Qsg QQX QBv QRR QBB QCL Qlt QN Qau QG Qay QAN Qcz QbV Qae Qd3 QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QQF QXX Qa8 QMJ QdB Qct.
Import QFr QWd QUZ QYs QaT QYQ QUU Qtu Qfg Qsg QuC QY Qab Qae Qau Qb2 Qlt QeJ QO2 QIw Qcoh Qd0a.
Open Scope N_scope.
Import Q5h Qcnj QdPI.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Theorem YktG packet input ctxt s0 fuel(sys en b final s:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en ->reached Yba en Ybs b ->Yj b=Yj en ->evaluate(Ybs,b)=(None,final) ->lower<=clock final ->reached Yba en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbT sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yas out ->reached Yas out Yba en ->YjXU packet sys out en b bs pl rows n bo arr) ->YdS start en bs arr ->exists tx extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Run Late Site Fe NibOrder Sponge PL Key BO Bound BA Prior Sites Cached.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YJX start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Yivv start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:Yb0 b hp ws item)by(change(Yb0(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yay _ _ _ _ ToEn);pose proof(Yay _ _ _ _ Build);pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(YiwB start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key YiwC ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YNa _ _ _ Code Route key J).
exact(YNa _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Yixd sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(YiwD start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybw=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybw=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixY sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,YIe Inner c l ->forall p k,Private p k ->YU c l p k).
{ intros c l(q&Iq&Seg)p k Part.
destruct(Installed q Iq)as((_&Sep&_) &_).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(Yixe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX(YIe Inner)Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yal bs tx)by(unfold Yal;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Yom tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Y6r tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yaz en w q ->Yl7 bs arr tx packet q/\Yiv bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
set(Q:=YIe Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(Yed b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YiwK sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(Yixa sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Y5i sys b(YBA sys en b AcOrigin(YEq en b Frame))Origin Pair0)as Pair.
destruct(Yixf sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdG b dir(YiS c l)).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &_).
apply(YXX en b dir(YiS c l)Frame).
exact(Yirt en dir(YiS c l)tx(Transfer _(proj2(proj2(Pos c l Seg))))). }
assert(Limit0:YdG b dir(YnY Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YxC b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0(q&Iq&Seg).
destruct(Installed q Iq)as((_&_&Away) &_).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
assert(Carry:forall c len,Q c len ->YjZ b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(YVW b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len Tabs(Watch c len J)(ReadsB c len J)). }
assert(Targets:forall q,Inner q ->target_clear sys bs tx arr q ->Ycd(YV q)sys b/\(forall c k,YV q c k ->Q c k)).
{ intros q Iq _;split.
- intros c k a Seg Cell;exact(Keep c k a(ex_intro _ q(conj Iq Seg))Cell).
- intros c k Seg;exists q;auto. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbI b msg).
{ pose proof(YwU en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YCj b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YnV b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaG=Some(ValWord nib)).
{ rewrite(Ykv input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgA pl bo a ->Yfh region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(Yy4 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YC p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfh;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YV3 sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
assert(LiveEntry:Yaz en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yp4 en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yaz b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
exists tx.
exact(YktF Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P ltac:(lia)Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run NibOrder Sponge ltac:(lia)Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
Qed.
End QdPJ.
Module QdPK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw QcE Qb7 Qai Qf4 Qak Qe4 QaJ QbS Qfy QcK QcL Qgf QuH QvS Qy4 QwR Qxp QXI.
Open Scope N_scope.
Import Qaz Qc7 QVe QaR QaX Q4l QbY Qas QHm Qoz QTO QcE Qhl Qeg Qhx Qj7 QBa QaH Qao Qfv QT Qq7 Qai QeJ Qa8 QaP Qf4 Qab Qxb Qiz QzM Qaf QaM QQ QbM QJ QN QG Qak Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qaw Qah Qu8 Qnq QY QW2 QNr QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a QEX Qfy QaT Qau QdC8 QvS QdIW QdIX QCC QdIh QdIi Q5h Qcnj QdL4 QdPF QdPE QdPJ Qw1 Qb9O Qsj QFD QVU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y34.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YktH {F}(c:N)(s:state 64 F)r:YDw(YdT c s)r ->YDw s r.
Proof.
intros[E|(pos&next&live&tag&slots&root&P&L)];[left;exact E|].
right;exists pos,next,live,tag,slots,root;split;[exact P|exact(YKY(YdT c s)s r pos next live tag slots root eq_refl eq_refl eq_refl L)].
Qed.
Lemma YktI {F}(c:N)(s:state 64 F)hp owns bs ts arr old others:YhU(YdT c s)hp owns bs ts arr old others ->YhU s hp owns bs ts arr old others.
Proof.
intros(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13).
split;[exact A1|split;[exact A2|split;[exact A3|split;[exact A4|split;[exact A5|split;[exact A6|split;[exact A7|split;[exact A8|split;[|split;[exact A10|split;[exact A11|split;[exact A12|exact A13]]]]]]]]]]]].
split;[|exact(proj2 A9)].
intros r I;destruct(proj1 A9 r I)as(R&O);split;[|exact O].
exact(YyS(YdT c s)s hp r eq_refl R).
Qed.
Lemma YktJ {F}(c:N)(s:state 64 F)h old others Src bs ts bw ow:YTv(YdT c s)h old others Src bs ts bw ow ->YTv s h old others Src bs ts bw ow.
Proof.
intros(A1&A2&A3&A4&A5&A6).
split;[exact A1|split;[exact A2|split;[exact A3|split;[exact A4|split;[exact A5|]]]]].
intros r I E;exact(YktH c s r(A6 r I E)).
Qed.
Lemma YktK {F}(c:N)(s:state 64 F)bs tx arr extra H Old:YWc(YdT c s)bs tx arr extra H Old ->YWc s bs tx arr extra H Old.
Proof.
intros(hp&old&others&Src&bw&ow&T&Sd&Rest).
exists hp,old,others,Src,bw,ow;exact(conj(YktI c s _ _ _ _ _ _ _ T)(conj(YktJ c s _ _ _ _ _ _ _ _ Sd)Rest)).
Qed.
  Theorem YktL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YkNA start lower ->forall sys(s:S),reached QG.entry_call start Yaf sys ->reached Yaf sys merge_program s ->lower+1<=clock s ->exists bs tx arr extra H Old,YWc s bs tx arr extra H Old.
Proof.
intros D start U P Scans sys s Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
destruct(YktB sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&final&Route&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yay _ _ _ _ Build)as T3.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
pose proof(Yay _ _ _ _ Route)as T4.
destruct(Yyk input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdS start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJX start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(YjIo start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(Y0b out start sys o inc inc bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(YktG out input ctxt s0 k sys inc b final s bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Run ltac:(lia)Site Fe Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&extra&H&Old&Seed);[|exact Before|exists bs,tx,arr,extra,H,Old;exact Seed].
intros o Init To;exact(Y0b out start sys o inc b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Selected(YjXZ out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
  Theorem YktM:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys merge_program s ->exists bs tx arr extra H Old,YWc s bs tx arr extra H Old).
Proof.
refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _(Yl6 1 _ Ycw)(Yl6 1 _ YeF)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock(k+1)s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(YkNC input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
destruct(YktL input ctxt s0(k+1)0 D U1 P1 Scans(YdT 1 sys) (YdT 1 s) (Yi4 1 _ _ _ _ Root) (Yi4 1 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;exact(YktK 1 s _ _ _ _ _ _ Seed).
Qed.
  Theorem transaction_merge_work:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yaf sys ->reached Yaf sys merge_program s ->Qb4.Ybr s merge_program Y34).
Proof.
refine(Ybk _ _ _(Yad _ _ Ycw YktM)).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&F&_).
exact(Ykt7(set_clock k s0)s hp _ bs tx arr old others Src bw ow M(reached_trans _ _ _ _ _ _ Root At)T F).
Qed.
End Facts.
End QdPK.
Module QdPL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
  Section Between.
Variables owner mark:prog 64->bool.
  Fixpoint owned(p:prog 64):bool:=owner p||(negb(mark p)&&match p with|Seq a b|If _ a b=>owned a&&owned b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>owned b|Call(Some(_,Some(_,(_,b))))_ _=>owned b|_=>true end).
Hypothesis closed:forallb(fun item=>owned(fst(snd(snd item))))(functions guestAst)=true.
Lemma YktN(fs:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body sh:forallb(fun item=>owned(fst(snd(snd item))))fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->owned body=true.
Proof.
intros Closed D;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;exact(Closed _ H).
Qed.
Lemma YktO f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->owned body=true.
Proof. exact(YktN(functions guestAst)f ps body sh closed). Qed.
Local Opaque guestAst Yi.
Lemma YktP {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->owned b=true.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YktO f ps body sh D).
Qed.
Lemma YktQ {F}p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->owned p=true ->owner p=false ->owned q=true.
Proof.
intros C Step;destruct Step;cbn[owned];intros Q Off;try(eapply YktP;eassumption);pose proof Q as Q0;rewrite Off in Q;cbn[orb]in Q;apply andb_true_iff in Q as(_&Q);try exact Q;try exact Q0.
all:apply andb_true_iff in Q as(A&B);first[exact A|exact B|match goal with|- owned(if ?c then _ else _)=true=>destruct c;[exact A|exact B]end].
Qed.
Theorem YktR {F}root(start:state 64 F)q u:code start=Yi ->owned root=true ->reached root start q u ->mark q=true ->exists o x,owner o=true/\reached root start o x/\reached o x q u.
Proof.
intros C Root At.
assert(Q:(exists o x,owner o=true/\reached root start o x/\reached o x q u)\/owned q=true).
{ induction At as[|p s q u At IH Step];[right;exact Root|].
destruct IH as[(o&x&O&Ro&In0)|Q];[left;exists o,x;split;[exact O|split;[exact Ro|eapply reached_child;eassumption]]|].
destruct(owner p)eqn:Off;[left;exists p,s;split;[exact Off|split;[exact At|eapply reached_child;[apply reached_root|exact Step]]]|].
right;exact(YktQ p s q u(YJ _ _ C _ _ At)Step Q Off). }
intro Hit;destruct Q as[Q|Q];[exact Q|].
assert(O:owner q=true)by(destruct q;cbn[owned]in Q;rewrite Hit in Q;cbn[negb andb]in Q;rewrite Bool.orb_false_r in Q;exact Q).
exists q,u;split;[exact O|split;[exact At|apply reached_root]].
Qed.
End Between.
End QdPL.
Module QdPM.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao QjV Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qic Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 QaJ Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu Qbv Qd8 QbBK QahK ProtectedGlobal Qcrr QZ QT Qan Qah QQ QbM Qac Qai Qaf QJ QN QG Qae Qa5 QcmF QcmD QaT Qas Qau Qg7 Qad QccK Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM QcrX Q5h QcrY Q6D Qd0b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrn QOY Q84 Qj5 QbS QcvA QSJ Qwr QCd QuD QEA QSr QV6 QIg Qcsq Qd8s Qd8v Qd8z Qd0c.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd90 Qd9F.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QU Qan Qq7 QQ Qai Qaf QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa8 QZ QaP QaM QJ Qab Qa5 QQ Qac Qad Qxb Qiz QzM Qaf.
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
Import QZ QaM QQ QbM Qbv Qac QJ Qa5 QN QG Q1f Qic Qtu QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qah Qu8 Qnq QIw QW2 QL1 Qcrd QH7 QVP Qcrb QDo Qd8 QM7 QPM Qcro Qcrn QOY QSO Qcsi Qcsc QuD QF1 QAm QbS QaJ Q84 QkT.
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
Import QG QN Qai QQ QZ QaM QcO Qa5 Qbv QJ Qab QzM Q9S QEA QV6 Q75 QrT Qah Qac Qcv8 Qcv9 QAK QH7 QOY QUU Qic Qtu QVP QDo Qd2Y QPM Qd3B Qd3A Q7K Qd2X Q45 Q8O Qd3E QIg QCd QuD Qwr QzH QzI Qd2j QEX QF1 QkT QCn Qd3i Qd3h Qd65 Qd2Z Q9g Qd9A Qd9B QuW Qiu Qd8 Qd9C Qd9D QUJ Q5h Qd0b Qd98 Qd9E QdBY QdBZ QdBw QdC7 QdC8 Qrn QdDV QdDW Qd3Z Qd3W Qd90 QdBW QuZ Qfa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd90.
Local Opaque evaluate Yi guestAst.
Import Qqs Qiu QuW QcO QkT Qfa Qic Qrn.
  Definition YktS:N:=4194303.
Definition YktT(start:S)lower:=forall site ls ret out del,reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower+13<=clock ret ->Yl ret out 24=Word del ->del<>n2w 0 ->exists count,Yl ret del 24=Word count/\w2n count<=YktS.
Definition YktU(start:S)cut:=forall site els ret msg packet ptr del,reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock site)in Ya e(strlit "msg")msg ->YpK e msg ->Yl e msg 24=Word ptr ->(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yn e packet ->evaluate(Ybe,e)=(Some(panSem.Return(ValWord packet)),ret) ->cut<=clock ret ->Yl ret packet 24=Word del ->del<>n2w 0 ->exists front hp owns,w2n packet+96<=w2n front/\w2n hp<=w2n Yy/\YjqJ ret front hp owns del.
Lemma YktV(s:S)front hp owns tab:sourceBase<=w2n front ->w2n hp<=w2n Yy ->YjqJ s front hp owns tab ->exists count,Yl s tab 24=Word count/\w2n count<=YktS.
Proof.
intros Low Up(keys&nodes&ord&pos&cap&size&stride&_&_& (_&Cell) &_&_&_&_&Sizes&Le&_&_&Pc&Top&_&Place).
exists pos;split;[exact Cell|unfold YktS].
change(w2n Yy)with 2952790016 in Up;unfold sourceBase in Low;change(w2n tab+88<=2965299200)in Top.
assert(S20:20<=stride)by(destruct Sizes;lia).
pose proof(N.mul_le_mono_l 20 stride(cap+1)S20)as Mul.
destruct Place as[(H&B1&B2&B3)|(F&B1&B2&B3&_)];[|lia].
destruct H as(H&_);change(w2n Yy)with 2952790016 in H;lia.
Qed.
Theorem YktW input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YnL start lower ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->YktU start(lower+1+1+1+1).
Proof.
intros D start Hist U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits site els ret msg packet ptr del Rsc Enter e Me Region Cell[Zero|Low]HpE Run Time Del NZ.
- rewrite Zero in Cell.
destruct(proj1(QdB6.YjwR input ctxt s0 k lower site ret els msg packet del D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits(QdBX.YjxI input ctxt s0 k lower D Hist U P)(QdBI.Yjwr input ctxt s0 k lower D Hist U P) (QdBY.YjxU input ctxt s0 k lower D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits)Rsc Enter Me Region Cell HpE Run Time Del NZ))as(bs&tx&fence&first&front&hp&item&logs&owns&Gap& (_&_&Top) &_&Table&_).
exists front,hp;eexists;exact(conj Gap(conj Top Table)).
- destruct(proj1(QdAr.Yjvd input ctxt s0 k lower site ret els msg ptr packet del D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rsc Enter Me Region Cell Low HpE Run Time ltac:(intros bo arr pl rows n bs ws key tx log buf dir floor fence first stop p child front s z x y head finish out Rp Open Hp Route Tf;refine(QdB3.YjwG input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop front p s z x y head finish out child D U P Seeds Setters Auth Transfers Rp Open Route _ Hp);destruct Route as(_&_&_&_&_&_&_&_&_&_&Rr);pose proof(evaluate_clock _ _ _ _ Rr)as Le;lia)Del NZ))as(en&mid&frame&front&bs&tx&fence&first& (_&_&_&_&_&Gap) &_&w&item&owns&hp&logs& (_&_&_&_&_& (_&Top)) &_&Table&_).
exists front,hp;eexists;exact(conj Gap(conj Top Table)).
Qed.
Theorem YktX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yoz start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YktU start(lower+1+1+1+1+1) ->YktT start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet del Rc Enter Body Tfin Dc Nz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(Yay _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(YLO input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YJ1 input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjpZ _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YIl start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjpY _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yay _ _ _ _ Hit)as Ten.
destruct(YMu input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yl b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjIw start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Q84.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(Yyk input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
  destruct(YjLx input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yl sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm2.YcG bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
  pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjLy input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as(Layout&_&_& (Tabs&_) &_&_& (MsgP&Geo&_)).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&_).
pose proof Layout as(Me&Region&Cell&Kind&_).
assert(Visit:reached QG.entry_call start Ybe(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
assert(HpE:Yn(set_locals els(dec_clock sc))packet).
{ destruct(Yzc _ ret(ValWord packet) (YJ _ _(proj1 M)_ _ Visit)Body)as(q&E&H);injection E as<-;exact(proj1 H). }
destruct(Results sc els ret msg packet ptr del Rc Enter Me Region Cell Kind HpE Body ltac:(lia)Dc Nz)as(front&hpf&owns&Gap&Top&Table).
refine(YktV ret front hpf owns del _ Top Table).
assert(Low:sourceBase<=w2n YG)by(apply N.leb_le;vm_compute;reflexivity).
assert(TxMsg:w2n tx+72<=w2n msg).
{ destruct Tabs as(? & ? & ? & ? &_&_&_&_&O2&O3&_);lia. }
lia.
Qed.
Theorem YktY input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yoz start ->YIO start ->forall lower,lower<=clock start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YktT start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbR start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YwI input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(YjxW input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Y5V start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiC _ _ Setters) (Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YktU start(lower+1+1+1+1+1))by exact(YktW input ctxt s0 k(lower+1)D(YjTH start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(YiC _ _ Setters) (Ym2 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(Yjl8 input ctxt s0 k(lower+1)D U P Seeds(Yk0Q start _(Yk0R input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(Yjkm input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk3e input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(YktX input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdPM.
Module QdPN.
Import QcrV QA4 Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qaf QJ QY QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qkf QccK Qaj Qab Q0s Qav QbH Qbp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QQz QcmL QaM Qkp.
Import Qbj Q15 Qcqt Qcqy QcrX QWQ QA4 Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qaf QJ QY QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QcmF QcmD QaT QlS Qas Qau Qg7 Qkf QccK Qaj Q0s Qaq Qv8 QaP Qbp QcR QaL Qfj.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qea Qab QaN Qav QY3 QQz QZv QWQ QY1 QeL Qam QDW QaM Qkp Q0z QMl QSH Qgi QcmQ Qc7 Q1r Qcqv Qcqw Qcqx.
  Definition scan_mark(p:prog 64):bool:=match p with Dec k _ _(Seq(If(Cmp asm.NotEqual(Var Local a)_)_ _)_)=>bool_decide(k=strlit "del")&&bool_decide(a=strlit "del")|_=>false end.
Definition YktZ(f:funname):=negb(existsb(fun g=>bool_decide(f=g))(List.map strlit["process_transaction";"execute_block";"verify_stateless_new_payload";"run_attempt";"main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"])).
Lemma Ykta {F}K leaf cut effect(root:prog 64)(start:state 64 F)(L:state 64 F->Prop):code start=Yi -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t) -> (forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t) -> (forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t)) ->forall p q u s,caller_path cut q u p s ->spine_target K leaf cut effect p=Some q ->reached root start p s ->L s ->L u.
Proof.
intros coded same leaves effects p q u s P;induction P as[H|k sh e b s v Off E Sh Next IH|a b s mid Off E Next IH|k sh f args q0 s pc ls rt v mid Off Enter E S1 S2 Next IH];intros Check At Init.
- exact Init.
- cbn[spine_target]in Check;rewrite Off in Check;destruct(free_name K k)eqn:Free;[|discriminate Check].
exact(IH Check(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E Sh))(YjBq K L same k v s Free Init)).
- cbn[spine_target]in Check;rewrite Off in Check;destruct(keeps K leaf effect a)eqn:Keep;[|discriminate Check].
refine(IH Check(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))_).
refine(YjBs K leaf effect root start L _ _ _ a Keep s mid _ Init E);first[eassumption|eapply reached_child;[exact At|apply seq_left_run]].
- cbn[spine_target]in Check;rewrite Off in Check;destruct(effect f args)eqn:Eff;[|discriminate Check];destruct(free_name K k)eqn:Free;[|discriminate Check].
exact(IH Check(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter E S1 S2)) (YjBq K L same k v _ Free(effects(DecCall k sh f args q0)s f args pc ls rt v mid Eff(conj eq_refl eq_refl)At Init Enter E))).
Qed.
Example Yktb:forallb(YaF scan_mark YktZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_scan_sites:enclosing_on_spine Yrs scan_mark YktZ receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example push_scan_sites:enclosing_on_spine scan_mark scan_mark YktZ stable_push=Some Yzw.
Proof. vm_compute;reflexivity. Qed.
Definition Yktc(p:prog 64):bool:=match p with Dec _ _ _ q=>excludes_site scan_mark YktZ q|_=>false end.
Example scan_tail_free:Yktc Yzw=true.
Proof. vm_compute;reflexivity. Qed.
Example scan_marked:scan_mark Yzw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mark_here {F} mark q(u s:state 64 F):mark q=true ->caller_path mark q u q s ->u=s.
Proof. intros H P;inversion P;subst;try congruence;reflexivity. Qed.
  Lemma Yktd(c x w:S)bo l P:mapped c ->reached Yb4 c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->Yao x bo 72 l ->YDf x l P ->caller_path scan_mark Yzw w stable_push x -> (forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\ (forall a,P a ->memory w a=memory x a) /\mapped w/\memaddrs w=memaddrs x/\be w=be x/\ (forall lo,Ykg(YPm lo)x ->Ykg(YPm lo)w) /\ (FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,Yqq a ->memory w a=memory x a).
Proof.
intros Mc From M Bo(Dom&Ptr)Live Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold Yhq4 in Run.
inversion Run as[?|?|?|k0 sh0 f0 args0 q0 s0 pc ls rt rv z Off Enter Call S1 S2 Tail];subst.
set(rt:=shape_of rv)in*;pose proof(eq_refl:shape_of rv=rt)as S2.
inversion Tail as[?|?|a1 b1 s1 mid1 Off1 Store Next|?];subst;pose proof(mark_here _ _ _ _ scan_marked Next)as Eqw;subst mid1.
destruct(YdTq true x pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMY x _ _ _(YdJ x _ _ _ Bo)Dom Ptr)as Read.
change(eval x(Ybb(strlit "bo")(YS3 true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(YJl true)rv(set_locals(locals x)z))(Y8L true)=Some(ValWord v)).
{ destruct(Yuq _ _ _ _ Store)as(v&Ev).
refine((fun H=>_)(YdTe c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[YdTc List.In];auto)Ev)); [destruct H as(w0& ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(YdTi true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold Yhq4.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v&Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(Yf8N x z w l P(YJl true)(Y8L true)rv v M Live Call Val Store)as(_&Keep).
destruct(Ybm _ _ _ _ Store)as(Loc&Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ Store)as(D2&_&B2&_).
split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]].
- intros k Ne;rewrite Loc;exact(Yat _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(YI _ _ _ _ Store(YI _ _ _ _ Call0 M)).
- intros lo Top;unfold Ykg;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
exact(YjDG _(set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[rewrite Glob;exact(YjEF x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(YjDk x z w l P(YJl true)(Y8L true)rv v a M Live Call Val Store Hi).
Qed.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy0 bo rcs j).
Local Abbreviation Inv0:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhz:=(Yhz bo rcs j raw rd stb sd rc sc).
Local Abbreviation Steady:=(steady O bs log Yhz).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhz caller).
Hypothesis Free:YKT O item bs arr tx msg Yhz.
Hypothesis Facts:YjEK O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Local Abbreviation YO5:=(Qcqy.YO5 O bs bo log rcs j raw rd stb sd rc sc).
Local Abbreviation YZ0:=(Qcqy.YZ0 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free).
Theorem Ykte z w:Inv0 z ->reached Yb4 caller receipt_rows z ->reached receipt_rows z Yzw w ->Carry w/\FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\ forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Inv At Inside;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(YjDN O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjDV Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  destruct(Y5z Yrs scan_mark YktZ Yktb _ _ rows_scan_sites z w Yzw(proj1 Mz)Inside scan_marked)as(x&Path&Inside1).
destruct(Y5z scan_mark scan_mark YktZ Yktb _ _ push_scan_sites x w Yzw(YJ _ _(proj1 Mz)_ _(cut_path_reaches _ _ _ _ _ Path))Inside1 scan_marked)as(w1&Path2&Inside2).
assert(w1=w).
{ destruct(Ya5 _ _ _ _ Inside2)as[(_&Eq)|(p&y&Edge&Next)];[exact Eq|exfalso].
pose proof(YJ _ _(YJ _ _(proj1 Mz)_ _(cut_path_reaches _ _ _ _ _ Path))_ _(cut_path_reaches _ _ _ _ _ Path2))as Cw.
pose proof(YfB _ _ _ _ Cw Edge)as Cy;pose proof scan_tail_free as Off;rewrite scan_shape in Edge,Off;inversion Edge;subst;cbn[Yktc]in Off.
pose proof(YaU _ _ Yktb _ _ _ _ Cy Off Next)as X;discriminate X. }
subst w1.
assert(OutPtr:FLOOKUP(locals x)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr")).
{ refine(Ykta[strlit "out"]store_leaf Yrs(fun f _=>YjEE f)receipt_rows z(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))(proj1 Mz)ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybm _ _ _ _ Ev));exact E|rewrite(proj2(Ybm _ _ _ _ Ev));exact G])ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjEF u0 t0 f args b ls rt v(YJ _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])receipt_rows stable_push x z Path rows_scan(reached_root _ _)(conj eq_refl eq_refl)). }
destruct OutPtr as(Out&Ptr).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YtC,z)=(None,?m),B:caller_path _ _ _ YBu ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YI _ _ _ _ Loop Mz)as M1.
  set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhz a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\outside Yhz a).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhz b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydf z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhz raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhz rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhz stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhz sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YZ0 z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 _ Sc))). }
destruct(YfDP z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(YjDH YtC z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfDh u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(YhqB Yrs stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YBu u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(YjDF YBu u1(w2n hp)(proj1 M1)NoInit Yrs rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
  pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(YZ0 z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi&Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(Ydf z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yao x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yl in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 _ Sc))). }
assert(Live2:YDf x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yfa,Yl in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
destruct(Yktd caller x w bo stb P2 Mc Atx Mx Bx Slot72x Live2 Path2)as(Lw&Kw&Mw&Dw&Bw&Topw& (Pw&Sw)).
pose proof(reached_trans _ _ _ _ _ _ Atx(cut_path_reaches _ _ _ _ _ Path2))as Atw.
split;[|split].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(YO5 a A))]]. }
refine(YjDM O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhz Free caller z w hp Cz H(Topw _ Top2)_ _ _ _).
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(exact(conj Hi Free1));apply Kept;exact(conj Hi(or_introl Free1)).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
-   intros c Nl Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcV.YeN(strlit "nl")(YtC,z)YjEG _ _ Loop(or_introl eq_refl));exact Nl).
rewrite(Sw a Hi).
rewrite(YjED u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit(cut_path_reaches _ _ _ _ _(YhqB Yrs stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(YjDm z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
  Import Qbo QkD.
Definition Yktf(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "dcap")|_=>false end.
Fixpoint spine_clear(k m:prog 64->bool)(p:prog 64):bool:=negb(k p) &&(m p||negb(m(before_mark k p)) &&match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>spine_clear k m b|_=>false end).
Lemma Yktg {F}(k m:prog 64->bool)T(u:state 64 F)p s:caller_path m T u p s ->spine_clear k m p=true ->m(before_mark k T)=true ->caller_path m(before_mark k T)u(before_mark k p)s.
Proof.
intros P;induction P as[H|key sh e b s v Off E Sh Next IH|a b s mid Off E Next IH|key sh f args q0 s pc ls rt v mid Off Enter E S1 S2 Next IH];intros Check Top.
- exact(at_mark _ _ _ Top).
- cbn[spine_clear]in Check;rewrite Off in Check;apply andb_true_iff in Check as(K&Check);cbn[orb]in Check;apply andb_true_iff in Check as(M&Check).
apply negb_true_iff in K,M;cbn[before_mark]in M|-*;rewrite K in M|-*;exact(after_dec _ _ _ _ _ _ _ _ _ M E Sh(IH Check Top)).
- cbn[spine_clear]in Check;rewrite Off in Check;apply andb_true_iff in Check as(K&Check);cbn[orb]in Check;apply andb_true_iff in Check as(M&Check).
apply negb_true_iff in K,M;cbn[before_mark]in M|-*;rewrite K in M|-*;exact(after_seq _ _ _ _ _ _ _ M E(IH Check Top)).
- cbn[spine_clear]in Check;rewrite Off in Check;apply andb_true_iff in Check as(K&Check);cbn[orb]in Check;apply andb_true_iff in Check as(M&Check).
apply negb_true_iff in K,M;cbn[before_mark]in M|-*;rewrite K in M|-*;exact(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Enter E S1 S2(IH Check Top)).
Qed.
Definition body_tail:=match scan_body with Dec _ _ _ q=>q|_=>panLang.Skip end.
Example body_shape:scan_body=Dec(strlit "dcap")One(panLang.Load One(increment(strlit "del")(n2w 24)))body_tail.
Proof. vm_compute;reflexivity. Qed.
Definition Ykth:=match enclosing_on_spine scan_mark Yktf YktZ Yd4 with Some p=>p|None=>panLang.Skip end.
Definition Ykti:=match Ykth with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example region_closed:forallb(YaF Yktf YktZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example region_marked:Yktf scan_body=true. Proof. vm_compute;reflexivity. Qed.
Example full_sites:enclosing_on_spine scan_mark Yktf YktZ Yd4=Some Ykth.
Proof. vm_compute;reflexivity. Qed.
Example Yktj:Ykth=Dec(strlit "del")One YjEM(Seq(If scan_guard scan_body panLang.Skip)Ykti).
Proof. vm_compute;reflexivity. Qed.
Example full_before:before_mark YJD Ykth=Yzw/\spine_clear YJD scan_mark Yd4=true/\ excludes_site Yktf YktZ Ykti=true/\ match scan_body with Dec _ _ _ q=>excludes_site Yktf YktZ q|_=>false end=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yktk(caller u:S):mapped caller ->reached Yd4 caller scan_body u ->exists w v,caller_path scan_mark Yzw w Yb4 caller/\eval w YjEM=Some v/\One=shape_of v/\u=set_var(strlit "del")v w/\ exists g,eval u scan_guard=Some(ValWord g) /\g<>n2w 0.
Proof.
intros M At;destruct(Y5z scan_mark Yktf YktZ region_closed _ _ full_sites caller u scan_body(proj1 M)At region_marked)as(w&Path&Inside).
destruct full_before as(Fb&Clear&Rest&Tail).
pose proof(Yktg YJD scan_mark _ w _ caller Path Clear ltac:(rewrite Fb;exact scan_marked))as P1;rewrite Fb in P1.
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))as Cw.
rewrite Yktj in Inside.
destruct(Ya5 _ _ _ _ Inside)as[(X&_)|(p1&y1&E1&N1)];[apply(f_equal Yktf)in X;rewrite region_marked in X;vm_compute in X;discriminate X|].
pose proof(YfB _ _ _ _ Cw E1)as C1;inversion E1;subst.
match goal with H:eval w YjEM=Some ?v|- _=>exists w,v;split;[exact P1|split;[exact H|]];rename H into Ev end.
split;[assumption|].
destruct(Ya5 _ _ _ _ N1)as[(X&_)|(p2&y2&E2&N2)];[apply(f_equal Yktf)in X;rewrite region_marked in X;vm_compute in X;discriminate X|].
pose proof(YfB _ _ _ _ C1 E2)as C2;inversion E2;subst;[|exfalso].
2:{ pose proof(YaU _ _ region_closed _ _ _ _ C2 Rest N2)as X;rewrite region_marked in X;discriminate X. }
destruct(Ya5 _ _ _ _ N2)as[(X&_)|(p3&y3&E3&N3)];[apply(f_equal Yktf)in X;rewrite region_marked in X;vm_compute in X;discriminate X|].
inversion E3;subst.
match goal with H:eval _ scan_guard=Some(ValWord ?g) |- _=>rename H into Eg;rename g into gv end.
destruct(negb(bool_decide(gv=n2w 0)))eqn:On.
- destruct(Ya5 _ _ _ _ N3)as[(_&X)|(p4&y4&E4&N4)].
+split;[exact(eq_sym X)|exists gv;split;[rewrite<-X;exact Eg|intros ->;discriminate On]].
+exfalso;pose proof(YfB _ _ _ _ C2 E3)as C3;rewrite body_shape in E4;pose proof(YfB _ _ _ _ C3 E4)as C4;rewrite body_shape in Tail;inversion E4;subst.
pose proof(YaU _ _ region_closed _ _ _ _ C4 Tail N4)as X;rewrite region_marked in X;discriminate X.
- exfalso;destruct(Ya5 _ _ _ _ N3)as[(X&_)|(p4&y4&E4&_)];[apply(f_equal Yktf)in X;rewrite region_marked in X;vm_compute in X;discriminate X|inversion E4].
Qed.
End QdPN.
Module QdPO.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK Qagi ProtectedGlobal Qcrr QZ Qan QbM Qac QbX Q5D QcmF QcmD QaT Qas Qau Qg7 QnN QccK Qab Q0s QOS Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL Qkp QcrX Q5h QcrY Qd0b.
Import QN QT QG QQ QJ Qai QaM Qa5 QkD QE2 Q6D Qaf Qcqj.
Import Basic HostMemory.
Import Qgf IRBackCapBuilderShift.
Import QdOo QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QcrV Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT Qas Qau Qg7 QnN QccK Qab Q0s QOS.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QQz QcmL QaM Qkp.
Import Q15 Qcqt Qcqy QcrX QWQ Qau.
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
Import QZ QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QcmF QcmD QaT Qas Qau Qg7 QnN QccK Q0s Qv8 QaP.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qab QOS QQz QWQ QY1 QeL QaM Qkp QcmQ Qc7 Qcqw Qcqx.
Import QdPM QdPN QkD QiD QdP3 QdOp.
Import QcrM QcrV QcrU.
  Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhz bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QdOo.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOo.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Example prefix_scan_sites:enclosing_on_spine YtS scan_mark YktZ Yb4=Some receipt_rows.
Proof. vm_compute;reflexivity. Qed.
Lemma Yktl:YjGJ caller del/\YjGK caller del.
Proof.
destruct Storage as(Scr&_&Early0&_& (Out&_) &Pub).
assert(Both:del<>n2w 0 -> (forall en rv t,reached Yb4 caller(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\ (forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64)).
{ intro Nz;destruct(Pub Nz)as(logs&hp&Slot&Nonzero&High&H&Fit&Data&Front&Above&Room&Cells).
assert(LowOut:w2n YG<=w2n out)by lia.
pose proof(YjGQ O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct(QdOo.credit_frames O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0 Writers out logs P Cells)as(Logs&Field).
destruct Early0 as(Bo&_&_&Id& (Cell&_) &_).
assert(Apart:forall a,YjFo caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_&Off)|(Hi&_)].
- assert(W0:Yy0 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W0);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yo in Hi by(pose proof(w2n_lt hp);lia);lia. }
destruct(YjGC caller bo rcs out logs hp j(path_mapped _ _ _ _ M0 Root)Out Slot Nonzero High H Fit(conj LowOut Scr)Data Bo Id Cell Front Above Room Apart Logs Field)as(Encoder&Count).
split;[|exact Count];intros en rv t At E;destruct(Encoder en rv t At E)as(K&Keep).
split;[exact K|intros a(Hi&_);exact(Keep a Hi)]. }
split;intro Nz;[exact(proj1(Both Nz))|exact(proj2(Both Nz))].
Qed.
Lemma Yktm w:reached Yb4 caller Yzw w ->exists z,reached Yb4 caller receipt_rows z/\reached receipt_rows z Yzw w/\ Before z/\(del<>n2w 0 ->held caller z) /\YjGK caller del.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y5z YtS scan_mark YktZ Yktb _ _ prefix_scan_sites caller w Yzw(proj1 Mc)At scan_marked)as(z&Path&Inside).
exists z;split;[exact(cut_path_reaches _ _ _ _ _ Path)|split;[exact Inside|]].
pose proof(YjGQ O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr&_&Early0&_).
assert(B:Before z).
{ refine(Ykta YWD before_leaf YtS YZl Yb4 caller Before(proj1 Mc) (YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j) (YjDb O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0) (YjDd O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)Yb4 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }
split;[exact B|].
pose proof Yktl as(Enc&Small).
split;[|exact Small].
intro Nz.
refine(proj2(Ykta YWD before_leaf YtS YZl Yb4 caller(both O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)(proj1 Mc)_(YjGL O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0) (YjGM O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0 Writers(Enc Nz))Yb4 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_)).
- intros s t D0 Dm B0 Lo(Inv&Hk);split;[|exact(held_data caller s t D0 Hk)].
exact(YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t D0 Dm B0 Lo Inv).
- split;[|exact(YjDq caller)].
exact(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P).
Qed.
Theorem Yktn w:reached Yb4 caller Yzw w ->YjEY O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w/\ FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out").
Proof.
intro At;destruct(Yktm w At)as(z&Az&Inside&B&Held&Small).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct Storage as(_&Free&Early0&Rows&Scan&_).
destruct(Ykte O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Free Rows z w B Az Inside)as(C&Out&Keep).
split;[split;[exact C|intro Nz;refine(YjDs caller z w(Held Nz)_)]|exact Out].
assert(Cnt:exists c,Ya z(strlit "nl")c).
{ destruct(Y5z Yrs scan_mark YktZ Yktb _ _ rows_scan_sites z w Yzw(YJ _ _(proj1 Mc)_ _ Az)Inside scan_marked)as(x&Path&_).
inversion Path;subst.
match goal with A:evaluate(YtC,z)=(None,_) |- _=>rename A into Loop end;unfold YtC in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop.
destruct(eval z(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl"))))as[g|]eqn:G;[|discriminate Loop].
clear Loop;cbn[eval lookup_kvar]in G.
destruct(FLOOKUP(locals z)(strlit "i"))as[[[a]| |]|];try discriminate G;destruct(FLOOKUP(locals z)(strlit "nl"))as[[[c]| |]|]eqn:N;try discriminate G.
exists c;exact N. }
destruct Cnt as(c&Cnt);exact(Keep c Cnt(Small Nz z c Az Cnt)).
Qed.
Theorem Ykto u:reached Yd4 caller scan_body u -> (forall c,del<>n2w 0 ->Yl caller del 24=Word c ->w2n c<=YktS) ->Ye5m u(strlit "del")YktS.
Proof.
intros At Bound;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Yktk caller u Mc At)as(w&v&Path&Read&_& -> &g&Guard&On).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Aw;pose proof(path_mapped _ _ _ _ Mc Aw)as Mw.
destruct(Yktn w Aw)as(C&Out).
destruct Storage as(_&_&_&_& (Oc&Od&Sd&Rows) &_).
pose proof(proj2(proj2(proj1 C)))as Sy.
assert(V:v=ValWord del).
{ refine(loaded_word w _ v(out+n2w 24)%w del Read _ _).
- unfold Ya in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst v.
assert(Dl:Ya(set_var(strlit "del")(ValWord del)w)(strlit "del")del)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Nz:del<>n2w 0).
{ intro E;apply On;unfold scan_guard in Guard;cbn[eval]in Guard;unfold Ya in Dl;rewrite Dl,E in Guard.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Guard;injection Guard as<-;reflexivity. }
destruct(Rows Nz)as(count&stride&keys&ord& (Cell&Sc) &_&_&_&Dom&_).
exists del,count;split;[exact Dl|split;[split|exact(Bound count Nz Cell)]].
- change(memaddrs w(del+n2w 24)%w);rewrite(proj2 Mw),<-(proj2 Mc);exact(Dom 24 ltac:(cbn;auto)).
- change(memory w(del+n2w 24)%w=Word count).
rewrite(YjEZ O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w _ Nz C Sc);exact Cell.
Qed.
End Exit.
End QdPO.
Module QdPP.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qc7 QVe QaR QaX Q4l QbY QHm QTO Qhx Qj7 QBa QaH Qao Qfv Qq7 Qa8 Qxb Qiz QzM Q1f Qtu QU8 QC9 QnI QqU Qms QrT QzX QsN Qu8 Qnq QW2 QL1 Qsg QM7 QO2 QIw QH7 Qd0a Qarr QaP Qh5 Qeg QmM Qhl Qgv QaeY Qoz Qhf Qdu QbBK QahK ProtectedGlobal Qcrr QZ QbM QcmF QcmD QaT Qas Qau Qg7 QccK Qab Q0s Q8t Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcqZ QU Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QcrX Q5h QcrY Qd0b.
Import QN QT QG QQ QJ Qah Qaw QcE Qb7 Qai QaM QaW Qa5 Qbv QbS Q6D Qcqj.
Import Basic HostMemory.
Import QcK QcL Qgf Qxp Qdk QeT IRBackCapBuilderShift.
Import QdOo QdOp QdPL QdP3 QiD Q7h QdPM QdPN QdPO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Example region_owned:forallb(fun item=>owned after_message Yktf(fst(snd(snd item))))(functions guestAst)=true/\ owned after_message Yktf QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:YeM after_message QG.entry_call=[Yd4].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start scan_body u ->exists caller,reached QG.entry_call start Yd4 caller/\reached Yd4 caller scan_body u.
Proof.
intros M At;destruct(YktR after_message Yktf(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At region_marked)as(o&x&O&Ro&Inside).
pose proof(Yc3 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.
Theorem Yktp input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Ykrx start lower ->YktT start lower ->forall u,reached QG.entry_call start scan_body u ->Ye5m u(strlit "del")YktS.
Proof.
intros D start Ends U P Packets Deletions u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller&At&Inside).
destruct(YksJ start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&_) &_&_).
rewrite<-Eq in Storage,Pk.
assert(Cell:Yl caller out 24=Word del).
{ pose proof Storage as(_&_&_&_& (Out1&Cell&_) &_).
assert(o=out)by(unfold Ya in Out,Out1;rewrite Out in Out1;now injection Out1);subst o;exact Cell. }
refine(Ykto O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller D M Base At U P World Layout Storage Pk _ u Inside _).
- intros p s r t A E;pose proof(Ends p s r t A E);lia.
- intros c Nz C;rewrite Eq in Cell,C.
destruct(Deletions site ls ret out del Rs Enter Run ltac:(lia)Cell Nz)as(count&Cc&Le).
change(Yl ret del 24=Word c)in C;rewrite Cc in C;injection C as<-;exact Le.
Qed.
Section Facts.
Hypothesis Ycw:covered_starts YeT.
Hypothesis YeF:covered_starts YxX.
  Theorem Yktq:covered_starts(fun _ _ s0 k=>forall u,reached QG.entry_call(set_clock k s0)scan_body u ->Ye5m u(strlit "del")YktS).
Proof.
refine(YWT 14(fun input ctxt s0 k=>forall u,reached QG.entry_call(set_clock k s0)scan_body u ->Ye5m u(strlit "del")YktS)_ _ _).
- refine(Ybk _ _ _(Yad _ _ Ygd(Yad _ _ Ycw YeF))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
destruct(Ycm _ _ _ U P)as(U1&P1).
refine(Yktp input ctxt s0 k 0 D _ U1 P1(Ykrz input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1) (YktY input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)).
intros p s r t A E;exact(Ykjk 14 s0 k p s r t Late A E).
- intros input ctxt s0 k _ All u At;exact(All(raised 14 u)(YxA 14 _ _ _ _ At)).
Qed.
End Facts.
End QdPP.
Module QdPQ.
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
Import Qau Qa8 QaP QaM QY QJ Qab QQ Qak Qxb Qiz.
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
Import Qic Qtu QC9 Qms QzX QF0 QNr QL1 QaW QfQ QAF Qp9 QOY Qt9 QSO QuD QY QkT.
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
Import QG QN QQ QaM Qp9 QcO Qak QJ Qab QV6 Qt9 QOY Qic Qtu QfQ Q7K Q45 QIg QCd QuD QkT Qd3i Qd3h Qd3Z QSY QUJ QdC7 Qfa.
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
Import Q7v Q2P QK4 Qc3c QkT QUT Q6g QcvA QSY.
Import Qbs QFk QaP QdB QQ QG QN QJ QY Qa0 QaT Qau Qas Qab ProtectedGlobal QT Q70 Q7f QaM Qak QEm Q8J QHm Qiz Qp9 Qb2y Q5r SiteTracker QbL QXx QqP Qxb QAF QlD Qb2t QbY QQA QyC QSN QHL Qt9 Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD QiP QcGA Qr0 QaR.
Import QaX QaW Q4l QVe Qb11 Qic QcK QUJ QdOe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY Qll QdOf QdOj QdOk QdOi QdOn QdPC QG8 Q7c QcM QfH QdOm QdPD QkI Qgf QdL4 QdPE Qak QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition Yktr:N:=4194303.
Definition Ykts:N:=1886115732560690051739771376.
Definition YcTE:prog 64:=Yh guestFn_update_builder_from_tx.
Definition builder_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yaf sys ->Ybv heap_rate Yaf sys YcTE Ykts).
Definition Yktt:Prop:=covered_starts(fun _ _ s0 k=>YkrE(set_clock k s0)Yktr).
Definition loop_row l p:N:=match YIC l(Yi3 YrP)p with Some n=>n|None=>0 end.
Definition inner_mark:prog 64->bool:=Ykqi(strlit "j") (is_local(strlit "ns")).
Definition log_mark(p:prog 64):bool:=match p with While(Cmp Less(Var Local i) (Var Local n)) (DecCall x _ _ _ _)=>bool_decide(i=strlit "i" /\n=strlit "nl" /\x=strlit "slot")|_=>false end.
Definition Yktu:=[(inner_mark,Ykqb)].
Definition copy_row:N:=Eval vm_compute in loop_row Yktu YZX.
Definition warm_row:N:=Eval vm_compute in loop_row[]warm_body.
Definition Yktv:N:=Eval vm_compute in loop_row[]Ykqs.
Definition fixed_row:N:=Eval vm_compute in loop_row[]Ykr5.
Definition del_row:N:=Eval vm_compute in loop_row[]deletion_row.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykqq)YZX copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykqp)warm_body warm_row(address_limit+1).
Definition slots_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykqr)Ykqs Yktv slot_limit.
Definition Yktw:N:=Eval vm_compute in scan_cost(below(strlit "i")eighteen)Ykr5 fixed_row 18.
Definition Yktx:N:=Eval vm_compute in scan_cost(below(strlit "i")YPE)deletion_row del_row Yktr.
Definition tx_loops:=[(copy_mark,copy_price);(inner_mark,Ykqb);(Ykr4,Yktw);(warm_mark,warm_price);(Ykqo,slots_price);(log_mark,log_loop_price);(Ykr6,Yktx)].
Definition Ykty:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y34)::YrP).
Definition tx_seed:list(mlstring*N):=((strlit "update_builder_from_tx",Ykts)::message_rows).
Definition tx_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yi3 Ykty)tx_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition Yktz:N:=Eval vm_compute in match row_price tx_loops(Yi3 Ykty)tx_rows Yaf with Some n=>n|None=>0 end.
Definition Yku0:list(mlstring*N):=[(strlit "process_transaction",Yktz)].
Definition Yku1:N:=Eval vm_compute in match row_price[] (Yi3 YrP)Yku0 YdI with Some n=>n|None=>0 end.
Definition Yku2:N:=Eval vm_compute in YkVv heap_rate Yku1.
Definition YYm(o:option N)n:bool:=match o with Some k=>k=?n|None=>false end.
Lemma some_value(o:option N)n:YYm o n=true ->o=Some n.
Proof. destruct o as[k|];[|discriminate];intro H;apply N.eqb_eq in H;subst k;reflexivity. Qed.
Lemma Yku3:YYm(YIC Yktu(Yi3 YrP)YZX)copy_row=true/\ YYm(YIC[] (Yi3 YrP)warm_body)warm_row=true/\YYm(YIC[] (Yi3 YrP)Ykqs)Yktv=true/\ YYm(YIC[] (Yi3 YrP)Ykr5)fixed_row=true/\YYm(YIC[] (Yi3 YrP)deletion_row)del_row=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yku4:YeM inner_mark QG.entry_call=[YkqY] /\YeM log_mark QG.entry_call=[log_loop] /\ YeM copy_mark QG.entry_call=[copy_loop] /\YeM warm_mark QG.entry_call=[warm_loop] /\YeM Ykqo QG.entry_call=[Ykqt] /\ YeM Ykr4 QG.entry_call=[fixed_loop] /\YeM Ykr6 QG.entry_call=[YLJ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yku5:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "encode_receipt"))=Some(Yh guestFn_encode_receipt).
Proof. vm_compute;reflexivity. Qed.
Lemma Yku6:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "merge_tx_into_block"))=Some merge_program.
Proof. vm_compute;reflexivity. Qed.
Lemma Yku7:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "update_builder_from_tx"))=Some YcTE.
Proof. vm_compute;reflexivity. Qed.
Lemma Yku8:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "process_transaction"))=Some Yaf.
Proof. vm_compute;reflexivity. Qed.
  Section Local.
Context {F:Type} (root:prog 64) (start:state 64 F) (q:prog 64) (z:state 64 F) (At:reached root start q z).
Lemma Yku9 p n:YbY root start p n ->YbY q z p n.
Proof. intros B s r t k R;exact(B s r t k(reached_trans _ _ _ _ _ _ At R)). Qed.
Lemma YkuA a:Ya0 root start a ->Ya0 q z a.
Proof. intros G ps p sh D;exact(Yku9 p(snd a) (G ps p sh D)). Qed.
Lemma YkuB C p b:Ybv C root start p b ->Ybv C q z p b.
Proof. intros B s R;exact(B s(reached_trans _ _ _ _ _ _ At R)). Qed.
Lemma YkuC C rate:Ycq C root start rate ->Ycq C q z rate.
Proof. intros E f ps body rt n D Q;exact(YkuB C body n(E f ps body rt n D Q)). Qed.
Lemma YkuD l:Yksc root start l ->Yksc q z l.
Proof. intro L;refine(List.Forall_impl _ _ L);intros a P p Mk;exact(Yku9 p(snd a) (P p Mk)). Qed.
End Local.
Lemma YkuE {F} (start:state 64 F)m loop n:panSem.code start=Yi ->YeM m QG.entry_call=[loop] ->YbY QG.entry_call start loop n ->forall p,m p=true ->YbY QG.entry_call start p n.
Proof.
intros C Only B p Mk s r t k R;pose proof(Yc3 _ _ _ _ _ C R Mk)as In;rewrite Only in In;destruct In as[<-|[]];exact(B s r t k R).
Qed.
Lemma put_given {F} root(start:state 64 F)f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->YbY root start p n ->Ya0 root start(f,n).
Proof. intros D B ps q sh E;cbn[fst snd]in*;rewrite E in D;injection D as ->;exact B. Qed.
Lemma YkuF {F} C root(start:state 64 F)l f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->Ybv C root start p n ->Ycq C root start(Ybp l) ->Ycq C root start(Ybp((f,n)::l)).
Proof. intros D B E;refine(YzH C root start l f n E _);intros ps q rt H;rewrite H in D;injection D as ->;exact B. Qed.
Lemma YkuG {F} C root(start:state 64 F):Ycq C root start(Ybp[]).
Proof. intros f ps body rt n _ Q;discriminate Q. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yi3 YrP message_rows row_table row_price YIC YeM tx_loops copy_price warm_price slots_price Yktw Yktx.
Theorem tx_loops_ok:row_counts start ->YkrE start Yktr ->List.Forall(Ya0 QG.entry_call start)YrP ->Yksc QG.entry_call start tx_loops.
Proof.
intros Counts Dels G;pose proof(YAO QG.entry_call start YrP G)as E.
destruct Yku3 as(R1&R2&R3&R4&R5);destruct Yku4 as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:Yksc QG.entry_call start Yktu).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(YkuE start _ _ _(proj1 M)S1(Ydy _ _ _ _(Ykqe _))). }
assert(Empty:Yksc QG.entry_call start[])by apply List.Forall_nil.
pose proof(YS7 QG.entry_call start Yktu _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YS7 QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S3(copy_loop_work start M Counts _ B1))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S1(Ydy _ _ _ _(Ykqe _)))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S6(YkrD start M _ B4))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S4(warm_loop_work start M Counts _ B2))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S5(slots_loop_work start M Counts _ B3))|].
apply List.Forall_cons;[exact(YkuE start _ _ _(proj1 M)S2(Ydy _ _ _ _(log_loop_work _)))|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(YkuE start _ _ _(proj1 M)S7(YkrF start M Yktr _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End QdPQ.
Module QdPR.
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
Import Qau Qa8 QaP QaM QJ Qab QQ Qxb Qiz.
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
Import Qtu Qms QzX Qaw QNr QL1 QSO QuD.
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
Import QG QN Qai QQ QaM QcO QJ Qab Qaw Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QQ QG QN QJ QaT Qau Qas Qab ProtectedGlobal Qaw QT QaM Qar QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qgy Qhf Qfw QWD Qci QiP QcGA Qr0 QaR.
Import QaX Q4l QVe Qb11 QcK QcL Qdk QcE Qb7 Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QG8 QcM QfH QdOm QdPD Qkw QkI Qgf QdL4 QdPE QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPQ Qci Qar QcE.
  Definition YvI:prog 64:=Yh guestFn_process_unchecked_system_transaction.
  Definition YkuH:N:=6*10^28.
Definition YkuI:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvI sys ->Ybv heap_rate YvI sys YcTE YkuH).
Definition YkuJ:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YvI sys ->YbY YvI sys merge_program Y34).
Definition system_list:list(mlstring*N):=((strlit "merge_tx_into_block",Y34)::YrP).
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",YkuH)::message_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yi3 system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yi3 system_list)system_rows YvI with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+heap_rate*2952790018.
Lemma system_rows_are:row_table[] (Yi3 system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YYm(row_price[] (Yi3 system_list)system_rows YvI)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+heap_rate*2952790018=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yi3 YrP message_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(Ya0 QG.entry_call start)YrP ->Ycq heap_rate QG.entry_call start(Ybp message_rows) -> (forall sys,reached QG.entry_call start YvI sys ->YbY YvI sys merge_program Y34) -> (forall sys,reached QG.entry_call start YvI sys ->Ybv heap_rate YvI sys YcTE YkuH) ->Ybv heap_rate QG.entry_call start YvI system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(Ya0 YvI x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Yku6(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YkuA _ _ _ _ Rx a). }
pose proof(YAO YvI x system_list Gl)as E.
assert(Seed:Ycq heap_rate YvI x(Ybp system_seed))by exact(YkuF _ _ _ _ _ _ _ Yku7(Builder x Rx) (YkuC _ _ _ _ Rx _ _ Rows)).
pose proof(Ykse heap_rate YvI x[] (Yi3 system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Yksd heap_rate YvI x[] (Yi3 system_list)system_rows YvI system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjy YDS YDp ->YI3 ->YkuJ ->YkuI ->Yx9 heap_rate YvI system_flat.
Proof.
intros G Bl M B;refine(Ybk _ _ _(Yad _ _(Yksw G Bl)(Yad _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
  Definition system_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)q=>bool_decide(f=strlit "state_fresh_tx")&&match q with DecCall v _ _ _(DecCall w _ _ _ _)=>bool_decide(v=strlit "code")&&bool_decide(w=strlit "te")|_=>false end|_=>false end.
Theorem YkuK {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YvI u ->has_heap u.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yli system_mark start u YvI 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
Theorem system_phase:Yjy YDS YDp ->YI3 ->YkuJ ->YkuI ->phase_ok SystemCall system_price.
Proof.
intros G Bl Mg Bd;refine(Ybk _ _ _(Yad _ _(Yad _ _ Ygd Ycw)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold YeT in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yac _ _ _ D)as B.
destruct(Yf6(set_clock k s0)M B(Yf7 _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkVO _ _ _ _ _ Sys u r z j At Mu(YkuK _ u M B U P At)E Nt W)as Le.
rewrite<-system_price_is;pose proof(N.mul_le_mono_l _ _ heap_rate(room_cap u));lia.
Qed.
End QdPR.
Module QdPS.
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
Import Qau Qa8 QaP QaM QJ Qab Qxb Qiz.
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
Import Qtu Qms QzX QL1 QSO QuD.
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
Import QN QaM QcO QJ Qab Qtu Q7K QIg QCd QuD Qfa.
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
Import Qbs QaP QdB QN QJ QaT Qau Qas Qab ProtectedGlobal QT QaM QEm QHm Qiz SiteTracker QbL QqP Qxb QlD QbY QQA QyC QSN Qj5 QTc Qb3W QcGQ Q5O QavN Qava Qa8 Qhx Qc7 Qhf Qfw QWD QiP Qr0 QaR.
Import QaX Q4l QVe Qb11.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOj QdOk QdOi QdOn QG8 QcM QdPD Qkw Qgf QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPQ QdPR QdJh QdJj.
  Definition YkuL(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition requests_checked:N:=Eval vm_compute in YkuL(YkZN system_flat).
Definition requests_tail:N:=Eval vm_compute in YkuL(YkZM requests_checked).
Definition requests_price:N:=Eval vm_compute in 200+receipt_extra+requests_tail+heap_rate*2952790018.
Lemma YkuM:YYm(YkZN system_flat)requests_checked=true/\YYm(YkZM requests_checked)requests_tail=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Lemma requests_price_is:200+receipt_extra+requests_tail+heap_rate*2952790018=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjy YDS YDp ->YI3 ->YkuJ ->YkuI ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(YkZO heap_rate system_flat requests_checked requests_tail(system_paid G Bl M B) (some_value _ _(proj1 YkuM)) (some_value _ _(proj2 YkuM))).
Qed.
End QdPS.
Module QdPT.
Import Qdk Qgf QjG.
Import NArith.
Open Scope N_scope.
  Theorem YkuN:YK7 today.
Proof. exact(YkLC Ycw). Qed.
End QdPT.
Module QdPU.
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
Import Qe7 QU QT QN QbR QQ QaO QaA QdL QaZ QdKN QdO QdKP QJ Qac QaM QaHr Qa05.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition at_dec key(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=key) |_=>false end.
Definition YkuO:=site[nested;nested;nested;left_seq]merkle.
Definition YkuP:=site[nested;nested;nested;right_seq]merkle.
Definition YkuQ:=site[nested;nested]YkuP.
Definition YkuR:=site[nested;nested;nested;right_seq;nested;nested;nested;right_seq;right_seq;nested]merkle.
Definition var_ key:exp 64:=Var Local(strlit key).
Definition YkuS:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1)) (var_ "dn").
Example merkle_shape:merkle=DecCall(strlit "dl")One(strlit "ceil_log2") [var_ "limit"] (DecCall(strlit "dn")One(strlit "ceil_log2") [var_ "n"] (DecCall(strlit "target")One(strlit "max") [var_ "dl";var_ "dn"] (Seq YkuO YkuP))) /\ YkuP=DecCall(strlit "mark")One(strlit "heap_mark") [] (Dec(strlit "size")One YkuS YkuQ) /\ prefix_target(at_dec cur) [strlit "size"]YkuQ=Some(Dec cur One(var_ "size")YkuR) /\ YkuR=Seq Ya3Q(match YkuR with Seq _ q=>q|_=>panLang.Skip end).
Proof. repeat split;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma log_decl:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition full:N:=2^30.
Lemma YkuT d:full<=2^d ->(d=0 \/2^(d-1)<full) ->d=30.
Proof.
unfold full;intros A[->|B];[change(2^0)with 1 in A;change(2^30)with 1073741824 in A;lia|].
apply N.pow_le_mono_r_iff in A;[|lia]. apply N.pow_lt_mono_r_iff in B;lia.
Qed.
Theorem YkuU {F} (s:state 64 F):mapped s ->Ya s(strlit "n") (n2w full) ->Ya3g s merkle.
Proof.
destruct merkle_shape as(Sh&Sh1&Pre&Rows);intros M N v t E;rewrite Sh in E.
destruct(Yzj _ _ _ _ _ _ s s t v(reached_root _ _)E)as(vs&b&ls&rt&val&z&last&_&_&_&R1&_&E1);clear E.
pose proof(YI _ _ _ _ R1 M)as M1.
pose proof(YkdI(strlit "n") (strlit "dl")val z s _ ltac:(vm_compute;reflexivity)N)as N1.
set(s1:=set_var _ val _)in*;assert(Ms1:mapped s1)by exact M1;clearbody s1;clear M1 R1 M N s.
destruct(Yzj _ _ _ _ _ _ s1 s1 last v(reached_root _ _)E1)as(vs2&b2&ls2&rt2&val2&z2&last2&A2&L2&_&R2&_&E2);clear E1.
cbn[extra.OPT_MMAP var_ eval]in A2;rewrite N1 in A2;injection A2 as<-;rewrite(proj1 Ms1)in L2.
destruct(YkdL _ _ _ _ _ _ _ _ 0%nat(strlit "n")One(n2w full)log_decl L2 eq_refl eq_refl)as(-> &Ln).
destruct(Yc4v(set_locals ls2(dec_clock s1))z2 full val2 ltac:(vm_compute;discriminate)Ln R2)as(d& -> &_&Up&Low).
pose proof(YkuT d Up Low);subst d.
pose proof(YI _ _ _ _ R2 Ms1)as M2.
pose proof(YkdI(strlit "n") (strlit "dn") (ValWord(n2w 30))z2 s1 _ ltac:(vm_compute;reflexivity)N1)as N2.
set(s2:=set_var _ _(set_locals _ z2))in*;assert(D2:Ya s2(strlit "dn") (n2w 30))by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ms2:mapped s2)by exact M2;clearbody s2;clear M2 R2 L2 Ln Ms1 N1 Up Low.
destruct(Yzj _ _ _ _ _ _ s2 s2 last2 v(reached_root _ _)E2)as(vs3&b3&ls3&rt3&val3&z3&last3&_&_&_&R3&_&E3);clear E2.
pose proof(YI _ _ _ _ R3 Ms2)as M3.
pose proof(YkdI(strlit "n") (strlit "target")val3 z3 s2 _ ltac:(vm_compute;reflexivity)N2)as N3.
pose proof(YkdI(strlit "dn") (strlit "target")val3 z3 s2 _ ltac:(vm_compute;reflexivity)D2)as D3.
set(s3:=set_var _ val3 _)in*;assert(Ms3:mapped s3)by exact M3;clearbody s3;clear M3 R3 Ms2 N2 D2.
assert(Zero:evaluate(YkuO,s3)=(None,s3)).
{ match eval hnf in YkuO with If ?g ?l ?r=>change YkuO with(If g l r)end.
rewrite evaluate_eqn;cbn[evaluate_body];cbn[eval];rewrite N3.
change(word_cmp Equal(n2w full:word 64) (n2w 0))with false;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota.
rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate,Zero,Sh1 in E3.
destruct(Yzj _ _ _ _ _ _ s3 s3 last3 v(reached_root _ _)E3)as(vs4&b4&ls4&rt4&val4&z4&last4&_&_&_&R4&_&E4);clear E3.
pose proof(YI _ _ _ _ R4 Ms3)as M4.
pose proof(YkdI(strlit "dn") (strlit "mark")val4 z4 s3 _ ltac:(vm_compute;reflexivity)D3)as D4.
set(s4:=set_var _ val4 _)in*;assert(Ms4:mapped s4)by exact M4;clearbody s4;clear M4 R4 Ms3 N3 D3 Zero.
destruct(YC9 _ _ _ _ _ s4 s4 last4 v(reached_root _ _)E4)as(sz&last5&V&_&_&E5);clear E4.
assert(Sz:exists w,sz=ValWord w/\w2n w=full).
{ unfold YkuS,var_ in V;cbn[eval]in V;rewrite D4 in V;eexists;split;[symmetry;injection V as H;exact H|vm_compute;reflexivity]. }
destruct Sz as(w& -> &Wide).
assert(S5:Ya(set_var(strlit "size") (ValWord w)s4) (strlit "size")w)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(s5:=set_var _ _ s4)in*;assert(Ms5:mapped s5)by exact Ms4;clearbody s5.
destruct(checked_prefix _ _ _ _ Pre YkuQ s5 s5 last5 v(reached_root _ _)E5)as(u&last6&Path&Slots&E6).
pose proof(path_mapped _ _ _ _ Ms5 Path)as Mu.
destruct(YC9 _ _ _ _ _ u u last6 v(reached_root _ _)E6)as(c&last7&Vc&_&_&E7).
unfold var_ in Vc;cbn[eval]in Vc;rewrite(Slots _(or_introl eq_refl)),S5 in Vc;injection Vc as<-.
rewrite Rows in E7;destruct(YdA Ya3Q _ _ _ _(fun a b w' X=>YfF Ya3Q ltac:(vm_compute;reflexivity)a b _ X)E7)as(e&Loop&_).
refine(Ykdr(set_var cur(ValWord w)u)_ w Mu _ _ _ Loop);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|rewrite Wide;vm_compute;reflexivity|rewrite Wide;vm_compute;reflexivity].
Qed.
  Definition offset m:=(4^m-1)/3.
Definition tree_state {F} m(s:state 64 F):Prop:=Ya s szname(n2w(4^m)) /\Ya s off(n2w(offset m)) /\Ya s kname(n2w m).
Definition nkey:=strlit "n".
Lemma sixteen m:m<=15 ->List.In m[0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15].
Proof. intro H;cbn[List.In];lia. Qed.
Lemma YkuV m:m<=15 ->4^m<=full/\(m<15 ->4^m<full) /\offset m+4^m=offset(m+1) /\offset(m+1)<2^63/\4^m*4=4^(m+1) /\4^15=full.
Proof. intro H;apply sixteen in H;cbn[List.In]in H;repeat(destruct H as[<-|H];[repeat split;vm_compute;reflexivity||discriminate|]);contradiction H. Qed.
Lemma YkuW {F} (s t:state 64 F)k key v w:locals t=locals s|+ (k,v) ->k<>key ->Ya s key w ->Ya t key w.
Proof. intros E D W;unfold Ya;rewrite E,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact W]. Qed.
Lemma YkuX {F} (s t:state 64 F)k w:locals t=locals s|+ (k,ValWord w) ->Ya t k w.
Proof. intros E;unfold Ya;rewrite E,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YkuY {F} m(s t:state 64 F):m<=15 ->tree_state m s ->evaluate(bump,s)=(None,t) ->tree_state(m+1)t.
Proof.
intros Le(Z&O&K)E;destruct(YkuV m Le)as(_&_&Off&_&Four&_).
change bump with(Seq(Assign Local off(Op Add[Var Local off;Var Local szname])) (Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname) (Const(n2w 2)))) (Assign Local kname(increment kname(n2w 1)))))in E.
destruct(Ya2 _ _ _ _ E)as(u&A&E2);destruct(Ya2 _ _ _ _ E2)as(v&B&C);clear E E2.
destruct(Ya3s _ _ _ _ A)as(a&A1&A2);destruct(Ya3s _ _ _ _ B)as(b&B1&B2);destruct(Ya3s _ _ _ _ C)as(c&C1&C2);clear A B C.
assert(a=ValWord(n2w(offset(m+1))))as ->.
{ cbn[eval extra.OPT_MMAP]in A1;rewrite O,Z in A1;change(Some(ValWord(n2w(offset m)+(n2w(4^m)+n2w 0))%w)=Some a)in A1;rewrite(proj1 WORD_ADD_0),word_add_n2w,Off in A1;congruence. }
assert(Zu:Ya u szname(n2w(4^m)))by exact(YkuW s u off szname _ _ A2 ltac:(discriminate)Z).
assert(b=ValWord(n2w(4^(m+1))))as ->.
{ cbn[eval]in B1;rewrite Zu in B1;change(Some(ValWord(word_lsl(n2w(4^m))2))=Some b)in B1;unfold word_lsl in B1.
rewrite w2n_n2w,N.mod_small in B1 by(destruct(YkuV m Le)as(Top&_);change(dimword 64)with 18446744073709551616;unfold full in Top;change(2^30)with 1073741824 in Top;lia).
change(2^2)with 4 in B1;rewrite Four in B1;change(dimindex 64-1<?2)with false in B1;cbv iota in B1;congruence. }
assert(Kv:Ya v kname(n2w m))by exact(YkuW u v szname kname _ _ B2 ltac:(discriminate) (YkuW s u off kname _ _ A2 ltac:(discriminate)K)).
rewrite(Ybg _ _ _ _ Kv),word_add_n2w in C1;injection C1 as<-.
split;[|split].
- exact(YkuW v t kname szname _ _ C2 ltac:(discriminate) (YkuX u v _ _ B2)).
- exact(YkuW v t kname off _ _ C2 ltac:(discriminate) (YkuW u v szname off _ _ B2 ltac:(discriminate) (YkuX s u _ _ A2))).
- exact(YkuX v t _ _ C2).
Qed.
Lemma YkuZ {F} (s t:state 64 F)z c:Ya s szname z ->Ya s cnt c ->evaluate(count_guard,s)=(None,t) -> (forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\Ya t cnt(if w2n z<?w2n c then z else c).
Proof.
intros Z C E;split;[destruct(Ya3u _ _ E)as(x&_&K&_);exact K|].
change count_guard with(@If 64(Cmp Lower(Var Local szname) (Var Local cnt)) (Assign Local cnt(Var Local szname))panLang.Skip)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Z,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n z) (w2n c)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(Ya3s _ _ _ _ E)as(v&V&L);cbn[eval]in V;rewrite Z in V;injection V as<-;exact(YkuX _ _ _ _ L).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;cbv iota in E;rewrite evaluate_eqn in E;injection E as<-;exact C.
Qed.
Lemma Ykua {F} (s t:state 64 F):mapped s ->Ya s cnt(n2w full) ->evaluate(subtree,s)<>(None,t).
Proof.
intros M C E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&v&u&A&L&R&_);rewrite(proj1 M)in L.
destruct(YkdL _ _ _ _ _ _ _ _ 1%nat nkey One(n2w full)merkle_decl L eq_refl(YkdD s _ _ 1%nat(Var Local cnt)_ A eq_refl C))as(-> &N).
exact(YkuU(set_locals ls(dec_clock s))M N v u R).
Qed.
Lemma tree_step {F} m w(s t:state 64 F):mapped s ->m<=15 ->tree_state m s ->Ya s nkey w ->offset m<w2n w ->evaluate(YTQ,s)=(None,t) ->tree_state(m+1)t/\Ya t nkey w/\(m=15 ->w2n w<=offset 16).
Proof.
intros M Le(Z&O&K)N Guard E;destruct(YkuV m Le)as(Top&_&Off&Fit&_&Last).
split;[|split;[unfold Ya;rewrite(Ybf nkey YTQ ltac:(vm_compute;reflexivity)_ _ _ E Logic.I);exact N|]].
all:rewrite Ya3r,evaluate_eqn in E;cbn[evaluate_body]in E.
all:assert(Cv:eval s count_expr=Some(ValWord(w-n2w(offset m))%w))by(change count_expr with(Op asm.Sub[Var Local nkey;Var Local off]:exp 64);cbn[eval extra.OPT_MMAP];rewrite N,O;reflexivity).
all:rewrite Cv in E;destruct(bool_decide _)in E;[|discriminate E];set(entry:=set_locals(locals s|+_)s)in E.
all:destruct(evaluate(Seq count_guard(Seq subtree bump),entry))as[[r|]final]eqn:P;[discriminate E|injection E as<-].
all:destruct(Ya2 _ _ _ _ P)as(u&G&Q);destruct(Ya2 _ _ _ _ Q)as(v&A&B).
all:assert(Ze:Ya entry szname(n2w(4^m)))by exact(YkuW s entry cnt szname _ _ eq_refl ltac:(discriminate)Z).
all:destruct(YkuZ _ _ _ _ Ze(YkuX s entry _ _ eq_refl)G)as(Keep&Cu);destruct(YyI _ _ _ _ A)as(Lv&_).
- assert(Sv:tree_state m v).
{ unfold tree_state,Ya;rewrite Lv,!Keep by discriminate;unfold entry;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _);[discriminate|]);split;[exact Z|split;[exact O|exact K]]. }
destruct(YkuY m v final Le Sv B)as(Z' &O' &K').
unfold tree_state,Ya;cbn[locals set_locals];unfold res_var;destruct(FLOOKUP(locals s)cnt);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;repeat(destruct(decide _);[discriminate|]);split;[exact Z'|split;[exact O'|exact K']|exact Z'|split;[exact O'|exact K']].
- intros ->;rewrite Last in*.
assert(Lo:w2n(n2w(offset 15):word 64)=offset 15)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Fit;lia).
assert(Wf:w2n(n2w full:word 64)=full)by(vm_compute;reflexivity).
assert(Df:w2n(w-n2w(offset 15))%w=w2n w-offset 15)by(rewrite word_sub_w2n,Lo;[reflexivity|apply WORD_LS;rewrite Lo;lia]).
rewrite Wf,Df in Cu;destruct(N.ltb_spec full(w2n w-offset 15))as[Big|Small].
+exfalso;exact(Ykua u v(YI _ _ _ _ G M)Cu A).
+change(15+1)with 16 in Off;lia.
Qed.
Definition Ykub:=Ya3O|+ (strlit "merkleize",Yke1).
Lemma Ykuc {F}:@Ya3F F Ykub.
Proof. apply Ya3L;[exact Ya3P|exact Yke2]. Qed.
Definition Ykud:=1+Yke1.
Example chunk_price_checked:summarize Ykub YTQ=Some Ykud.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_word {F} m w(s:state 64 F):m<=16 ->tree_state m s ->Ya s nkey w ->eval s outer_guard=Some(ValWord(if offset m<?w2n w then n2w 1 else n2w 0)).
Proof.
intros Le(_&O&_)N;unfold outer_guard;cbn[eval];rewrite O;change(FLOOKUP(locals s)(strlit "n"))with(FLOOKUP(locals s)nkey);rewrite N;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w.
assert(Fit:offset m<2^63).
{ destruct(N.eq_dec m 16)as[->|D];[vm_compute;reflexivity|destruct(YkuV m ltac:(lia))as(_&_&Off&Top&_);lia]. }
change(2^63)with 9223372036854775808 in Fit;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Lemma Ykue {F} w i:forall m(s:state 64 F),m+N.of_nat i=16 ->mapped s ->tree_state m s ->Ya s nkey w ->(m=16 ->w2n w<=offset 16) ->clock s<=N.of_nat i*(1+Ykud)+clock(snd(evaluate(YNq,s))) /\ forall t,evaluate(YNq,s)=(None,t) ->exists k,k<=16/\Ya t kname(n2w k).
Proof.
change YNq with(While outer_guard YTQ);induction i as[|i IH];intros m s Sum M St N End.
2:rewrite Nat2N.inj_succ,N.mul_succ_l.
all:assert(Le:m<=16)by lia;pose proof(guard_word m w s Le St N)as G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,G;cbn[ValWord].
all:destruct(N.ltb_spec(offset m) (w2n w))as[More|Done].
- assert(Eq:m=16)by lia;specialize(End Eq);subst m;lia.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];split;[apply N.le_add_l|intros t[= <-];exists m;split;[exact Le|exact(proj2(proj2 St))]].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota;destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;split;[cbn[snd];rewrite Z;apply N.le_0_l|intros t H;discriminate H]|apply N.eqb_neq in Z].
pose proof(Ya3H Ykub Ykuc _ _ chunk_price_checked(dec_clock s)M)as B.
destruct(evaluate(YTQ,dec_clock s))as[[o|]u]eqn:E;cbn[snd clock dec_clock set_clock]in B.
+pose proof(YfF YTQ ltac:(vm_compute;reflexivity)_ _ _ E)as Flow.
destruct o;try contradiction Flow;(split;[cbn[snd];lia|intros t H;discriminate H]).
+destruct(tree_step m w(dec_clock s)u M ltac:(lia)St N More E)as(St' &N' &Last).
destruct(IH(m+1)u ltac:(lia) (YI _ _ _ _ E M)St' N' ltac:(intro H;apply Last;lia))as(Cost&Fin);split;[lia|exact Fin].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbn[snd];split;[apply N.le_add_l|intros t[= <-];exists m;split;[exact Le|exact(proj2(proj2 St))]].
Qed.
End QdPU.
Module QdPV.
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
Import Qe7 QU QT QN QaY QbR QQ QaO QdL QaZ QdKN QJ QaM Qa06 QdPU.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition clear_call:prog 64:=match Ya4B with Seq c _=>c|_=>panLang.Skip end.
Definition finish_rest:prog 64:=match Ya4B with Seq _(Seq _ r)=>r|_=>panLang.Skip end.
Definition Ykuf:=site[nested;nested;nested]progressive.
Example progressive_shape:Ya4B=Seq clear_call(Seq Ya4D finish_rest) /\ Ykuf=Dec kname One(Const(n2w 0)) (Dec off One(Const(n2w 0)) (Dec szname One(Const(n2w 1)) (Seq YNq Ya4B))).
Proof. split;reflexivity. Qed.
Definition clear_price:=match summarize Ykub clear_call with Some n=>n|None=>0 end.
Definition rest_price:=match summarize Ykub finish_rest with Some n=>n|None=>0 end.
Example Ykd7:summarize Ykub clear_call=Some clear_price/\summarize Ykub finish_rest=Some rest_price.
Proof. split;vm_compute;reflexivity. Qed.
Lemma finish_known {F} (s:state 64 F)k:mapped s ->Ya s kname(n2w k) ->k<=16 ->clock s<=clear_price+(32+rest_price)+clock(snd(evaluate(Ya4B,s))).
Proof.
intros M K Le;rewrite(proj1 progressive_shape);apply YSf.
- exact(Ya3H Ykub Ykuc _ _(proj1 Ykd7)s M).
- intros t E;pose proof(YI _ _ _ _ E M)as Mt;apply YSf.
+assert(Kt:Ya t kname(n2w k))by(unfold Ya;rewrite(Ybf kname clear_call ltac:(vm_compute;reflexivity)_ _ _ E Logic.I);exact K).
pose proof(Ya4H t _(proj1 Mt)Kt)as B;rewrite w2n_n2w,N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros u G;exact(Ya3H Ykub Ykuc _ _(proj2 Ykd7)u(YI _ _ _ _ G Mt)).
Qed.
Definition tree_price:=16*(1+Ykud)+(clear_price+(32+rest_price)).
Theorem Ykug {F}:@YD4 F Ykuf tree_price.
Proof.
intros s M;rewrite(proj2 progressive_shape).
apply Ya19 with(w:=n2w 0);[reflexivity|];apply Ya19 with(w:=n2w 0);[reflexivity|];apply Ya19 with(w:=n2w 1);[reflexivity|].
cbv zeta;set(u:=set_locals _(set_locals _(set_locals _ s)));assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u;destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ destruct(Ykue w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))as(Cost&Fin);apply YSf;[exact Cost|].
intros t E;destruct(Fin t E)as(k&Le&K);exact(finish_known t k(YI _ _ _ _ E Mu)K Le). }
all:change YNq with(While outer_guard YTQ);assert(G:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(While _ _));cbn[evaluate_body];rewrite G;cbn[snd];apply N.le_add_l.
Qed.
Definition Ykuh:=match surround_price Ykub[nested;nested;nested]progressive tree_price with Some n=>n|None=>0 end.
Example progressive_capped_checked:surround_price Ykub[nested;nested;nested]progressive tree_price=Some Ykuh.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykui {F}:@Ya35 F(strlit "merkleize_progressive")Ykuh.
Proof.
eapply Ya36;[exact progressive_decl|].
exact(Ya3Z Ykub[nested;nested;nested]progressive _ _ Ykuc Ykug progressive_capped_checked).
Qed.
Definition Ykuj:=Ykub|+ (strlit "merkleize_progressive",Ykuh).
Lemma Ykuk {F}:@Ya3F F Ykuj.
Proof. apply Ya3L;[exact Ykuc|exact Ykui]. Qed.
End QdPV.
Module QdPW.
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
Import Qe7 QU QT QN QaY QbR QQ QfA QaO QdL QdKN QdKO QdKP QJ QaM QdPV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition Ykul:=Ya20(Ya20(Ya20 Ykuj guestAst)guestAst)guestAst.
Lemma Ykum {F}:@Ya3F F Ykul.
Proof. apply Ya3J,Ya3J,Ya3J,Ykuk. Qed.
Definition price_in(m:YoJ) (f:mlstring):N:=match FLOOKUP m f with Some n=>n|None=>0 end.
Definition Ykun f:=Yj3 32*(1+(1+price_in Ykul f)).
Local Transparent Yi guestAst.
Definition Ykuo:=List.map strlit["htr_pbytes";"htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition Ykup(m:YoJ):=List.forallb(fun f=>match FLOOKUP m f with Some _=>true|None=>false end)Ykuo.
Example list_functions_priced:Ykup Ykul=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykuq:List.In(strlit "htr_pbytes",2%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykur:List.In(strlit "htr_withdrawal",1%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykus:List.In(strlit "htr_deposit",1%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykut:List.In(strlit "htr_wdreq",1%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykuu:List.In(strlit "htr_cons",1%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykuv:List.In(strlit "htr_bdep",1%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Lemma Ykuw:List.In(strlit "htr_bexit",1%nat)YUf. Proof. apply Ykdh;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque Ykul.
Lemma Ykux {F} f:List.In f Ykuo ->@Ya35 F f(price_in Ykul f).
Proof.
intro In;pose proof(proj1(List.forallb_forall _ _)list_functions_priced f In)as P;cbv beta in P.
apply Ykum;unfold price_in;destruct(FLOOKUP Ykul f);[reflexivity|discriminate P].
Qed.
Lemma Ykuy {F} f args i:List.In f Ykuo ->@YD4 F(counted_call f args i) (1+price_in Ykul f).
Proof.
intro In;rewrite<-(N.add_0_r(1+_));apply Ya38;[exact(Ya3A f args _(Ykux f In))|].
intros s _;exact(YFc(Assign Local i(increment i(n2w 1)))0 eq_refl s).
Qed.
Definition Ykuz:=strlit "roots".
Definition i_key:=strlit "i".
Lemma list_loop {F} g f args j:List.In f Ykuo ->List.In(f,j)YUf ->List.nth_error args j=Some(slot(Var Local Ykuz)i_key 32) -> @YD4 F(While g(counted_call f args i_key)) (Ykun f).
Proof.
intros Is In Arg;unfold Ykun;apply(Ykdb YUf g f args i_key Ykuz 32 j _ YkdS In Arg); [vm_compute;reflexivity|lia|exact(Ykuy f args i_key Is)].
Qed.
Lemma Ykv0(P:list edge ->N ->Prop)a x b y:P a x ->P b y ->forall q k,List.In(q,k) [(a,x);(b,y)] ->P q k.
Proof. intros A B q k[E|[E|[]]];injection E as<- <-;assumption. Qed.
Lemma listed f:List.existsb(fun g=>bool_decide(g=f))Ykuo=true ->List.In f Ykuo.
Proof. intro H;apply List.existsb_exists in H as(x&In&E);apply bool_decide_spec in E;subst;exact In. Qed.
Definition payload:=Yh guestFn_htr_payload.
Definition rights n:=List.repeat right_seq n.
Definition nests n:=List.repeat nested n.
Definition Ykv1:=(nests 3++rights 13++nests 5++[left_seq])%list.
Definition Ykv2:=(nests 3++rights 13++nests 5++rights 3++nests 2++rights 2++[left_seq])%list.
Definition Ykv3(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition Ykv4(p:prog 64):list(exp 64):=match p with While _(Seq(Call _ _ a)_)=>a|_=>[]end.
Lemma Ykv5:site Ykv1 payload=While(Ykv3(site Ykv1 payload)) (counted_call(strlit "htr_pbytes") (Ykv4(site Ykv1 payload))i_key) /\ List.nth_error(Ykv4(site Ykv1 payload))2=Some(slot(Var Local Ykuz)i_key 32) /\ site Ykv2 payload=While(Ykv3(site Ykv2 payload)) (counted_call(strlit "htr_withdrawal") (Ykv4(site Ykv2 payload))i_key) /\ List.nth_error(Ykv4(site Ykv2 payload))1=Some(slot(Var Local Ykuz)i_key 32).
Proof. repeat split;reflexivity. Qed.
Definition Ykv6:=[(Ykv1,Ykun(strlit "htr_pbytes"));(Ykv2,Ykun(strlit "htr_withdrawal"))].
Definition payload_price:=match Yir Ykul Ykv6 payload with Some n=>n|None=>0 end.
Example payload_price_checked:Yir Ykul Ykv6 payload=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykv7 {F}:@YD4 F payload payload_price.
Proof.
destruct Ykv5 as(L1&A1&L2&A2).
refine(Ykde Ykul Ykum payload Ykv6 _ _ payload_price_checked).
apply Ykv0.
- rewrite L1;exact(list_loop _ _ _ 2(listed(strlit "htr_pbytes")eq_refl)Ykuq A1).
- rewrite L2;exact(list_loop _ _ _ 1(listed(strlit "htr_withdrawal")eq_refl)Ykur A2).
Qed.
  Definition YFy:=strlit "kind".
Definition step_i:prog 64:=Assign Local i_key(increment i_key(n2w 1)).
Fixpoint dispatch args(fs:list(N*mlstring)):prog 64:=match fs with[]=>step_i|(c,f)::r=>Seq(If(Cmp Equal(Var Local YFy) (Const(n2w c))) (Call(Some(None,None))f args)panLang.Skip) (dispatch args r)end.
Definition differs(w:word 64) (x:N*mlstring):bool:=negb(bool_decide(w=n2w(fst x))).
Fixpoint pick(w:word 64) (fs:list(N*mlstring)):option mlstring:=match fs with[]=>None|(c,f)::r=>if bool_decide(w=n2w c)then if List.forallb(differs w)r then Some f else None else pick w r end.
Lemma kind_guard {F} (s:state 64 F)w c:Ya s YFy w ->eval s(Cmp Equal(Var Local YFy) (Const(n2w c)))=Some(ValWord(if bool_decide(w=n2w c)then n2w 1 else n2w 0)).
Proof. intro K;cbn[eval];rewrite K;reflexivity. Qed.
Lemma Ykv8 {F} (s:state 64 F)w c f args p:Ya s YFy w ->bool_decide(w=n2w c)=false ->evaluate(Seq(If(Cmp Equal(Var Local YFy) (Const(n2w c))) (Call(Some(None,None))f args)panLang.Skip)p,s)=evaluate(p,s).
Proof.
intros K D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
rewrite(kind_guard s w c K),D;cbn[ValWord];change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Lemma Ykv9 {F} args w fs:forall s:state 64 F,Ya s YFy w ->List.forallb(differs w)fs=true ->evaluate(dispatch args fs,s)=evaluate(step_i,s).
Proof.
induction fs as[|[c f]r IH];intros s K D;[reflexivity|];cbn[List.forallb]in D;apply andb_true_iff in D as(A&B);cbn[dispatch].
rewrite(Ykv8 s w c f args _ K);[exact(IH s K B)|apply negb_true_iff;exact A].
Qed.
Lemma YkvA {F} args w f fs:forall s:state 64 F,Ya s YFy w ->pick w fs=Some f ->evaluate(dispatch args fs,s)=evaluate(counted_call f args i_key,s).
Proof.
induction fs as[|[c g]r IH];intros s K P;[discriminate P|];cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:cbn[dispatch];rewrite(Ykv8 s w c g args _ K D);exact(IH s K P).
destruct(List.forallb(differs w)r)eqn:R;[|discriminate P];injection P as ->;unfold counted_call;cbn[dispatch].
rewrite !(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
rewrite(kind_guard s w c K),D;cbn[ValWord];change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E;[reflexivity|].
refine(Ykv9 args w r t _ R);unfold Ya;rewrite(Ybf YFy(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K.
Qed.
Definition YXn:=[(0,strlit "htr_deposit");(1,strlit "htr_wdreq");(2,strlit "htr_cons");(3,strlit "htr_bdep");(4,strlit "htr_bexit")].
Definition YkvB:=Yh guestFn_htr_request_list.
Definition request_loop:=site[nested;nested;nested;left_seq]YkvB.
Definition YUF:list(exp 64):=match request_loop with While _(Seq(If _(Call _ _ a)_)_)=>a|_=>[]end.
Lemma request_shape:request_loop=While(Ykv3 request_loop) (dispatch YUF YXn) /\ List.nth_error YUF 1=Some(slot(Var Local Ykuz)i_key 32).
Proof. split;reflexivity. Qed.
Lemma YkvC {F} w f:pick w YXn=Some f ->List.In f Ykuo ->List.In(f,1%nat)YUf ->forall s:state 64 F,mapped s ->Ya s YFy w ->clock s<=Ykun f+clock(snd(evaluate(request_loop,s))).
Proof.
intros P Is In s M K;destruct request_shape as(Sh&Arg);rewrite Sh;unfold Ykun.
apply(YkdX(Ykv3 request_loop)_(slot(Var Local Ykuz)i_key 32)32(1+price_in Ykul f) (fun u=>Ya u YFy w)ltac:(lia));try auto.
- intros a Ma Ka;rewrite(YkvA YUF w f _ a Ka P);exact(Ykuy f YUF i_key Is a Ma).
- intros a t Ma Ka E;rewrite(YkvA YUF w f _ a Ka P)in E.
refine(YkdZ YUf f YUF i_key(Var Local Ykuz)32 1(fun u=>Ya u YFy w)YkdS In Arg eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybf YFy(counted_call f YUF i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykda _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
  Fixpoint kept_path key(path:list edge) (p:prog 64):bool:=match path,p with|[],_=>true|nested::q,Dec k _ _ r=>negb(bool_decide(key=k))&&kept_path key q r|nested::q,DecCall k _ _ _ r=>negb(bool_decide(key=k))&&kept_path key q r|left_seq::q,Seq l _=>kept_path key q l|right_seq::q,Seq l r=>framed key l&&kept_path key q r|_,_=>false end%bool.
Lemma YkvD(a b:mlstring):bool_decide(a=b)=false ->a=b ->False.
Proof. intros D E;apply(proj2(bool_decide_spec _))in E;congruence. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem YkvE {F} m key w n:@Ya3F F m ->forall path p b, (forall s:state 64 F,mapped s ->Ya s key w ->clock s<=n+clock(snd(evaluate(site path p,s)))) ->surround_price m path p n=Some b ->kept_path key path p=true ->forall s:state 64 F,mapped s ->Ya s key w ->clock s<=b+clock(snd(evaluate(p,s))).
Proof.
intros S path;induction path as[|e path IH];intros p b Core P Kp s M K;[injection P as<-;exact(Core s M K)|].
destruct e,p;try discriminate P;cbn[surround_price]in P;cbn[kept_path]in Kp;cbn[site]in Core.
- apply andb_true_iff in Kp as(D&Kp);apply negb_true_iff in D;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[v|];[|cbn[snd];lia];destruct(bool_decide(_=shape_of v));[|cbn[snd];lia].
match goal with|-context[evaluate(p,?u)]=>pose proof(IH p b Core P Kp u M)as B;assert(Ku:Ya u key w)by(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[exfalso;exact(YkvD _ _ D(eq_sym Eq))|exact K])end.
specialize(B Ku);match goal with|-context[evaluate ?x]=>destruct(evaluate x)end;exact B.
- apply andb_true_iff in Kp as(D&Kp);apply negb_true_iff in D.
destruct(FLOOKUP m _)as[c|]eqn:L;[|discriminate P];destruct(surround_price m path p n)as[k|]eqn:Q;[|discriminate P];apply some_value in P;rewrite<-P;clear P.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]; [|cbn[snd];lia]. rewrite(proj1 M).
destruct(lookup_code _ _ _)as[[q[ls sh]]|]eqn:Lk; [|cbn[snd];lia].
destruct(clock s=? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z.
rewrite fix_clock_evaluate. pose proof(S _ _ L _ _ _ _ Lk(set_locals ls(dec_clock s))M)as Cal.
destruct(evaluate(q,_))as[[r|]t]eqn:E;cbn[snd clock set_locals dec_clock set_clock]in Cal.
2:cbn[snd];lia.
destruct r;try(cbn[clock snd set_locals empty_locals];lia).
destruct(_&&_)%bool; [|cbn[snd];lia].
match goal with|- context[evaluate(p,?u)] =>pose proof(IH p k Core Q Kp u(YI _ _ _ _ E M))as B;assert(Ku:Ya u key w)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[exfalso;exact(YkvD _ _ D(eq_sym Eq))|exact K]);specialize(B Ku);destruct(evaluate(p,u))end.
cbn[snd clock set_var set_locals]in*;lia.
- destruct(surround_price m path p1 n)as[k|]eqn:Q;[|discriminate P];destruct(summarize m p2)as[c|]eqn:A;[|discriminate P];apply some_value in P;rewrite<-P;clear P.
apply YSf;[exact(IH p1 k Core Q Kp s M K)|intros t E;exact(Ya3H m S _ _ A t(YI _ _ _ _ E M))].
- apply andb_true_iff in Kp as(D&Kp).
destruct(summarize m p1)as[c|]eqn:A;[|discriminate P];destruct(surround_price m path p2 n)as[k|]eqn:Q;[|discriminate P];apply some_value in P;rewrite<-P;clear P.
apply YSf;[exact(Ya3H m S _ _ A s M)|intros t E;apply(IH p2 k Core Q Kp t(YI _ _ _ _ E M))].
unfold Ya;rewrite(Ybf key p1 D _ _ _ E Logic.I);exact K.
Qed.
End QdPW.
Module QdPX.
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
Import Qe7 QU QT QN QbR QQ QdL QdKN QdKP QJ QaM QdPW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst Ykul.
  Definition YkvF f:=match surround_price Ykul[nested;nested;nested;left_seq]YkvB(Ykun f)with Some n=>n|None=>0 end.
Definition known(o:option N):bool:=match o with Some _=>true|None=>false end.
Definition YkvG(f:mlstring):bool:=known(surround_price Ykul[nested;nested;nested;left_seq]YkvB(Ykun f)).
Example kind_prices:List.forallb(fun x=>YkvG(snd x))YXn=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi guestAst.
Lemma YkvH:FLOOKUP Yi(strlit "htr_request_list")=Some([(YFy,One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(YkvB,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma YkvI c f:List.In(c,f)YXn ->surround_price Ykul[nested;nested;nested;left_seq]YkvB(Ykun f)=Some(YkvF f).
Proof.
intro In;pose proof(proj1(List.forallb_forall _ _)kind_prices(c,f)In)as P;cbn beta in P;change(snd(c,f))with f in P;unfold YkvG in P;unfold YkvF;revert P.
generalize(surround_price Ykul[nested;nested;nested;left_seq]YkvB(Ykun f));intros[n|]P;[reflexivity|discriminate P].
Qed.
Lemma YkvJ {F} c f:List.In(c,f)YXn ->pick(n2w c)YXn=Some f ->List.In f Ykuo ->List.In(f,1%nat)YUf ->forall s:state 64 F,mapped s ->Ya s YFy(n2w c) ->clock s<=YkvF f+clock(snd(evaluate(YkvB,s))).
Proof.
intros In P Is Touch;apply(YkvE Ykul YFy(n2w c) (Ykun f)Ykum[nested;nested;nested;left_seq]YkvB(YkvF f)); [exact(YkvC(n2w c)f P Is Touch)|exact(YkvI c f In)|vm_compute;reflexivity].
Qed.
Lemma YkvK {F} c args n:(forall s:state 64 F,mapped s ->Ya s YFy(n2w c) ->clock s<=n+clock(snd(evaluate(YkvB,s)))) -> @YD4 F(Call(Some(None,None)) (strlit "htr_request_list") (Const(n2w c)::args)) (1+n).
Proof.
intros B s M;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP(eval s) (Const(n2w c)::args))as[vs|]eqn:A;[|cbn[snd];lia]. rewrite(proj1 M).
destruct(lookup_code Yi _ vs)as[[p[ls sh]]|]eqn:L;[|cbn[snd];lia].
destruct(YkdL _ _ _ _ _ _ _ _ 0%nat YFy One(n2w c)YkvH L eq_refl(YkdD s _ _ 0%nat(Const(n2w c))_ A eq_refl eq_refl))as(-> &K).
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;cbn[snd];lia|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate;specialize(B(set_locals ls(dec_clock s))M K).
destruct(evaluate(YkvB,set_locals ls(dec_clock s)))as[[r|]t]eqn:E;cbn[snd clock set_locals dec_clock set_clock]in B;[|cbn[snd];lia].
destruct r;try(cbn[clock snd set_locals empty_locals];lia). destruct(negb _);cbn[clock snd set_locals];lia.
Qed.
Definition requests:=Yh guestFn_htr_requests.
Definition request_site n:=(nests 2++rights n++[left_seq])%list.
Definition YkvL(p:prog 64):list(exp 64):=match p with Call _ _(_::a)=>a|_=>[]end.
Definition YkvM c n:prog 64:=Call(Some(None,None)) (strlit "htr_request_list") (Const(n2w c)::YkvL(site(request_site n)requests)).
Lemma YkvN:site(request_site 0)requests=YkvM 0 0/\site(request_site 1)requests=YkvM 1 1/\site(request_site 2)requests=YkvM 2 2/\ site(request_site 3)requests=YkvM 3 3/\site(request_site 4)requests=YkvM 4 4.
Proof. repeat split;reflexivity. Qed.
Definition YkvO:=[(request_site 0,1+YkvF(strlit "htr_deposit"));(request_site 1,1+YkvF(strlit "htr_wdreq")); (request_site 2,1+YkvF(strlit "htr_cons"));(request_site 3,1+YkvF(strlit "htr_bdep"));(request_site 4,1+YkvF(strlit "htr_bexit"))].
Definition requests_price:=match Yir Ykul YkvO requests with Some n=>n|None=>0 end.
Example requests_price_checked:Yir Ykul YkvO requests=Some requests_price.
Proof. vm_compute;reflexivity. Qed.
Lemma YkvP(P:list edge ->N ->Prop)a b c d e v w x y z:P a v ->P b w ->P c x ->P d y ->P e z ->forall q k,List.In(q,k) [(a,v);(b,w);(c,x);(d,y);(e,z)] ->P q k.
Proof. intros A B C D E q k[H|[H|[H|[H|[H|[]]]]]];injection H as<- <-;assumption. Qed.
Theorem requests_cost {F}:@YD4 F requests requests_price.
Proof.
destruct YkvN as(C0&C1&C2&C3&C4).
refine(Ykde Ykul Ykum requests YkvO _ _ requests_price_checked);apply YkvP.
- rewrite C0;apply YkvK,(YkvJ 0(strlit "htr_deposit"));[cbn[YXn List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_deposit")eq_refl)|exact Ykus].
- rewrite C1;apply YkvK,(YkvJ 1(strlit "htr_wdreq"));[cbn[YXn List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_wdreq")eq_refl)|exact Ykut].
- rewrite C2;apply YkvK,(YkvJ 2(strlit "htr_cons"));[cbn[YXn List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_cons")eq_refl)|exact Ykuu].
- rewrite C3;apply YkvK,(YkvJ 3(strlit "htr_bdep"));[cbn[YXn List.In];auto|vm_compute;reflexivity|exact(listed(strlit "htr_bdep")eq_refl)|exact Ykuv].
- rewrite C4;apply YkvK,(YkvJ 4(strlit "htr_bexit"));[cbn[YXn List.In];auto 6|vm_compute;reflexivity|exact(listed(strlit "htr_bexit")eq_refl)|exact Ykuw].
Qed.
Definition request_map:=Ykul|+ (strlit "htr_payload",payload_price) |+ (strlit "htr_requests",requests_price).
Local Transparent Yi guestAst.
Lemma YkvQ:exists ps rt,FLOOKUP Yi(strlit "htr_payload")=Some(ps,(payload,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Lemma requests_decl:exists ps rt,FLOOKUP Yi(strlit "htr_requests")=Some(ps,(requests,rt)).
Proof. eexists _,_;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma request_map_sound {F}:@Ya3F F request_map.
Proof.
destruct YkvQ as(ps&rt&D);destruct requests_decl as(ps' &rt' &D').
apply Ya3L;[apply Ya3L;[exact Ykum|]|];eapply Ya36;[exact D|exact Ykv7|exact D'|exact requests_cost].
Qed.
Definition YkvR:=match summarize request_map(Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Example request_ticks_checked:summarize request_map(Yh guestFn_htr_new_payload_request)=Some YkvR.
Proof. vm_compute;reflexivity. Qed.
Example request_ticks_value:YkvR=4287738552893143003829.
Proof. vm_compute;reflexivity. Qed.
Theorem YkvS {F}:@YD4 F(Yh guestFn_htr_new_payload_request)YkvR.
Proof. exact(Ya3H request_map request_map_sound _ _ request_ticks_checked). Qed.
End QdPX.
Module QdPY.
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
Import Qe7 QT QN QQ QdL QdKN QJ QaM.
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
Import QT Qap QQ QN Qbt QbZ.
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
Import QgV Qap QN QT QQ QJ Qdd QbY QxZ Qqm Qi2 Qa4 QaH.
Import FrameIterationWork Qva Qa3 Qe4.
Import Qgf QeI QdPX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition YkvT:=Yne(Yh guestFn_htr_new_payload_request)4287738552893143003829.
Lemma YkvU {F}:@Yb7 F YE(Yh guestFn_htr_new_payload_request)YkvT.
Proof.
eapply(Yajd(strlit "htr_new_payload_request") [(strlit "si",One);(strlit "out",One)]_ One);[vm_compute;reflexivity|reflexivity|].
intros vs p ls sh L;apply Ya4R;refine(Ya36 _ _ _ _ _ _ _ _ _ _ _ L);[vm_compute;reflexivity|].
rewrite<-request_ticks_value;exact YkvS.
Qed.
Theorem YkvV:phase_ok Merkle YkvT.
Proof. intros input Gas out events E O ctxt s0 k res fin C D Run Outcome;exact(Ydy _ _ _ _ YkvU). Qed.
End QdPY.
