From Candidate Require Import ProofBatch0009 ProofBatch0000 ProofBatch0056 ProofBatch0045 ProofBatch0042 ProofBatch0018 ProofBatch0028 ProofBatch0024 ProofBatch0023 ProofBatch0014 ProofBatch0001 ProofBatch0027 ProofBatch0035 ProofBatch0026 ProofBatch0022 ProofBatch0054 ProofBatch0015 ProofBatch0005 ProofBatch0016 ProofBatch0066 ProofBatch0061 ProofBatch0003 ProofBatch0057 ProofBatch0040 ProofBatch0063 ProofBatch0078 ProofBatch0081 ProofBatch0043 ProofBatch0038 ProofBatch0030 ProofBatch0036 ProofBatch0004 ProofBatch0006 ProofBatch0007 ProofBatch0037 ProofBatch0012 ProofBatch0077 ProofBatch0090 ProofBatch0083 ProofBatch0059 ProofBatch0046 ProofBatch0082 ProofBatch0072 ProofBatch0088 ProofBatch0084 ProofBatch0089 ProofBatch0044 ProofBatch0080 ProofBatch0055 ProofBatch0062 ProofBatch0047 ProofBatch0064 ProofBatch0091 ProofBatch0058 ProofBatch0019 ProofBatch0013 ProofBatch0011 ProofBatch0067 ProofBatch0041 ProofBatch0008 ProofBatch0065 ProofBatch0053 ProofBatch0073 ProofBatch0033 ProofBatch0020 ProofBatch0025 ProofBatch0017 ProofBatch0021 ProofBatch0010 ProofBatch0029 ProofBatch0031 ProofBatch0032 ProofBatch0074 ProofBatch0092 ProofBatch0076 ProofBatch0071 ProofBatch0039 ProofBatch0052 ProofBatch0034 ProofBatch0068 ProofBatch0049 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0050 ProofBatch0060 ProofBatch0087 ProofBatch0086 ProofBatch0079 ProofBatch0085 ProofBatch0075 ProofBatch0116 ProofBatch0101 ProofBatch0117 ProofBatch0095 ProofBatch0106 ProofBatch0118 ProofBatch0102 ProofBatch0111 ProofBatch0093 ProofBatch0112 ProofBatch0098 ProofBatch0094 ProofBatch0099 ProofBatch0096 ProofBatch0100 ProofBatch0105 ProofBatch0097 ProofBatch0002.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith pan_globals pan_to_crep pan_to_word loop_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation SourceDeclarations SourceOrder SourceFacts BaselineCompiler MachineConfigCorrect MachineInterference BackendConfigFacts BaselineArtifactLayout.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Stdlib Require Relations ZArith List Ascii Lia Setoid NArith Bool FMapPositive.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof pan_simpProof pan_structsProof pan_to_crepProof pan_to_targetProof loop_to_wordProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.compiler.backend Require wordLang backend_common labLang lab_filter lab_to_target stack_to_lab stackLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_word wordConvs word_to_stack backend.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendSimplify FrontendStructs FrontendGlobals Target Complete Sections ConcreteCertificate CompilerConfig StackNames Frontend WordPipeline Stack RawCalls StackAllocation StackRemoval FrontendWords.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof lab_filterProof backendProof stack_allocProof stack_namesProof stack_rawcallProof word_gcFunctions stack_to_labProof word_simpProof data_to_word_gcProof.
From Galette.cakeml.semantics.proofs Require semanticsProps evaluateProps.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps targetSem targetProps labSem labProps stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From InitE.Target Require Configuration ReducedTypes RegisterNameFacts ReducedEncoderCases.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require comp_semantics state_rel gc.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.

Module Qan6.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QjD QoE Qcy QbK Qau Qeh QaQ Qbj Qa1.
Import Qp2 Qji Qa5 QbE QKR.
Import Qk7 QM3 QlO QMG Qpf Qcf QcL Qaw Qu9 Qmc Qc6 QAf QhJ QhL QdX Qbq QQ8 QbB QaJ.
Import QLP Qay QaH Qm3 QhH Qs9 Qag QeG Qav QKw.
Import Qv5 Qd1 Qbr Qbe Qcv QaN Qbv QiU.
Import Qabt.
Import QU.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko.
Import QLP.
Import QmT Q41 Qet QjD Qtz.

Import Qfc Qre Qcl QiH QEw QaB Qav.

Import Qox QiT QaC QGF.
Import QGO Qoq QdN Qeg QGs Qup Qr9 QaG.
Import Qkl.
Import QBE QoH QQl.
Import QHo Q1F.
Import Q1O.
Import QUB.

Import QZg QbZ Qji.
Import QaeM QVa.
Import QCr.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QaE Qiy QaQ Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QaF Qel Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qdi Qca Qa7.
Import QLO QAj Qp2.
Import Qia QpG Qb8 QsG Qbh QbS QhH Qeq QHv QJR.
Import Qgw Qk7 Qfq Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qaw.
Import QFV QNL.
Import QuE Q33 QyZ Qkc QKR Qbj QcY Qku Qxx Q4C QcL Qcc Qek QDH Q8Z QEv QA3 Qlg QSU Qdu QgS QiV QcB QdC QEA.
Import Qadk QjL Qq7 QDb Qjp.
Import QHL Q3D Qo3 QbK Qadl QacJ Qac7 QPL Qac8 Qadm.
Import QK7 Qyh Qsg Qjf.
Import Q0Q QMz QbQ.
Import QsD QaN.
Import QagO Qqr Qzy Q2q QTM.
Import QL9.
Import Qux.
Import QwP QaaB Q7b Qfm Qaeu.
Import Qeo Qai Qn1 QUc QBw.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qx5 QwD QzD Qp2 QdC Qji QA3 Qph Qfg Q2O Qahq Qahj QcY Qahk Qxd Qk7 Qku QagP Qi1 Qkq Qkx QnM QkF QtE QeP Qb2 QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QdH QbU Qaf QpM QMk QMC Qah Qce QUc QBw.
Import QaE Qag Q8x Qqr Qkf Qak Qa1 Qca Qek QaK Qdi Qjf Qgw Qb8 QaQ Qay QaH Qap Qeq Qaw Qbp.
Import QpU Qy9 Qfm.

Import Relations.
Import Qob QOG QbE Qy9 Qai QdC QaN Qc6 QsD Qbj Qa1 QU QaE QZ QbA QiV Qek Qbh Qaa Qab Q2q QY Qa5 Qcy QbK QpU QFm Qun QaQ.
Import QwP.
Import QDb QyZ QcY Qji QzD QxF QuE Qcc.
Import panSem.
Import QLr QbA QuE QxF QbS Qaw Qmc Qdd QdX Qpf Qap QZ QY Qbh QaF Qac.
Import QHv Qcf.
Import lemmas.
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.


Import Qow Qce.
Import QB2 Qjq QnT QbU QpY.
Import Qcz.

Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qbw Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE Qpp.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH Qai.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ QbQ.
Import QdA QTM QbE.
Import Qjf.
Import Qku QDb Qia.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QnM QG Qaw Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qbj Qa1 Qs4 QvX QY Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Import QcY Qgw.
Import QUc.
Import Qqu.
Import Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import Qjs Qd3 Qlt Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr Qjv Ql9.
Import QkR Qk0.

Import Qou QxI QnT Qjm.
Import Qwj Qwu Qf9.
Import Qbj.
Import Qw7 Qwa.
Import QxK QyF Qzx.



Import QiG Qr7 Qfb Qi3.
Import QAz Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU.


Import QVC.


Import QJp.
Import QJY.
Import QOd.
Import QdH.
Import QU5 QcR.
Import QA2 QaC QaF QaJ.
Import Qrq QJg QJo Qzz.
Import Qfi Qnr QdG.
Import Qae3 QZd.
Import Qyf.
Import Qdu.
Import Qca QAI.
Import Qok.



Import Qqu Q37 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QBq.
Import QOG Qga.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QTM QUc.

Import Qafi Qox Qo3.
Import Q9q Q9r.
Import QLs Q9x.
Import QQl QUY Que Qac3 QacE.

Import QcO QeX QsS.
Import Qagj QQt QeJ Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl QIS QlM.
Import QXb QZL QZY.
Import Qaf1 QPC.
Import Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.
Import QuP Qahs Qsg.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qy9 Qkf.
Import Qu2 Qajt.
Import Qu3 BBPc.
Import Qt7 Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import BBCopy Qqd.
Import QeP Qei QtW.

Import QOL Q69 Qd1.
Import Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni Qj8.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V Q9e Qaaz QaaA.
Import QaaQ Qcr.
Import Q44 Q79 Q43 QyI.



Import QIh Qep Qup Qoq Qh8 Qoc QaY QiR QLA QqQ Qv8.
Import Q68 Qqe.
Import Qe7 Qcz QBO Qo9.
Import QcU Qic QaR.
Import Q9Q Q6u QZe Qc5 Q4M Q8U QOC Qov QlO.
Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qia QMn Qis.
Import QRa QpG.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 QCz QDK Qow Qjq Qqk QwA Qm5 Qyl QBk QoZ Qcf Qoj QcJ Qet.
Import QoF Qcv QbP.
Import QRb Q1S QwM.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX QjK.

Import QbY QnW.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import QaA QbC Qb5 Qbn Qbf.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm.
Import QeL QOL.
Import Qbo.
Import QgR QjE.
Import Q4s.
Import Qjt QG7.



Import Qkr.
Import QdG Q9c Qn9 QG9.
Import Q7k Qzz QacY Qnr.
Import Qabd.

Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF QrQ Qrr QrL Ql1 CoreSites3 QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QP1 QadS.


Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT.
Import QacM QaeO QFK.
Import QbL Qabj Qabk QP2.
Import Qae6 Qacr.
Import Qch QaU.
Import QsD.
Import QOI.
Import QO5 QyG.

Import Qei Qfo QdF.

Import Qqj.



Import Q7L QRN Qbg QOE.
Import QIP Q4O Q5R Qae4 QabN QafA.
Import QafB.
Import Qaey QaeP Q1S.
Import Qxa QrO Qsd.
Import QQK Qadt.


Import QagI.
Import QbN QiT Qdi Qox QyE.

Import QM0 Qoc QIh.
Import QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qags.
Import QagY QOw QYE QpN.
Import Qcr QxC QLE Qvf Qro Qa0.
Import Q2P.
Import QaW.

Import QjC Qj5 QlF Qdc Qan QKR.
Import Qd1 Qabg Qbr Qc5.
Import Qajp Qs6 Qh8.
Import Qakb Qagf QaiM QtW.
Import QLA QagB.
Import Qld.


Import QyW QVD QdS.
Import Qgb QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QoZ Qd6 Qoj QcJ Qet.
Import QgW QAo Q9y QC3 QTh QKb Qcd Qar Qjo.
Import Qr1 QuB.
Import QIK QbQ.
Import QLN QcA QiB Qax Qjv Qf9 QcS Qbi.
Import QmL QS7 QYc QakW.
Import QGv QakX.
Import QcB.
Import Qai QFR QA3 Qji QdC Qaa QbE Qjy QoX Qep QmV Qup Qoq Qdy QbH QbG QlA QaZ QaN QCC QaE QEy.
Import Qah7 Qjm QJq QZz QfO Qu9 QjD QoE QjZ QMl QkD Qm3.
Import QzZ Qku.
Import QdX.
Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QbV QvX.
Import Qrd QwK Qca Qbp.
Import QH6 Qun Qa1 Qek QfD.
Import Qs4 QcZ.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel.
Import Qcc QHG.
Import QJ5 QAA QwQ QdW QeO QaK Qag.
Import Qs9 Qq1.
Import QaQ Qcl Qeh Qbl Qaf QG.
Import Qaj.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Qhz Qb1 QbF QbK Q15.
Import Q2X QRS Qmo.
Import Q3s Qaw.
Import QXZ Q3i QCq Qyr QZf QbA.
Import Q3C Q1j QXO QLw QSA QBm QxN QKd QaL QfB.
Import QqM Q1k Qjz.

Import QdN QO3 QQX.
Import Qma Qeg.
Import Qvk QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp QjL Qq7 Qeq.
Import QAB Qbj.
Import QnQ Qgw QpG.
Import QDF Qdd QuE QxF.
Import Q7Q QbD Qam.
Import Qcz.
Import QiR.
Import Qya QoJ QlI Qky Qc6 Qcy QcK.
Import Qp2 Qbq.
Import QdA QWo QXP QyZ Qia Qbh Qkc QbS Qpf Qcf Qb8.
Import QOf Qt7 Qau QBc.
Import QtF.
Import QdQ Qdr Qat QfX Qgn QaP.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.

Import QcW.
Import Q1E Q2y QiL.
Import Qad QabU Qae Qfi QkN QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qa7 QZ QmG QaX QaC QN QT QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Q9C.
Import Q9D.
Import Q3h QXo Q6O.
Import QhU.



Import QN4.
Import Qni Qjg.

Import Qma.
Import Qahd QQY QzD.
Import QQ4 Qjt QAC Q8F QGr Qgb QjE QoK.
Import QeN QiY.


Import QSr.
Import QdL.
Import QQt.

Import Qab4.
Import QiZ.
Import QakF Qahi QBl QbL Qiu QabM Qaje Q95 QgM QlG QBq Qkp.
Import QB3 QRW.
Import Qaco QsS.
Import Qamt Qaot.

Import QeL Qaim Qqs QZq.


Import QxX Qnv Qh1 Qkb Qxp Qer QhF Qom QhS.
Import QCD.
Import Qajf.


Import Qaou Qjn QanE.

Import QHj.
Import QaTK.
Import Q7J Qsg Q2A.

Import Qamn.
Import Qtz QQl.
Import QBE.
Import QBO QdE.
Import QaTM.
Import Qhq QaHw QsN QtF.
Import Qxl.
Import QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QHe QiG QhI QGC QaJ.
Import QdN Qafd.
Import Qm4 Ql3.
Import QWz QFK Qae0 Qb1 QiN.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QMG QWo QCC.

Import QLP Qn1 Qdd QlF QjC Qj5 QLN Qcl.
Import QaoB.
Import Qaos QML Qgg.

Import QmS.
Import QoL QiX QgB Qj4 Qq7 QaL Qa7 QbF QAB Qi6 QcK.

Import QeG QBe Qwn Qdr Qks QaX.

Import QPe.
Import Quv.

Import Qri Ql4 QvP QEy QxT MessageFields.


Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW Q61 Qr1.
Import QzG Qj3 Qkw.
Import QaE.

Import Qxo QTi QwF Qyr QTg QOA.
Import Qk5 QajH QMD QFV Q06 QDE QdX QdS.
Import QMF QajV Qahf QBL QeO QfF QhH Qel.
Import Qaaw QFU Qvk Qpf.
Import QsG Qp2 QbA.

Import QK1.
Import QR8 Qfq.
Import Qkv Qf7 Qt3 Qjz QjA QOF.
Import QbS.
Import QamK QaoC.
Import Qqp QKo QkT QlO.




Import QRJ Qj6 Qpp QtS Qaab QG2 Qln QjN.
Import Qafx QpV QagM Qn9 QaY.
Import QpG QbE.
Import QeX Qsl.
Import QajJ QTj QbZ Qxg.

Import Qatx QaaR QiU.
Import QjR Qbv QxF.
Import Qcy.
Import Q2N QcW Qdi Qpb Qcj QIK QTV.
Import Qku QXP QKc Qb8 QnQ.
Import Qzr Qia QDb QeJ Qjf.
Import QhE Qyh QRg.
Import QyZ Q96 Qgw Qakk.
Import QL4 QI4 Qor Qbj.
Import Qadj QZS QuN QaR QmP QGu.
Import Q1l QQB.
Import Qahp QQQ.
Import QoI QSC QBw QcL.
Import QoT QEB QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import Qxq.

Import Qep.
Import Qca QM0 Qox QiT Qh8 QaC.

Import QaV.
Import Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU Q1C QBN QafL Q4S QBM Qcc QBa.


Import QagX Qp1 Q4k QcE QbK Qbg.
Import Q3J.
Import Qet Qcf.
Import Qv6 Qar1 QPh QajO QahO Qay QaH QdG Qdn Qb6 QqD QPo.
Import QkZ Qbl.

Import QFp QBF.
Import QafY.

Import QatO Qj9 QoH QAZ QQu.
Import Qaof QTs QLv.
Import Qavc Qke QWA QahJ QUu.
Import QabB.
Import Qsb Q7p.
Import QdV QeQ.
Import QfJ Qf4 Qhg QiA Qzl.
Import Qds QfT QaF QpO Qpn Qc9 Qfu.
Import Qbs Qfw Qtc QkX.
Import QlY Qe2 QbT Qtl.
Import Qf0 Qir Qx0 Qdy.
Import QfL.
Import Qbd QWI QKr Qbe Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import QxQ.

Import Qsz Qcd.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qawl.
Import Qas.
Import QaA Qbf.
Import QcA Qdw QawK QfE QKX QdY QfS Qjx QfN QfW.

Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo Qvz Qe4 QdY.
Import QCS QbV Qpd QCe.
Import QBo QOY QPP QeE QbC Qb1.
Import QarE QbW QR4 Qe0.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka.
Import Qsz.




Import Qn5.
Import QlY.
Import Qfp Qhy.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs.

Import Qmy.
Import QM5.
Import Qjx Qdw Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QzA Qa6 Qwx QBs Qb4 Qxw Qf8.

Import QPB Q3A Q1N.
Import QVo QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import Qaz QW9.
Import QKg.

Import QNr.
Import Q5d Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach.
Import QAu.
Import Qk2 QOC Qov Qa9 QaA QaT QlZ Qar Qa4 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs.

Import Qcv QaP QaL QgV Qfw QdF Qc7.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7.
Import QBu Qc8 Qba Qdb.
Import Qdo Qats.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import Qbd Qzq Qse Qfk.
Import Qvc QCd Qc2 QbN QaB.
Import QGp Q3m Q16 QeY.
Import Qth.
Import QG QaxN.
Import QaM Qac.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.

Import Qa2 QdH QaQ Qag Qay QaH.
Import QbP Qww QaxP QdK QNg.
Import QfE Qf9 Qrv Qbt.
Import QbU.
Import QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qad QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QQt QMF QeJ QZq.
Import QsS QeX QnQ QCq QaR Qbo.
Import Qae QbL Qiu QBF.
Import Qd9 Qon.
Import QRW QhS Qxp QjM Qaa Qkp.

Import Qah Qaaw QFU Qav6 QE6 Qx9 Qdi.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP.
Import Qab1.




Import QQB.

Import QacH.
Import QadA QadQ QhS QNx Qacn.
Import Qaee QjI.
Import Qaes Qaef.
Import Q8K Qakh.
Import QlM Qjg Qh9 QjP.
Import QhF.
Import Qab3 QafP Q7I Qxl QBE QoH.
Import QamZ Qla Qhw QeT QaoY QapG Que QTS QHr QZ1 Q2B QLI Qga.
Import Qd9.
Import QoT Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QaiU.

Import QjW.
Import QpP.
Import QaiT QoI Q1l.
Import QjM.
Import Qasy Qpl QauY QauZ Qau0 QR0.

Import Qzr QcO.


Import QaiR QXO QxN.
Import Qhp.
Import Qavb Q3h Qxo QlZ.
Import QiG.
Import Qqq QIY.
Import QM6.
Import Qaf4 Qkr QaiS Q1k.

Import Qge Qie.



Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP.


Import Qmh Qr1.
Import Qaer QmS QlK.
Import QsS.
Import Qarc QatN.
Import Q6O.
Import QME.
Import Qfi QmE.
Import QgV QfZ QmG Qik.
Import Qk9 Qme QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.

Import QMs.
Import QHY QsO.

Import QwX QanN.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI.
Import QTN QwF.
Import QPv QOV QPI QPJ QxJ QJ0.
Import Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb QFL Qja.
Import QTo QTp QQ7.
Import QTG.
Import QT1 QTT.

Import QUQ QTH QUH.
Import QabY QVn.
Import QYV.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import Qauj QauR Qauk QasH.
Import Q2A QauE.
Import QsG Qgw Qp2.
Import QaxX QawN Q4t QpA QavI.

Import Qadj Qaw3.
Import QhE Qk5 Q6P QTx QCW.
Import QuN QbS QGu.
Import QsU Qvn Qdj Qih.
Import QLs QBl QUY Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr QX0 Qayp.
Import Qata.
Import QPf.




Import Q2J QawI QcL.

Import QLw QSA Qj7 Qko QaxR.

Import QaxY Q61 Qf7 QqM Q9s QOF Qjz.
Import QkG QR8.
Import Qt3 QeJ Qb8.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QfV Qfh QgL Qgu.





Import Qev Qd4.

Import QgO Qfs QgQ Qgo.
Import Qg2 Qg4 QgX Qg5 Qhc Qha.
Import Qhb QfP QeY.
Import Qg3 Qf5 QbR Qhv.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qe3 QeB Qeb.
Import Qfy.
Import QfS Qii.
Import QDX Qrx Qip.

Import Q4J QVu.
Import Q4b QW9 QUA Qwh.
Import QTw QRr Q5d Q4c Q5n Q5t Q5N.
Import Qpu QzR Qmj.
Import Qid Qn9 Qqs Qfb.
Import Qv6 Qj3 Qri QAe Qkw QkI.
Import Qsy QtN QAX QBi.
Import QAx Qqi QsY QCu QBP QAR.
Import QBJ QBD QD4.
Import Qzh QEV QFn Qma QFg.
Import QzG QFh.

Import QXl Qar3.
Import Qas9 Qasu QUB QasS Q8p.


Import Q71 Qaaf.


Import Qafe QacB.
Import Qahc.


Import QGP.
Import Q1s.
Import Q4j QajR.
Import Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.

Import Qqe Qaw4.
Import Qaw6.
Import QaaR QawP.
Import Qaxr Qaxs.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QaoL QauG.
Import Qayw.
Import QwI QjL.
Import Qku Qayx.
Import QawQ QHo.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import QEZ Qatl Qatb.

Import QVC.

Import QKh Qg6.
Import Qap0 QOm Qvr.
Import QgZ QB3.

Import QUS QayQ.

Import Qav5.
Import Qank Qm4 Q4u Qp1 Qke.
Import QGO QGs.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Import Qpb.
Import Qfq QyH.
Import QOR.
Import QPP.

Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S.
Import QNr QN1.
Import Qhk QKZ QZy QrT QeR QayL.
Import QaoA.
Import Qnr.
Import QPs Q0n.
Import QFC Qjf Qet QbQ Qia QpG.


Import QmM QzM Qjo.
Import QR4 QBo QOY.
Import QaEY.
Import QaO8 QBQ Qr3 Qac0.
Import QCH QBf QFG QaAh.
Import QF7 QaIJ QaF6 QaDo.




Import QZo QaUo.
Import Qd7.
Import QfO.
Import Qsb Qaxt QIX QaiY Qi7 QnA Qkb.
Import Qn3 QaZE QqB.
Import Qiq.

Import Qwj Qwa Qa3S QaYy Qa3T Qa5b QvJ Qa3U QaUl.
Import QbP QiZ Qwm QoM.
Import QkY Qs0 Qmq Q9K.
Import QjC.

Import QaZM.
Import QCx.

Import Qaq6.
Import QCS.
Import ReachReturning QWx.


Import Qtv.
Import QZh QsK QkW.
Import Qagg.
Import QgR.
Import Q8T QOL QeL.

Import QjN.
Import Qh1 QnL QO3 QTa.

Import QWY.
Import Qgk QuS.
Import QvX.
Import ReachKey QH1 QK6 QEI QCe QbV.
Import Qpq Qtg Qp3 Qty QeS.
Import QiB Qf9.
Import QvL QDr QpH.
Import Qzm Qagq.
Import Qww QajP Qas6 QDf.

Import Qa9i.
Import Qgb QwA.
Import Qvf QeN.
Import Qa9h QeK Qgx.
Import QQy.
Import QjR QkZ.


Import QuL Qb6.
Import Qamd QSV Qrq Qy8.


Import QAu Q9h.
Import QacW QV0 QyG.


Import QanJ QKi Qact Qau1 QiU QpV Qpd.
Import QbE Qa5 QAM Q5c Qer Qld.

Import QbaW Qbnh Qbni Qblu Qep QmV Qcz.

Import QZS Qnz.
Import Qbrm QuH Qawa QGB.



Import QvZ QaRT QaRa QvT BBCall QaLk QaV7 QapH Qbpn Qad5 QacG Qacm Qaam Q6W Qab2 Qbb9 QoE.


























Import QbgG.




Import QeZ Qde Qdv Qcg.
Import Qbk Qfz Qfj Qa0.
Import Qfa QfA QeA.
Import QcS Qef QdR Qda QcT.
Import Qdo.
Import QcF Qfl Qez Qe8 QfH QdB QfK.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qd5.
Import Qhh Qb0.
Import Qfd.



Import Q6o Q6c.


Import Qahb.




Import QdG Ql4.

Import QaeL Qabs Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD.
Import Qake.
Import Qit Qaff.
Import QcX Qcr QhH.





Import Q6T QuF QRY.
Import Qaf0 Qwf QbJ QeM.

Import Qyu Qwd.






Import Qaby QhV QpR.
Import QU9 Qarl QAg Qawj.

Import QfY QbbW Q2z.



Import QAY.
Import QaA3.
Import Qbo0 QbmZ QtZ Qbeg.
Import Qbo1 Qbo2 Qbo3 Qbo4.
Import Qa2R QaJ9.
Import Qa2S QaZN.
Import QaYF.
Import QC0.
Import Q9b.


Import Qjx QfE Qcu QfN QfW Qcs Qjk.

Import QfJ Qf4 Qhg QiA Qzl.
Import Qds Qpn Qfu.
Import Qfw Qtc.
Import Qtl.
Import Qx0.
Import QKr.
Import Q4A.

Import QEH.
Import QM5.
Import QabI.

Import Q3A Q1N.
Import Qage.

Import Qgr QlY.

Import QLe Qa6 QKg Qf8.
Import Qayj Q4B QawZ QaEW QYN.
Import QlA QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW Qi5 QZb.
Import QiH Qt2 Ql8 QyS Qfo.
Import Q0d Qre.
Import QtD.
Import QZ0 Q4i Qm3 Qa1.
Import Q4U.
Import QT8 QQk.
Import QUP.
Import QUX Q0v Qfe.

Import QaX.
Import Qgh.
Import QOO.
Import QnG Qdl.
Import Qabx QhY.
Import QeQ QpO QkX.
Import Q7j.
Import QaTG.
Import Qbc4.
Import Qrd QwK Qca QaK Qek Qbp Qay.
Import QH6 QiV.
Import QcW Qs4.
Import Qbj QFP QHl QkS Qyd.
Import QHd QGL QgS.
Import QfF Qel Qjp.
Import QHG.
Import QJ5 QwQ.
Import QrV.

Import QcY Qv5 QDt Qok.
Import QKw.
Import QLG.




Import QnH.




Import Qss.

Import QMk QMC.






Import QaHn.



Import Qc9.
Import QfC Qf1 Qcm QaS.
Import Qadg.
Import Qbnd.
Import Q57 QCy QKy Q9N.
Import QsA.



Import Qbb0 QUR QaEx QaoK QPB Q4a QVo Qbej QaU8 Qa0W Qa9n Qa0V QaMg Qble Qakf Q7v QagG Qahn QaeK Qadv.
Import Qaci.
Import Qa4x QbnI.



Import QkD QcB.






















Import Qadh Q8I.



Import QbH.

Import QdD.



Import Qb2.

Import Qb4.



Import QNJ Qn4 Qpo Qpr QI8 Qbs.
Import Qui Qwx.
Import QgJ Qxw.
Import QMu QQg QRl QA0.
Import Q9m.
Import Q7R.


Import QCt.




Import QaeH.

Import Qrw.
Import Q36.

Import Qc1.

Import QBs.
Import QFq.





Import QjX.


Import QI9 QhW.
Import QKt QQZ.


Import Qba.

Import Qc8.
Import Qdm Qdh Qej.
Import Qir.

Import QanZ QaF7.


Import Qch Qeh.
Import QcR.
Import QhG QaU Qc2.
Import QcQ QcN.
Import QmU.
Import QbO QkR.
Import Qk0 QcA.
Import Qaho QaQt QaW4.

Import Qayz Qkm.
Import QiP QfD.
Import Qaep Qo8 QLi.
Import Qvm QNW QcP.
Import QOS QahH QZp.


Import Qbh8.

Import Qa6W.
Import Qa9D Qe6 QblR QaoD Qbcc Q5T.
Import QvR QbeC Qbdp.
Import Qafu.
Import Q8o Qh5 Qgn.

Import QvS Qkl.
Import Qxj.


Import Qa10.
Import QbnJ.
Import Q6n Qeq.
Import QaoX QaTH QdS.
Import QZg Qa01 QW2 QaXK Qeo QZc QJh Qae1 QaHp.
Import QWu Q9j Qabr Qagd QaF.
Import Qhz Qjb.
Import Qmn QacA.
Import QXc.

Import QO2 Qby Qt4 Qxf QbK QiM.
Import Qaiz.
Import Qiy QaA1.
Import QaFe QTv.
Import QWv QaMH QacV QatU Qaop.
Import QabH Qmc QaOZ.
Import Qajz.
Import Qag6 Qdw.
Import QbfI QOk.
Import QVs QA5 QQ8 Qaz0 QatK Qci.
Import QzA QAf.
Import QY3 QDD QhL.
Import QoL QcK QiX Qj4.
Import Qpf.
Import QlO Qah8 QVl QU4 Qdd QqC Qj5.
Import Qn1 QLP QpU Qq5 QM3 QMG QaH.

Import QgW Qbb5 Qagi Qa1O QD8 Qcf QKj QdX Qad4 Qakd.
Import QdN.
Import QgB Qmo.
Import Qgg QZK.
Import QdW Qdu Qs9 Qcc.
Import QaAK QVj QUz QeO.
Import Qa7V.
Import Qbv5 Qa3Y QbtH QkT.
Import Qa6F QbyT Qlo QAA.
Import Qbit Qwg Qeg QiD.
Import Qbw Qyb.



Import Q7n QuT Qns Qyc QpM QND Qce QbU QIZ QNo QsJ Qb1 Qbq Qau Qov QAE QcU Qic QHV Qagy QhK QgA Qfc QdE Qkj Qbo QW8 QFx QhJ Qaq5 QeG Qcl QdH QaQ Qft Qaj Qai Qcx.
Import Qaeq Qar6.
Import QDL.
Import Qard QarN Q9P QdZ Qht Qcp QCM Qaz QQP Qawr Qast QP6 QFo QiN Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 QKV Qan1 QarO Qars QKA QsF Qama.

Import QV7 Qbv Qd1.
Import QMe QhN Qcv Qc5.


Import Qy2 Qb5 Qbn QaT Qcq QaO Qbb QuA QbX QoG.
Import QhA QeU QjS.

Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import QacU QaQ2 Qgt.
Import Qbgd Qamp.
Import Qao0 QtS Qj6 Qjn.
Import QrW.
Import QSP Qap1 Qpp.
Import QaiG.
Import Qbl Qbe.
Import Qbzp.
Import Q6t QaW.
Import QLQ QaLj QbZ Qahg.

Import Qdy QaZ.
Import Qbh Qa7 Qf0 Qaw QhD Qne QpF QpQ.
Import Qnc Qdb Qhj Qe7.
Import Qsi Qdc QDg.
Import QDY Qpy QbF.
Import Qao Qak QeV Qbr Qc0.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r ProtectedGlobal Qa2.
Import Qbi QbD Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m QRT QaP Qbz QaJ QkO QFs QaE.
Import QzB Qb3m Qa7c QD1 QtI QEM QjZ Qi9 QmN.
Import QN6.
Import QAV.
Import QakU Qajs Qagx QYx Qaio QDZ.
Import Q5V Qamv Qbg.
Import Qqw Qa3.
Import Qagl QaYZ QalT Qbc Q3u Q3N Qas.
Import Qbxi QaY0 Qalv QKu.
Import Qzv QcV QDi QaV Qm7 QVI.
Import Qag QNi QlG QaB QgM QmD.
Import Qjc.
Import QanF.
Import QNh QzN.
Import Qv2 QafN QNA Qu7 Qx2 Qqa Qj8 QaD.
Import Qbm.
Import Qim Qcj QbA Qap.
Import Qbx QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan QZ Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qa9 Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ QbM.
Import Q6U QuG QaR QaA QAh QYP QbC QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar QaG Qk2 Qa4 QalO Qhy Qcb Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 Qck QeC.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj.
Import QiI QaD Qge QlH.
Import Qjj.
Import QAh QMW.
Import Qk2.




Import QmF.
Import QakE Q8q QacD QyA Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QdR.


Import Qagx QaoE Qalv Q3N Qajs QadC QLQ Qtl QpO QkX Qiz Qaoe Qh3 QYV.
Import QTr.
Import QbW QPS.


Import Qe0 QcP.
Import Q8f Qix.

Import Q2C Qacp QajK Qkj.
Import QgW.
Import Qaei.
Import QaBm.
Import QaCI QakV QaLj Qahg.
Import Qazq QbPn QaGc QEY QXd QaY0.

Import QbHg QZr QbpW.


Import Qcj QbA.
Import Q7n QMe Qm9 Qes QhK QfG QfU Qy7 QRT QarL Qc5 Qd7 Qadw QbM QhJ QHM QHN.
Import QsF QazH.
Import Qaz3 Qaeq QaxU.
Import Qh5 QbC.
Import Qhj.
Import QaM QaiF.
Import Qmb ProtectedGlobal Qbt Qbu Qwe QjN.
Import Qa2 QaBx.
Import QFo.
Import Qqq QIJ Qbc QnG QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak.
Import Qti Qbs.
Import Qg7 QfZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QUT.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import QaA Qbb Qcq Qa9 QaG Qbm QaT.
Import QdL Qbf QaR.
Import QUd QOr QpP Qjh QOx.
Import Qd4 QlY QfL Qli.
Import QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r.
Import Q0c Q5b.
Import Qaat QkA.
Import Qds QcD Qe2 Qc9 QaI.

Import Qhy.
Import QjW QaO Qco.

Import Q62 QauH QKu.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe QlZ QX5 Qau.
Import Qaog Qauq Qzv Q6t.
Import QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qac Qbg.
Import Qat7 QpM Qqv QAV Qah Qce Qdk QbV QXc.
Import Qaur QEc Qcd QNi QcV.
Import Q6G QasV QagN QasM Qao1.
Import QaED QaDy QaDP QaDQ QfC.
Import Qamc.
Import Qav Qdw Qfk QbL Qa0 Qbz QaAz.
Import QalC QaZ QauX.
Import Qayo QRv QDa QbB Qch QaU Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr.
Import QaDq QaCF.
Import QaEE QaEF QaDN QEa QDJ QaD9 Qdq QiM QdF QaC4 QAm Qwt QlG Qom Qj6 QtS.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ Qcr QU QY.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Import Qd1 Qis Qqw Qag QaV Qbr Qad6 QaCH QaAS QatX Qyg Qbw.
Import Qat8 QaEd QaDw QaDx.

Import QaFh Qwt QaE3 QaDv QaDu QMr QaCm QaEc QaCl QaEC Qavw Qays.
Import QNi QgM Qcd QVI.
Import Qmy QhU QmD Qk2 Qe0.
Import QarM Qbm QaI Qaqq Qm7.
Import Qbi Qis.

Import QbR Qba Qby QcG.
Import Qamc QahX QSP QKu Qacp QaAT Qzv QagN QrW QJn Qf8 QaD QeH Qau Qaz Qb4 Qct Qa6 Qas.
Import QaEe.
Import Qw0 QiM Qdo Qez QbB.
Import QaK.
Import Qnf Q93 Qcw Qd9 Qa3 QdP.
Import QLQ Qtr Qavy Qqw.
Import Qagk QaC QTF Qol Qro.
Import QbG Q6t Qaxu Qch QaU QEY QaAm.
Import QlG.
Import QaBm Qay6 QEc QTr QPS.
Import QaG QaA QaT QaO Qb5 Qbn QbC.
Import Qat9 QcM QcF Qc8 Qdq Qbk Qs2.
Import QaiH QarP Qad6 Q6G QQN Qcr QOx Qcj QbA Qix.
Import QDi QbI Qar QcV Qa4 Qdk.
Import Qfv.
Import Q62 Qbf.
Import QsF Qiu QbM QX5 Qdl QaM.
Import Qwe Qdf Qh2 Qf2.
Import Qhj.
Import QaP Qa0Z QjN.
Import QaB QbL Qi3 QbT.
Import QaJV QaiF QYx.
Import Qaei Qakl.
Import QaCI Qa3g.
Import Qa4y QadC QOr.
Import Qaop QcT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Import Qavj QaHo QaEX Qal7 QaFQ.
Import QeK QoD Qbs Qgh.
Import QFo Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qbx Qa9 QZ QbU Qab Qaj QN5.
Import Qqv Q7V Qbe Qac QMe Qbg Qajc Qvc Qadw Qam.
Import Qcp Qbr QfT QwC.
Import Qafw.
Import QkO QrV QcY Qv5 Qbv QaV QJ Qaf Qao Qah Qce QaL QdW QeV.
Import QN QU QhP.
Import Qag Qcv QT.
Import ProtectedGlobal.
Import QaY QcW Qap QaX QaJ QY.
Import Qavz QQP Q8g Qd7 Qa2.
Import Qcu QqG QbO Qlb Qf1 QfC QcI QaS Qdg.
Import QaN QG Qty QiB Qf9 Qdw QcA Qax Qc5 QaW Qaa Qae Qad.
Import QaGc QXd.
Import HostMemory.
Import QaDO QaPX QaPW Qbj Qcy QsD Qnv QeV QpD.
Import QaGW Qbr QdX QOM.
Import QqR.
Import QG0 QaY QaP QaF Qgk Qf2 QaC QbN QaX Qdr QcE QaB.
Import QaSg QD7 Qh2 QtJ.
Import QaSU QnG QnH QcJ.
Import QO4 QaDg QaES Qa2 QA2 Qak QaJ.

Import QaWA.
Import Qrn QAm QDR QtR QMr QhD Qdl.


Import Qagw QOh Qfk Qdw QbL QlM QqO QEg Qd9 QaNo.


Import QgM.

Import QbP Qm1 Qgb.
Import Qd6 Qet QRW QHj Qxl Qon Qjf Qb8 QhS QbQ Qxp Qer QjM QB3 QBq Qkp.
Import QfY QacX.
Import QrT.
Import Qaab.
Import QsU.

Import Qalu QhX.
Import QadR.
Import QakV QIq.

Import QTq QayR QhK QfG Qfn.
Import QaBa Qax6 QauS Qmy Qacp QmF QON QjS Qix QPS.
Import Qzv QKu Qiu.
Import QaR.
Import QHy Qe0 Qra.
Import QaA2 Qaja QFL QaG QnD Qcd QAu Qk2 QVm Q80.
Import QaBw QzM Qjo Qbf.
Import Qaqz QeE Qcj QbA Qjh QX0 Qh5 Qap.

Import QD2 QqY Qrc Qc4 Qem QeU Qnn Qbx Qa9 Qbm Qcq Qbn QaO Qb5 QcV Qar Qaq Qaz Qas QbX QaI Qac.
Import QiI QdJ QasK QgC QbM QhA QrB.
Import QPk QgA QlC Qa4.
Import QHU Q78 Qm8 Qtn QaHW QWI QKr Qui QDw.
Import QlY QbT.
Import Q1u QSd QaJc QcD.
Import QaIm QaF8 Qawo Qfv Ql2 Qcb QdR QaT.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QaiX QOx QdU QNj QbW.
Import QauH Qaus.
Import QaiH.
Import Q62.
Import Qaxt.
Import QYO QaDl.
Import QjW.
Import QUd QaEh QaBE Q39 Qf8.
Import Qaow QaPn QdV.
Import QUA.
Import Qdq Q6G QasV QagN QasM Qao1.
Import QaGb Qajc Qvc Qom Qwt Qcu.
Import QaDz.
Import Qqj Qbc.
Import QBK QMN QAc ProtectedGlobal QeM.
Import QaMj Qamc Qm7 QVI Qav Qfo.
Import QatX Qat8 QaiG QSP QYx Qa3 QrW Q6t.


Import QtD QCi QbY Qg0.
Import QBp Qawk QjH Qjr Qdv.
Import Ql7 QFT QCv Qaq7 QaDk.


Import Q8g QFo.
Import Qwb QvF Qpr QpX QpR Qfa Qmv.
Import QiO.
Import Qjk QaGc QPq.
Import QaNV.
Import Qty Qvl.
Import Qpq.
Import Q3z Qw3 Qee Qff Qa0 Qpp QtS.


Import QiN Qi9 Qaz0 QfU QZ.
Import Qxf Qcl Qqv QacV Qj6.

Import QbB QaU Qch Qbt Qrv Qat QU Qbk QbJ.
Import Qayy QaxO QBt QBn QbK Qei Q0y Qxi Qa8 QanT.
Import Qww QCb Qci.


Import QaHZ.
Import QjC QU4 Qdd QqB QdH QiB Qiq Qj5.
Import QVl Qmc QabH Qfc.
Import Qain QQP.
Import QaJP Qxk.
Import QA8 QyS QcI Qdg.

Import QcG Qd8 QcL.
Import QhN Qcv Qbe QbU Qd1 Qbv Qag Qbw Qjb.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import QY Qct Qby QaQ Qavj QTv Qez Qba QhV Qss QO2 Qt4 Qdy.
Import Qev Qx0.
Import Qlj QN9 Qcn QcX Qmd Qcm QaN QaS Qfl QT Qbi Qab Qan Qdj QaAf QAY.
Import Qaiz.
Import QbG Qfs QaM QaI8 Qax.
Import QakR.
Import QvL Qcp Qah QajP Qtg Qau Qaj QaL QQ QN5 Qcs Qai QaLa Qaf QfO Qao QJ Qaa QN Qad QaV QG Qam QfN QaI9 QaMh Qae QfW.
Import QaLi QV8 Qau7 Qavr Qs1 Qaw.
Import QaMk.

Import Qap.
Import QaPo Qs1.
Import QaNq QaNW.
Import QY4 QTq QapZ QON Qdp QaA QbC Qas QtD Qa9 QaO Qbb QaT QZ Qaq QaI.
Import Qama QwC Qh3 Qch Qt4.
Import Qdu QdW Q33 Qid.

Import Qaow QafO QcT QfT.
Import Q9P Qcp Qd1 Qbv Qbe Qcv Qac Qbr QaV QhN QQ QG Qaf Qab Qbo Qad QcU QaR QbM QU QN QT Qat QQP Qajc Qvc QFo Qd7 Qa2 ProtectedGlobal QtS Qc5.
Import QaDV QaGg.
Import QaKK Q7V.
Import QMe.
Import QaNr.
Import Q77 Qae QyN Qak Qbi QnN QaX Qt1 Qax Qzm Qyg.
Import QJ Qaa Qao Qdc Qah QY QaP Qbw Qam QbL QbU.
Import QaY1 QaRY QXd QBF QgM.
Import Qag QaC QaY Qol Qiu QaW QlG.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qba9 Qa4z QtS QakV Qa4h QaY1 Qam QlG.


Import QcT QfT Qpn QfJ Qdk Qfu QkX Qc9 QpO QBA Qax QVI Qjb Qdu Qag QbU QaV.
Import Qax7 Qaow Ql2 Qtl Qjh Qaqz.
Import QrW QO6 Qom QaIH.
Import Qa3.
Import Qm9 Qes Qfn.
Import QaY0 Q62 QOr.
Import Q5V QXd.
Import Qazq Qagk.
Import QbB.
Import QaFH Qamv QalT QMe QaW.

Import QaJV.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import QOE Qbs QgW QVu QnG Qbc QC3 QaI QaJ.
Import Qa0 Qff Qee Q3z QbY Qw3 Qrn QaL QazG Qar Qa4 Qbf Qcd QeE QbA.
Import QoF.
Import QbM.
Import QaIR Q58 Qiu.
Import QG QT QN QJ Qaf Qaa QQ Qap Qld QaFD QIP Qcw QbN Qav Qwe Qei.
Import Q7W.
Import Q4O Q5R QaLO Qbo Qac QY Qoj QU Qab Qae Qad QZ QaKD.
Import Parameters.

Import QgJ QzA.
Import Qa0e QaPd.
Import QfO.
Import QaKK QaDV.
Import QhX Q81 QcU Qac2.
Import QBS QRV QWm Qaah QTq Qic QabZ QDp QCT QrE Qdp.
Import QW1 Qei QAy QT9 Qbo.
Import QaVg.
Import Qajd Qac0.
Import QaLh Qax6.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QXn Qab.
Import QdL QmF Qfn QOr.
Import QaIn Qagv Qk2.
Import QaiC QaV3 QON Qmy.
Import Qaqz QaXZ QayR Ql2.
Import Qaow.
Import QaEh.
Import QaMf.
Import QaX0 Qax7.
Import QQ QaI QcD QWF Qaf QfI QT QN QFe Qbd QU QY.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav.
Import QazD Qbs QcE QKy QaM QaZ.
Import Qq8 QaD QZ QaJ.
Import Qkp QyX.
Import QrK QaC.
Import Qe4 QfZ QnG Qasf Qad Qik Qdl QaK7.

Import Qge Q8d QbD.
Import Qay2 Qc0.
Import QdI Qh5.
Import QaCk QeE Qcd QF6.
Import Qie Q83.
Import QWd QIr.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw.
Import QafO.
Import Qd1.
Import QhN.
Import QaGg Q7V QMe QaW.
Import list rich_list.
Import QvK Qh7 QbD Qzm Qvl Qpl.
Import QaDV QaKK QaGg.
Import QaRY.

Import QlG.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaNp QaS9 QaRP Qjb QVI.
Import QaTa QIP Q58.
Import Qao.
Import QXc.
Import QrW Q6n Qss Qoh.
Import Qadn QEg.
Import Qax Qan QG.
Import Qbi Qjr QbY Qau QhQ Qpq Qjv.
Import Qiq QcL Qai Qaw QbG Qct Qf9.
Import QaXT QaGX Q2p.
Import QaB QT QU QZ QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qam Qav QbU Qae.
Import QN.
Import QawJ.
Import Qa2 QbL QaP.
Import QaLX Qbo.
Import QaYK QaOI.

Import Qa8E Qa5P QaRf Q5V QaFH QdP.
Import Qazq Qagk Qcr.
Import Qbcp Qa0f Qa5O Qbba Qa4z.
Import FunctionalExtensionality PropExtensionality.
Import Qa5O.

Import QbeB QaK5 QdH Qadh QhK.
Import QbK QfD QAf Q2J Qvm Qjm QA5 QdE Qft QZK QiX QbF QcQ QDD QaQ QmU QdW.
Import Qap QgB.
Import QCG Qzu.
Import Qlj Qdj.
Import QbeC Qfc Qjk.
Import Qalp Qdm Qf5.
Import Qej.
Import Qaat Qrw.
Import QbhF.
Import QbqV.
Import Qak.
Import Qbc QSJ QSK QXD Qfk QCs Qmo.
Import QIJ Qa71 Qa6B QaC QaY.
Import QbbU QaGs Qp5 Q0c QLh.
Import QaJ8 QbbV QaXJ Qase QasI Qa5g QaaL QbaL.
Import Qdy QGp Q16.
Import QKr Qev Qaj9.
Import Qir QiH.
Import QaoJ QjW.
Import Qfy QYX.
Import QbdC QKu.

Import Qbcb Qs2 Qez Qc8 QcI Qdg Qa02 Qa03.

Import Qfj QaS QbG QbWK Qym Qby QcG Qc0 Qav.
Import QaNr QdI QcU QaTa QaRP QbC QW1 Qix QIq QhX QaCk Qdp QaG.
Import QJn Qht QaGc.

Import QvS.
Import QbnJ.

Import Qbxi.
Import QT9 QcD QdR Qbo.
Import QbpW QzB QiP Qa7c.
Import QbHg QZr.
Import QbPo.

Import QbPp Qbz8 QaTj QZB Qaiq.
Import QckS QaB0 QYT.

Import QD2 QDw QqY Qrc QdU Qc4 QeU Qnn QfW QfN Qcs Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz QaI Qcp QaL.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Q3U Qbg QbT.

Import Q3L Qoa Q5o Q4E QlL QrB ProtectedGlobal Qa2 QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QpB QdT.
Import Q7w QYv Q5Q Q3b Q7h.
Import Q5p QVq Qe4 Q7U QMX QbL.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD.
Import Qabz.
Import Q9p QsQ.
Import QabJ Qkb QZ3.
Import Qae8 Qaox Q9G QSd QeH Qba QOe Qadx.
Import QaOJ.
Import QaPp Qwk QEd QET Qe3 Qb2 Qly.
Import QaFB QaJL QaHX.
Import QaLK QQL QaN6.

Import QPk QaD.
Import QbPu Qn7 QaLp.
Import QbrY.
Import QaEi QaR.

Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import Qau Qbi Qcw Qdh QrZ QmI Qwp QG6 QnZ Qey.
Import Qac QL8 QWl QKz.
Import QSi QjN Qbs Qat Q49 Qc2 QbJ.
Import QMv QbN QaB.

Import Qann.

Import QaV0 Qa9R QbnO Qawo.
Import QbnP QaAj QamM.
Import QakZ Qame.
Import QQ0 Q3r Qsw QgJ QbX Qas Qem Qan Qad Qde Qbt QbM QU Qaj Qaf.
Import Qew QOS.
Import QEz Qiu Qamq Qae.
Import QrE QgA QcP QaA.
Import QmN QY.
Import QMq.
Import QNW QD6.
Import QbYU QbYV Qb4p.
Import QckT Qjh.
Import QiK Qb7 Qck.
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qaa QG.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci QeK Qao.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.

Import Qak QlL QaX Qaw QkP QOu Quu.
Import Qbz.
Import QZZ QYt QL8 Qa5 QbB.
Import QNF Qwk QiK QWl.
Import QcvW Qb4q.
Import QabJ QaeQ.
Import Qarf QasX QamM.
Import QatC Qax Qkb.
Import QasY QasZ.
Import QbHi.
Import QckW QaQE QaPq Qnx QnV Qiu.
Import QYv QPk.
Import QasN QagR.
Import Q9G QSd QeH QjX Qafk.

Import QagZ.
Import Qav Qc0.
Import QakZ Qame.


Import Qamq.
Import QasB QL1 Qmb Qan4 QarT.
Import QaSE QaRg QaR1.




Import QbrY.
Import Qcv1 QaQF QasC.
Import Qc5R QckX.
Import Q67 QeC Qaby QpX Qpr QI8 Qba.
Import Qagh QtX.
Import Qbu.

Import QbH QbGF Qa5o Qd5 Qah Qag.
Import QQM Qcv.
Import QaB QfP Q6N.
Import Qf5 Qb2 Qey.
Import QRh QaZ Qqh.
Import Qo4 Qxb.
Import QMI QVe QaaC.
Import QaCP QbKE QJe.

Import Qlz Qaqn QatM QET QZ QdZ.
Import QbXr QbXs QEu QFT Ql7 Qe3.
Import Qb9t Qb2L QbCR QfB Qe9.
Import Qcsd Q0f.
Import Qly Qa9 QaO Qbx QdR Qbb.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr QaW.
Import QmI Qcr9 QSi QnZ Qaob QgG QdT Qrw.
Import Qb7 Qck QY.
Import QZ3.
Import Qbo QMq QSY.
Import QSw.
Import QbC QrE.
Import QdI QBS QMJ QCk QaA.
Import QjH QaUF QaH6 QCv QaL.
Import QNo QuT QP6.
Import QBR QaVt QaWe Qtp QvY Qapv.
Import QPD QhK QQ5 QbK Qcg QaEa.
Import QaQG QaWf QaW5 QbJ QPm.
Import Q7b QN6 QiN.
Import QaJk QyY.
Import QaFA QaRZ.
Import Qdv QQR QNW QP3 QJO Qfd.
Import QpZ QaTS QaTl Qau4 QaR0 QGI QaRW QSO QpB Qa8 QaPY QQL QadV Qae9 Qasj Q3b QamY Qc1 Qae8 QJ Qaf QG QU QN QT Qcx QQ Qab Qaa Qaj Qau QEz QOe QaM Qkg QgF Qaz Qf8 Qaq Qm8 QZX Qqz QaUB Qao Qae Qad Qn0 Qam Qai Qan QaE Qb0 QaMX QaRh Qb4 QaD QbX.
Import QaN QQn QaUC QcR Qbk QbR QaU Q5p.
Import QaLp QgA Qar QD2 Qcb Qn7.
Import List.
Import QpZ Qmb QNF Qb7 QL1 QWl QiK.
Import QJO Qdm Qe3 Qb2 Qfd QgA Q67.
Import Qxb Qt6 QSi QjX Qc1 QG6 QmI QvY Qlz Qc0 Qwk Qbu Qav Qbs Qey.
Import QaLb Qem Qas Qsw QaA QcP QdV QlY Qac QaI.
Import QaFf Qcp Qip Qcq QoG QdR QuA Qcb Qfv QfS Qii QaL QDw QBv Qbx.
Import Qb5 Qbm QaT Qbb Qe0 Qa4 QcV QfT Qfy Qck Qmy QaO Qak.
Import Qbn Qa9 Qar Qaz Qe2 Qhy Qaq QbT.
Import QD2 QaJd QcT QaG QbX.
Import QadV QSO QaUE QamY Qly Qn7.
Import QaTl QakZ Qame.
Import QP3 QaWg.
Import Qn0 QU Qtm QSN QOe Qkg QaM QaZ Qd5 QBb QqT Qanm Qih Qaw QaHR Qan4 Qg1 QN QT QY Q38 QZ QOu Qoa.
Import QarT Q53 Q52 Q0w.
Import QasY QaPY QaTR QaTO QaTe Q0m QZX QEz QaTd QaMX QOb QFQ QaKf QaQx QasZ QcL Qax Qa8 QQn QaTk Qc2.
Import Qiq Qf9 Qbd Qaf Qae.
Import QaQE QaRZ QaPq QQ0 Qiu QaFA QnV Qbw.
Import QaQF QaR0 QasC.

Import QbHj Qb4.
Import QaB QaRW Qafj QgF Qah QbH Qau QKS QGI QaLR Qan Qaj QaN Qba QaD QaIO QQ Qab Qai QJ Qqh Qaa QG Qby Qad Qam.
Import Qo4 QJe.
Import QaTS Qb0.
Import QaWh Q5Y.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque guestAst Yi.

 
Theorem Yf4J input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaoV start(lower+1) ->Yawr start(lower+1) ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall x z r,reached QG.entry_call start Yar x ->evaluate(Yar,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->
caller_path YCy Yop u Yeo e ->lower<=clock u ->Yo u array ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->w2n YF<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->
Yk4 en bs bo ->Ye0h u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(ToM:reached Yar en(YdF false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(Yn _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(Yf4K input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia)Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)
as(_ & _ & be & he & Ke & _ & Before & He & HeCap & Loc).
destruct(YcH _ _ _ U P)as(Up & Spair).
destruct(YfT5 input ctxt s0 k(lower+1)en D Up Spair Ret KW At
ltac:(pose proof(Ybe6 _ _ Fresh);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia))
as(env & output0 & ben & Word0 & BenLo & BenHi & _ & Names).
destruct(Names _ _ ToU)as(En & Out & _);destruct(Loc _ _ ToU)as(En0 & Out0 & _).
rewrite En0 in En;injection En as <-;rewrite Out0 in Out;injection Out as <-.
set(a:=(be+n2w 32)%w)in *.
pose proof(YcPx start e u a he M(Yn _ _ _ _ _ _ At ToE)Au He Before HeCap)as Ku.
destruct(YdjU _ _ start u lower address_allocation_after_record M(Yad _ _ _ D)U P(Yn _ _ _ _ _ _ At ToU)Time)
as(output & top & BoU & Htop & _ & Limit).
destruct(Loc _ _ ToU)as(BeU & Output & _);rewrite Output in BoU;injection BoU as <-.
unfold Yo in Hp;rewrite Hp in Htop;injection Htop as <-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.

Theorem Ycoj input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaoV start(lower+1) ->Yawr start(lower+1) ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->w2n YF<=w2n bs ->88<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(YE bs)+64<=w2n arr+128 ->
(forall pre,reached QG.entry_call start Yar pre ->lower+1<=clock pre ->inv pre ->Yk4 pre bs bo) ->
forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(YcSa input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & Keys & Band).
split;[|exact RecipientSeed].
assert(Mid:reached QG.entry_call start(YdF false)mid)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(Ybe6 _ _ Fresh);lia)Ipre)as GapPre.
refine(Yjei input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia)Name H
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(Yzh _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other & Early & Tail).
pose proof(YY8 _ _ other u _ _ Early Ou)as ->.
exact(Yf4J input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia)
Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End Qan6.

Module QaQH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qjc QT QZ QazF Q17 Qb5 Qg6 QQ Qai Qc1 QJ Qbf QN QG QaO QdD QjX Qad QaT QeE QcC Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Ybe7 {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock s ->evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yo s h ->
sourceBase<=w2n bs /\w2n bs+80<=w2n h /\YcB s bs) ->
Yau t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(YtK start s t lower M B At U P Time Run)as(base & H & Ts & G & Dom & Byte & Mem).
rewrite TG in Ts;injection Ts as <-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low & Above & h & r & Hr & (D & Cell) & R & W).
unfold Yo in Hr;rewrite H in Hr;injection Hr as <-.
destruct(YMe start s t M B At Run)as(owner & stop & _ & Floor & Tx & Ptr & A & Cap & Rows).
rewrite TG in Tx;injection Tx as <-.
destruct(Ybx1 start s t M B At Run)as(owner & Tx & Fl).
rewrite TG in Tx;injection Tx as <-.
split;[exact Fl|split].
- intros spec I.
destruct(YctW t tx(Yaa tx(n2w 72))stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I)I Rows)as(q & Sq & Tq & _).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+ unfold sourceBase in Low;unfold Yj in *;rewrite Mem;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+ apply(YpT t tx stop r ltac:(lia));apply(Yed s t tx r R Dom Byte).
intros b len x Seg[L End];pose proof(proj1 R)as(Base & Width & Str & Contents).
destruct(Ycu s tx _ _ _ _ Contents Base Str b len Seg)as(Lb & _ & Roof).
apply Mem;lia.
Qed.
End QaQH.

Module Qawd.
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
Import QbX QPk Qas Qkg QY Qb7 QEz QpB Qan QaQH QaN Qg6 QaM QQ Qai Qn0 Qc1 QJ QZ3 QN QG Qad Qam QiK QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import alignment.
Definition Y2E(start pre m e first:state 64 HostMemory.HostMemory)
lower bs pl rows n bo arr ws(cells:word 64->Prop):Prop:=
reached QG.entry_call start Yar pre /\
evaluate(Qc1.fresh_tx_call,pre)=(None,m) /\
caller_path YeW Yeo e(YdF false)m /\lower<=clock e /\
mapped first /\YbO first bo arr pl rows n bs ws /\Yahg start first bs pl rows n bo arr /\
Ypp start first bo arr /\w2n YF<=w2n pl /\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
Yk8 bo arr pl rows n bs cells pre /\
Yj m bo 24=Yj first bo 24 /\
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).

Theorem YbBX start pre m e first lower bs pl rows n bo arr ws cells:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
YcB pre bs ->Yau m.
Proof.
intros M B U P(At & Fresh & Path & Time & _ & _ & _ & _ & Sponge & (c & C) & _ & (_ & Cats) & _)Link.
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(Ybe7 start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0 & _ & Pl & _) & _ & (hp & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
rewrite Bg0 in Bg;injection Bg as <-.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Base:sourceBase<=w2n YF)by(vm_compute;discriminate).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
split;[lia|exact(conj End Link)].
Qed.
End Qawd.

Module QIy.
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
Import QaFA QSN QY QU QEz Qiu QaM Qn0 QcP Qa8 QaR QN QOe Qnt QbrY.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import alignment.
Local Example sender_after_environment:
spine_slot YmV(strlit "sender")Yeo=true /\
spine_slot Yov(strlit "sender")Ylo=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yk6Q {F}(m e site:state 64 F):
caller_path YeW Yeo e(YdF false)m ->
caller_path Yov Ydd site(YdF false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(Yzh YmV Yov _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(Yzh YeW YmV _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0 & Env & Tail).
pose proof(YY8 _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(YBr _ _ _ _ _ _ After(proj2 sender_after_environment))
(YBr _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition Y4o {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
Ya site(strlit "m")msg /\Ya site(strlit "sender")key /\
Yj site msg 16=Word key /\YiV site bs tx msg fence first key.

Lemma YkJV {F}(site:state 64 F)bs tx msg fence first key owns:
YaR site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
Ya site(strlit "m")msg ->Ya site(strlit "sender")key ->
Yj site msg 16=Word key ->Y4o site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(YAW site bs tx msg fence first owns Tables)Region).
Qed.
End QIy.

Module Qa7d.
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
Import QEd Qb2 Qkg QSN QaN6 QY QU QaFB Qb7 Qn7 Qau QEz QpB Qiu Qan QZ Qaj QaN QET QaM QQ QakZ QbYU QQ0 Qly QLu QckT Qai Qn0 Qaf Qc1 QJ QZ3 Qa8 Qaa QN QaLK QaAj QG Qad Qam QiK QbYV Qjh Qamq QaEi QbrY QaLp QNW QbPu Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import alignment.
Import QcC Qawd.
Definition Yk6p {F}(sc:state 64 F):Prop:=
forall msg key,Ya sc(strlit "m")msg ->Yj sc msg 16=Word key ->aligned 3 key.

Import QIy.
Definition YdV7(start site:state 64 HostMemory.HostMemory)lower:=
Yk6p site /\
exists e,reached QG.entry_call start Yeo e /\
reached Yeo e Ydd site /\lower<=clock e /\
(Yau e ->Yau site) /\
Y4o site /\
exists pre m first bs pl rows n bo arr ws cells,
Y2E start pre m e first lower bs pl rows n bo arr ws cells.

Theorem YjVs input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=Yk8 bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e) ->
forall pre m site,reached QG.entry_call start Yar pre ->inv pre ->
Yj pre bo 24=Yj first bo 24 /\YpD pre bs bo arr ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
caller_path Yov Ydd site(YdF false)m ->
lower<=clock site ->
inv m ->Ybvk bo arr pl rows n bs cells m ->
(forall msg,Ya site(strlit "m")msg ->YbW site msg 152 /\YbW site msg 160) /\
inv site /\ ((forall e,caller_path YeW Yeo e(YdF false)m ->
lower<=clock e ->YpD e bs bo arr) ->YpD site bs bo arr) /\exists e,caller_path YeW Yeo e(YdF false)m /\
lower<=clock e /\Yaim e site /\Yj site bo 24=Yj e bo 24 /\
(forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,YtS e bs prop ->YtS site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(YbGh e bs pl rows n bo arr protected /\Y06 e /\Ybq8 e bs) ->
YbEX e lower ->forall c,cells c ->YdV7 start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YDa input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(YqQ input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(YdF false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YaCF start pre m lower bs pl rows n bo arr c M(Yad _ _ _ D)U P
ltac:(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YF<=w2n x /\forall h,Yo e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeW Yeo e(YdF false)m ->
lower<=clock e ->caller_path YmV Ylo a Yeo e ->Yo a mv ->
(forall h,Yo e h ->w2n h<=w2n mv) ->reached Ylo a YZe u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,Ya u(strlit "sender")key /\forall protect,YaRF u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(Yd2w input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Ye58 start e a u bs pl rows n bo arr tx log buf key mv _ M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia)Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(YdNd u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152 /\YbW site msg 160) /\inv site /\((forall e,caller_path YeW Yeo e(YdF false)m ->
lower<=clock e ->YpD e bs bo arr) ->YpD site bs bo arr) /\
exists e,caller_path YeW Yeo e(YdF false)m /\lower<=clock e /\
inv e /\Yaim e site /\YbSo e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold Yo in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yfii e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected(GapE & RecipientSeed & InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yar pre Ydd site)
by(eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YN _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n YF<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg & YajD & Named & WarmTables & Value & Origin).
pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(Yfif e site bs pl rows n bo arr tx log buf msg fence YajD _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yhc];tauto)
ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).

destruct(Yd2w input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out & p & q & tx0 & log0 & buf0 & dir0 & floor0 & key0 & _ & _ & _ & Tail & Align & _ & Sq & _).
assert(Se:Ya e(strlit "sender")key0)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold Ya in SenderE,Se;rewrite SenderE in Se;now injection Se as <-. }
assert(Reserve:Y4o site).
{ refine(YkJV site bs tx msg fence YajD key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold Ya;rewrite(Yk6Q m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(Yn _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(YlKV e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold Ya in Nm,Named.
rewrite Named in Nm;injection Nm as <-.
rewrite SenderCell in Cell;now injection Cell as <-. }
assert(InvE:forall e,caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YeNe input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbW site msg 152 /\YbW site msg 160) /\inv site /\ ((forall e,caller_path YeW Yeo e(YdF false)m ->
lower<=clock e ->YpD e bs bo arr) ->YpD site bs bo arr) /\
exists e,caller_path YeW Yeo e(YdF false)m /\ lower<=clock e /\
Yaim e site /\YbSo e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yad _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(Ydmf e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(Yfil start e a sn s1 mv tab M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qa7d.

Module QdEZ.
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
Import words.
Import asm.
Import alignment.

Import Qb2 Qb0 Qkg QU Qb7 Qau QEz QpB Qiu Qan QckX Qa7d Qaj QaN QaaC QQn QaJk QaM QQ QakZ QpZ Qai Qn0 Qc1 QJ QZ3 Qa8 QN QG Qaz Qad Qam QiK Qamq QbrY QaLp QNW Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Theorem YiYT input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YhA first bo arr pl rows n bs ws u ->YhA first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e) ->
(forall pre mid e,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
YbGh e bs pl rows n bo arr bo /\Y06 e /\Ybq8 e bs /\YbEX e lower) ->
forall sc,reached QG.entry_call start Ydd sc ->lower<=clock sc ->
YdV7 start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Ya5u start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YbZ6 start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(YYb start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(YjVs input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem YiYU input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YhA first bo arr pl rows n bs ws u ->YhA first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e) ->
forall sc,reached QG.entry_call start Ydd sc ->lower<=clock sc ->
YdV7 start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(YiYT input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(YdxZ input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QdEZ.

Module Qaxa.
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
Import QN QT QJ QQ QG Qab Qa8 Qaa Qdb Qo4 Qqh Qbl Qb0 QaZ QaM Qag Qd5 Qcv.
Import alignment.
Import SourceSemantics.
Import Qxb Qlz Qdm Qb2 Qt6 QpZ Qly Qn7 QiK QnZ QmI QvY QSi QjX Qc1 QG6 Qb7 Qcr9 QbGF QaN Qai Qbu Qac Qaa Qaf Qad QaB Qbs Qav Qc0.
Import SourceSemantics Parameters.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG QaN Qav Qbs Qey.
Import QJe QaW Qbg Qau Qaj.
Import Qac.
Import Qbu.
Import QaM.
Import Parameters SourceSemantics.
Import QbH Qxb QbGF Qa5o Qd5 Qo4 Qqh Qb0 QaZ QaN QgF.
Import QaC Qat Qcv QbL QaF QgV Qfw QdF Qc7 Qbd QaJ.
Import Qbl QkH QbJ.
Import Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab QJ Qac Qe4 QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF Qde QJa Qaa Qah.
Import QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
Import QPr QbJj Qsf QmI.
Import Qa5o QbGF.
Import QSO QaIO.
Import Qdm Qdh Qej QQM Qaf Qcv.
Import QVe.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

 
Lemma Yf8h {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yl b=Yl a ->P a ->P b) ->
(forall a u v,Yezh a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path YmJ target fin p s ->history_tail_check p=true ->code s=Yi ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[exact(YBX(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

 
Theorem Ybto input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>YhA first bo arr pl rows n bs ws s /\Yk4 s bs bo /\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached QG.entry_call start YaW b ->Yl first=Yl b ->J first ->
(forall bret,evaluate(Yk3,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached YkD b Yke h ->evaluate(Yhl,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached QG.entry_call start(Seq YeU Ygg)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,Yl v=Yl u ->J u ->J v).
{ intros u v E(G & Gap & W);split;[exact(Yarl first bo arr pl rows n bs ws u v E G)|split].
- change(Yk4(Yl v)bs bo);rewrite E;exact Gap.
- change(memory(Yl v)x=memory first x);rewrite E;exact W. }
destruct(YNz start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(YfZ start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(YxG _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path YmJ(Seq YeU Ygg)initial(Seq Yk3 YqL)b)in Way.
destruct(YzM YmJ _ initial b Yk3 YqL eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration YmJ _ initial bret(strlit "lasth")One Yank(Seq YEv Yke)eq_refl NextB)as(val & Arg & Valid & More).
destruct(YzM YmJ _ initial _ YEv Yke eq_refl More)as(h & Hash & History).
change(caller_path YmJ(Seq YeU Ygg)initial(Seq Yhl Yib)h)in History.
destruct(YzM YmJ _ initial h Yhl Yib eq_refl History)as(hret & Run & Tail).
assert(Rb:reached YkD b YqL bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkD b Yke h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkD b Yib hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yl h=Yl(set_var(strlit "lasth")val bret)).
{ exact(YBX(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yf8h _ b initial _ _ _ J Same _ Tail history_tail_checked(YN _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(Yn _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(Ydnf p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
destruct(YtK start u v lower M B Visit U P ltac:(lia)Run1)as(hf & H & _ & _ & Dom & Byte & Older).
destruct(YgtB u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq & Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(YP _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+ exact(Yevt start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+ intros c C;exact(YaBh start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+ exact(proj2(Yb4M u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+ rewrite(Yfvy start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(YP _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+ apply(Yi4n u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as <-;exact Before.
+ intros c Wc;exact(Yeyw u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+ exact(eq_trans(Yf7j input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+ exact(YhCb u v bo arr pl rows n bs ws Mu Run1 C Rows).
+ exact(Yfqd u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+ rewrite(Yf7k input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as <-;exact XBs)Run1);exact W.
Qed.
End Qaxa.

Module QLf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qej Qac.
Import Qdm Qdh.
Open Scope N_scope.
Local Opaque guestAst Yi.

Example history_call_is_system:exists args,Yhl=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

 
End QLf.

Module Qc5Z.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs Qav QcG.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QbbT.


Import Qx0 QfL Qe2.
Import Qmy QaG Qk2 Qtl QlY.

Import QcbB.

 
Definition Yc6M {F}(en:state 64 F)bo owner tab(gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yaj en bs 72(Yv r) /\
Yo en hp /\w2n hp<=w2n Yy /\Ybb en hp r /\Qar.table_stride r=24 /\24<=gn /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) \/ (base=gb /\bytes=gn) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
Ynz base bytes(Yv r)(array_keys ar)(array_nodes ar)(array_order ar)(YcT ar)(Qar.table_stride r).

Theorem YkSi {F}(en:state 64 F)bo owner tab gb gn:
Yc6M en bo owner tab gb gn ->Ye2g en bo owner tab.
Proof.
intros(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & _ & Outside).
exists bs,hp,r;repeat(split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem YkSg {F}(en fin:state 64 F)bo owner tab gb gn val(a:word 64):
mapped en ->Yc6M en bo owner tab gb gn ->YA gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Wide24 & Outside)Cell Mark.
destruct(Yoj en fin bs(Yv r)val(proj1 M)Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
destruct(Outside gb gn ltac:(intuition))as(Lo & Hi & Apart).
change(memory(Yl fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybb u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Ylh en u hp hp(Yv r) (Yas r) (Qar.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yl u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yo u hp)by(change(Yo(Yl u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Entry).
rewrite(YjU u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(Yl u)a=memory en a);now rewrite Entry.
Qed.
End Qc5Z.

Module QbKH.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs Qav QcG.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QcbA QKr.


Import QcbC.

Import Qx0 QfL Qe2.
Import Qmy QaG Qk2 Qtl QlY.
Import QcbB Qbf Qh6.
Import Qc5Z Qckr.

 
Definition Yfcw {F}(sys:state 64 F)lower bo(gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->Ya st(strlit "addr")target ->YrV st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaG(w2n stop)(globals st) ->
Yo sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->Yc6M en bo owner tab gb gn.

Lemma Yj0g {F}(sys:state 64 F)lower bo gb gn:
Yfcw sys lower bo gb gn ->Ylsv sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(YkSi _ _ _ _ _ _(Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

 
Definition Yeq4 {F}(s:state 64 F)cap bo(gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yaj s bs 72(Yv r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\
Ybb s cap r /\Qar.table_stride r=24 /\
(let ar:=table_arrays_at r in Ynz bo 72(Yv r)(array_keys ar)(array_nodes ar)(array_order ar)(YcT ar)(Qar.table_stride r)) /\
88<=w2n gb /\24<=gn /\w2n gb+gn<=w2n bo /\
let ar:=table_arrays_at r in Ynz gb gn(Yv r)(array_keys ar)(array_nodes ar)(array_order ar)(YcT ar)(Qar.table_stride r).

Theorem YiCm {F}(s en:state 64 F)bo owner tab(stop:word 64)gb gn:
Yeq4 s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
YaG(w2n stop)(globals en) ->Yc6M en bo owner tab gb gn.
Proof.
intros(bs & r & Bs & Slot & BL & BH & BoL & (Low & Width & Wide & Content) & Stride & Outside & GLo & GW & GHi & GOut)
(G & Dom & Byte & Cells)Old Gap Tab(hp & H & Bound & Cap).
pose proof(Ycu s owner(Yv r) (Yas r) (Qar.table_stride r) (table_arrays_at r)Content Low Wide)as Bounds.
assert(R:Ybb en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s en owner hp(Yv r) (Yas r) (Qar.table_stride r)3(table_arrays_at r)Content ltac:(lia)Width Stride Dom Byte).
intros b n a Seg[L Hi];destruct(Bounds b n Seg)as(Lb & _ & End);apply Cells;lia. }
assert(Loaded:Yaj en bs 72(Yv r)).
{ destruct Slot as(D & Val);split;[now rewrite Dom|unfold Yj;rewrite Cells;[exact Val|rewrite Yq by(pose proof(w2n_lt owner);lia);lia|rewrite Yq by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first[exact Outside|exact GOut|split;[lia|]].
all:unfold Ynz;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold YJE,Ytq;auto 8.
Qed.

Lemma YfUe {F}(sys:state 64 F)lower bo gb gn:
(forall owner,Yo sys owner ->Yeq4 sys owner bo gb gn) ->
Yfcw sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(YiCm sys en bo owner tab stop gb gn(Entry owner H));try assumption.
- change(block_prefix_frame sys(Yl en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(YaG(w2n stop)(globals(Yl en)));now rewrite Frame.
Qed.
End QbKH.

Module Qagm.

Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ Qaa Qac.

Import QcY.

Import Qam QQ Qab.

Import Qav.

Import QaN.

Import QU.

Import QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai Qfg Qam Qac.



Import QT Qai Qfg Qaf QJ Qac QN QG.

Import QcY Qeo QQ Qaj Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qan Qaj QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qam.

Import Parameters.
Import extra.

Import Qac.

Import Qfg QcY Qeo.

Import Qaa Qah Qau.



Import Qe6.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai QcY.

Import Qac.


Import QG Qaf QJ Qaa QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import Qfm.


Import Qeo.


Import QG QT QN QQ QJ Qaf Qaa Qac QaB Qav Qam QU.


Import Qab.







Import Qai.

Import Qeo Qku QcY Qaj Qau QaN.


Import Qku Qeo QG Qai Qaj Qau QQ QT QN.

Import QT QN QU QJ Qac.

Import QQ Qah Qaa.



Import Qam Qab Qaf.










Import Qai QG Qaf Qau Qaj.


Import QcY Qku QcB.





Import QaN.




Import QwP Qfm Qaeu.

Import Qeo Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qx5 QwD Qfg QcY Qxd Qku Qi1 Qkq Qkx QG QnM QkF QeP Qb2 QcB Qau Qaj QQ QT QN QJ.


Import Qe6 Qaa.


Import Qeo QG QQ QT QN QJ Qau Qaj QU Qaa Qac Qai Qaf Qah.


Import Qfm.

Import Relations.

Import Qai QaN QU Qaa Qab.
Import QwP.

Import QcY.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ Qav.

Import Qac.


Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import Qav QJ.

Import Qam.


Import Qaf Qab Qaa Qaj QG QJ.



Import Qah.





Import Qac.










Import Qku.



Import Qku.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qam.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import QnM QG QT QQ QJ.

Import Qb0 QN.





Import Qam.


Import QJ.






Import QcY.



Import QN QT QJ Qaf QU Qav.

Import Qaa QaN.

Import QN QU.

Import QQ.
Import QT.


Import QJ.

Import Qav.

Import alist.
Import panProps.
















Import Qan QG Qaj Qau.


Import QaN.

Import Qaa Qah.

Import QaN.

Import Qaf.

Import Qai.


Import QT QN QU Qav.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qdm Qb2.




Import QT QU Qav QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import Qku.






























Import QJ Qaf QN QT QQ Qah QeP Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QU QN QT QJ Qaf Qab QQ Qah Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QJ Qac.


Import Qah Qam QaB.

Import Qaa.

Import Qah.



Import Qab.







Import QQ QN QT QJ QU.
Import Qab Qaa.

Import QQ QN QT QJ QU Qab Qaa Qac Qah Qav.




Import QT QN QU.

Import QJ Qac.

Import QQ Qah Qaa.


Import Qam Qab Qaf.








Import QaB.

Import QG.



Import Qan.

Import Qaj QaN Qba.


Import Qai.


Import Qav.





Import Qau.


Import Qaz.

Import Qb4.




Import Qc0.






Import Qb0 Qb2.

Import Qdm Qdh Qej.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qba.












Import ZArith.











Import Classical.


Import QN QQ QJ QU.


Import Qan.

Import Qav.


Import QN.

Import Qav Qac.


Import Qab.

Import Qac.




Import Qah.

Import Qba Qah QQ QaB.
























Import QQ.



Import Qaf.



Import Qah.


Import QT QN QU Qav Qam QQ Qah.







Import Qam QaB Qah.



Import QU QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import QcB Qaj Qau Qai.








Import QG QJ Qaf Qab QQ QN QT QU Qac Qaj Qah Qaa.

Import Qai.



Import Qav Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaN Qai.

Import Qan QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qam QU Qab.











Import QQ QN QT QJ QU Qab Qaa.

Import Qav.

Import Qac.

Import Qaj QcB Qku QG.

Import Qau.


Import QcB.

Import QG Qai QJ Qaf Qaa Qaj Qau Qac QQ Qab QN QT QaN QU Qah.


Import Qku.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import Qav Qaf QG.
Import Qaj Qam.

Import Qah.

Import QcY.

















Import Qam.






Import Qau.


Import QT QN QU Qac.







Import QQ.

Import QJ.


Import Qav.


Import QU Qav QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.























Import QQ Qav.

Import Qab Qaa.

Import Qac.




Import QaB.















Import Qam QU QJ QT QN QQ Qac Qaa.


Import Qhq.


Import Qav.






Import Qah.


Import Qac.



Import Qac.





Import Qku.




Import QaN.



Import QT QQ QN QJ QU.





Import Qav.




Import QaN.


Import QN QT QJ Qah Qaa QQ Qab.

Import QQ.

Import Qku.








Import QQ.

Import Qku.








Import QaB.



Import Qku Qai QG Qaa Qaj QQ.


Import QaN.






Import Qku.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaB.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qac QU.



Import QaB.

Import Qah.



Import Qam Qaf Qab.





Import Qaz.















Import Qah Qau Qan Qaj QaN QQ Qai Qaf QJ QN QG.


Import QT Qah Qba Qaf QJ QN QG.



Import Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU.

Import Qba QG Qav Qam QQ.

Import Qaa Qc0 QG.

Import Qab Qaj QG.



Import Qau QU Qan.

Import Qab Qam.

Import Qan.



Import Qan.


Import QaN.

Import QaB.

Import Qav.

Import Qah.

Import Qb0.

Import Qb2.



Import Qdm Qdh Qej Qac.

Import Qaz.

Import Qb4.






Import Ast HostMemory.

Import QaB QT QU Qau Qan Qaj QQ Qab Qac QJ Qaa QN QG Qam.









Import QT QU QQ Qac QN.


Import QaB QT QU QQ Qab QJ Qac QN.
















Import Qb4.




Import Qaz.








Import QN QT.





Import QN QT QU QQ.

Import QJ Qaf Qai QG.


Import Qaa.

Import Qac.















Import QaB Qah.




Import Qab.

Import Qba Qan Qab.















Import QN QT QQ QU Qam.

Import QaB.

Import Qah.


Import Qaf QG Qau QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.


Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaN.


Import Qaa.

Import Qan.

Import Qam.








Import Qab Qaa.


Import Qah.






Import Qau Qaj.
















Import QN QT QU QQ.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB QnM.

Import QkF QeP Qb2.






Import Qaj Qau QQ.








Import QT QN QJ QU QQ.







Import Qaz.












Import QN QT QU.

Import Qav QQ.




Import QT QU QQ Qab Qac QJ QN.










Import QU QN QT.

Import QQ QJ.

Import QQ Qah.





Import QT QU QN QQ.

Import Qav QN QT.









Import Qac.


























Import Qaj Qau Qah.





Import QQ QG QN QT Qaj Qau QJ.

Import Qab Qaa Qac Qam QU Qah Qaf.







Import Qab.



Import Qaa Qai Qau QcB.




Import Qeo.


Import Qku QcY.




Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qba.

Import QG Qav QQ Qam Qaa.

Import Qc0.

Import Qab Qaj.

Import Qau Qan.



Import QaN.

Import QaB.

Import Qb0 Qb2.


Import Qdm Qdh Qej Qac Qaz Qb4.









































Import Qaf Qaa.






Import Qau.

Import Qku.











Import Qac.




Import Qaj QG.

Import Qan Qai.









Import QaB.





Import Qaz.







Import Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qau.

Import QN QJ Qaf.


Import QN QT QJ.

Import Qac.


Import QU.


Import Qab.







Import QJ.


Import QQ.



Import QN QT QJ Qaf.

Import QU.


Import QN QQ QJ QG Qaa Qaf.

Import QT QU.

Import Qav Qam.



Import QJ.







Import Qac.


Import QN QQ.













Import Qau Qaj.


Import Qac QN QT QJ Qaf QG Qam.


Import QaN Qaf QJ QN QG.

Import Qkm QaRT QaRa QvT.


Import QN QT QJ QU.

Import QG QQ.

Import Qab Qaj.

Import Qan.












Import QcB.



Import Qah QaN Qaf.





Import QG Qaj QQ Qab QT QN Qav Qac QcB QJ Qau QaB.

Import Qe6 Qeo.



Import Qaz.

Import QN QT QJ Qaf Qah QU.

Import Qba QG Qav Qam QQ.

Import Qaa Qc0.

Import Qab Qaj.

Import Qau Qan.






Import Qb0.















Import Qb7.












Import Qb4.




Import Qab.











































































Import QcY.





































Import QG QQ.

Import QN QT QJ QG.

Import QU.

Import Qaj QQ Qab QcB.


Import QN QJ QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa.

Import Qab Qaj.


Import Qau Qan.
Import QaN.

Import Qb2.
Import Qdm Qdh Qac.

Import Qb4.


























Import Qdh QaN.










Import QN QT QJ Qaf Qah QU.

Import Qba QG QQ.
Import Qab.

Import Qan.
Import Qdm Qdh Qej.


Import Qb7.




Import QN QT QJ Qaf QG Qam.

Import Qaf QU.



Import QaN.

Import QG.


Import QaN.


Import Qkm.

Import Qah Qai QJ Qaf QG QQ QN QT Qab Qaj QU.

Import Qau.

Import Qaa QaN.




Import QaN.



Import Qaa Qe6.

Import Qau.





Import Qxj.

Import Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qam.




Import QU Qah QJ Qaf Qab QQ QG QN QT Qam.

Import Qaj Qau Qaa QaN Qai.

Import Qeo QJ Qau.





Import Qaa.

Import Qaj Qau.







Import Qai.


Import QaN QaB Qaa.





Import Qah QN QQ QG Qaa QJ QU.



Import QQ QU Qac QJ QN QT Qav.


Import QQ.


Import Qac.





Import Qav.

Import QN QT Qah.




Import Qau Qaa Qac QJ Qaf QG QQ QN QT Qab QU Qaj Qai Qah.



Import Qan Qaz Qam.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qam.



Import QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.




Import Qah Qac.




Import QaB.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN Qav Qc0.

Import Qaa QU Qam Qah.


Import Qah.


Import Qah.






Import QU QaB QQ QJ QN QT.

Import QN QT QQ Qac QJ QaB QU.







Import Qkg QT Qah QU Qb7 Qan QaN QQ Qab QJ Qaa QN Qam QiK Qav.

Import Qav Qac.








Import Qah QQ QG QN QT QJ Qaf QU Qab Qaa.




Import QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz Qb7 Qan.



Import QU Qaa QQ QN QT Qaf QJ.










Import QU.





Import QG Qah Qam QJ.












Import Qaa Qab Qam Qah.



Import QZr.

Import Qah.







Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qaj Qaf.

Import QN QT Qam QaB Qaa QJ.


Import QQ Qav.

Import QaB.






Import QJ Qac.






Import Qaa Qah.










Import Qah.












Import Qan.











Import QG Qaa Qaf QJ QU QQ QN QT Qab Qau Qaj.

Import Qav.


Import Qac.

Import Qah.



Import Qan.


Import QG QJ Qaf QN QT Qav QU Qab Qam.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qam QU.

Import QQ.


Import QG Qan Qaj.





Import QU QaB QQ QJ QN QT.

Import Qac QN QJ Qaf.


Import QaN Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qba QQ Qaf QJ Qaa QG.

Import Qau Qaj Qaz Qb4 QQ.

Import QU.

Import QaB.


Import QU QJ Qaf.

Import Qam.

Import QT QQ Qab QN Qac.


Import Qaa QG.






Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qam Qab Qaa Qac Qah QU Qaj.




Import QG QaB.








Import QJ QQ QU Qab Qaj QN QT.

Import Qac Qah QaN Qam.



Import QcY QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaN QG Qaa.

Import HostMemory.

Import Qaf.


Import QT QN QU.

Import QaB QQ.

Import Qav.




Import QN.

Import Qam.


Import Qan.


Import Qav.


Import Qav.
Import Qam.


Import Qab Qaa.



















Import Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qba QG Qaa QQ QU.

Import Qah Qam.

Import Qav.

Import Qan.

Import QT QN QJ Qaf QG QQ Qaa QU.


Import Qan.

Import Qah.












Import Qam.

Import Qai.

Import Qaj Qau.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa QU.


Import QJ.



Import QN QJ Qaf Qaa QaN.







Import Qaf Qah.




Import Qam Qba Qab.

Import Qah.

Import QaN Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qaj Qau Qan.




Import Qah Qau Qaj QQ Qai Qaf QJ Qaa QN QG Qam.







Import Qab QQ QJ Qaf Qaa QU QN QT Qam.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab QU QN QT Qam Qah.






Import QJ Qaa Qah Qam.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qam.



Import QJ Qaa.














Import Qav QJ.



Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU Qav.


Import Qac QU Qab.
Import Parameters.




Import QJ.



Import Qab Qac.








Import QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac Qav.

Import Qc0 Qam QaB.







Import Qc0.





Import Qah Qam QaB.




Import list rich_list.

Import QJ QN QT QU.







Import Qan.

Import QT.

Import Qaa Qam.


Import QU.

Import QT QN QJ Qan QG Qaa QQ.

Import Qau.

Import Qai.


Import QaB QT QU QQ Qab Qac Qaf QJ Qaa Qam Qav.
Import QN.








Import FunctionalExtensionality PropExtensionality.


Import Qau.


Import QG QT QN QJ Qaf Qab QQ Qaj Qau Qai QU.





Import Qdm Qb2.
Import Qej Qdh Qac.

Import Qb4 Qaz.



Import QN QT Qaa.

Import QN QT QU QaB QQ.


Import Qav QaB QJ QU.

Import Qam QG QJ Qaf Qav Qc0 Qab.


Import Qaz Qb4.






Import Qb4 Qba Qah QG Qaf QJ QQ QT QN Qaa Qaz Qau Qaj.

Import Qaz.

Import QT Qah Qba QQ Qaf QJ Qaa QN QG Qc0 Qam Qav.





Import QZr.

Import QZr.


Import QU Qac.


Import QZr.




Import QaB0 QYT.


Import Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.

Import Qau QT.

Import QaN.

Import Qam.

Import Qkg.

Import QiK QpB.



Import QeP QaB.



Import QZ3 Qb7.

Import Qah Qba QiK.

Import Qb4.

Import Qdh Qb2.









Import Qb4.


Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qaf Qai QaN Qam Qdh Qb0 Qb7.

Import Qac.

Import QiK QaB.

Import Qb7 Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaB.







Import Qb7 Qan QG QJ Qaa QaN Qai QU QN QT QQ Qaj Qaf Qab.









Import QiK Qb7.

Import QT QN QJ Qb0 Qab QQ Qai Qam Qaa QG.

Import QaN Qah.



Import Qam.


Import QN QT QU QQ Qab QG QJ Qam Qav.

Import Qb0.

Import Qaa Qac QaN.

Import Qai QiK Qb7.

Import QaaC QpZ.



Import QpZ Qb0 QQn Qav.





Import QpZ QQn Qb0 Qb7.

Import Qah Qba.



Import Qam Qb7 QaB Qav Qc0 Qai.





Import QpZ QQn Qb0.

Import QJe QZ3.



Import QaJk.

Import QSO.




Import Qb7 QG Qdm Qb2 Qdh Qb4 Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz.

Import Qlz.



Import Qah Qqh Qb0 QG QQ QN QT QJ QaN Qai Qab Qaa.

Import Qdm Qdh Qej Qaf.

Import QaB.

Import Qb2.

Import Qlz Qqh.

Import QaaC.

Import Qdm QaaC.
Import QaCP QbKE QJe.


Import Qlz QaN QvY.


Import Qb7 QZ3.


Import Qdm Qej Qac.

Import Qdh QaN Qai.


Import Qb7.
Import QZ3 QpB QJO Qtp QvY.





Import QGI.


Import QJO Qtp QvY.


Import Qb4 Qaz.


Import QaJk.

Import QGI.

Import QSO QJO QpZ.

Import QpZ QGI QSO QpB QJ Qaf QG QU QN QT QQ Qab Qaa Qaj Qau Qkg Qaz Qam Qai Qan Qb0 Qb4.

Import QaN QQn.

Import List.

Import QpZ Qb7 QJ Qaf QG QQ Qab Qaa Qai Qam Qb0 Qac QiK.

Import QJO Qdm Qb2 Qaz QvY QN QT.

Import Qqh QvY Qlz Qc0 QG QaN Qav.

Import Qaz QU Qac QN QT QJ Qaf QQ QG.

Import QaB.

Import QT QU QJ QQ Qaj Qab.

Import Qaz.


Import QSO.



Import QG QJ Qaa QU Qam Qkg Qan QaN Qai QQ QN QT Qau Qaj Qab.


Import QaN QQn Qb0.

Import Qaf.



Import QbHj Qb4.

Import QJe Qau Qaj.


Import Qah QaN.



Import Qba Qah Qaa Qb4.

Import QSO QGI.

Import QaB Qafj Qah Qau QKS QGI Qan Qaj QaN Qba QQ Qab Qai QJ Qqh Qaa QG Qam.

Import QJe.

Import Qb0.

Import Q5Y.

Import QN QT QJ QQ QG Qab Qaa Qqh Qb0.

Import Qlz Qdm Qb2 QpZ QiK QvY Qb7 QaN Qai Qac Qaa Qaf QaB Qav Qc0.




Import Qab Qam.









Import Qab.


Import QT QN QJ Qaf Qan QG Qaa QQ QU.

Import Qah.


Import Qam.

Import Qab.


Import Qba Qah Qaf.

Import QaB QT QQ Qab Qaf QJ Qac QN Qam.


Import Qba Qaa Qah.





Import QSO.

Import QcB Qam.

Import Qb0 Qab QU.


Import Qav.

Import Qqh Qah.


Import Qb0.

Import QaB.

Import Qb0 QaN.


Import QcB.


Import QN QT Qaf QJ QG Qba.



Import Qai QQ Qab QaN QU.

Import Qah.

Import Qaa QaB.

Import Qav.

Import Qqh.

Import QN QT QJ Qaf QG QQ Qam Qav QcB.

Import QaB Qb0 Qaa QU Qaj Qau Qan QT QN.

Import QaB.


Import QT QN QaB QQ.


Import QJ Qah Qam Qav.

Import QG Qam.

Import Qaf.

Import Qba Qaa QJ Qaf QG QT QN QU.


Import Qan Qaj.

Import Qb4 Qah Qba.

Import Qan6 Q5Y Qafj QKS.

Import Qaxa.

Import Qdm Qdh Qej QcB Qai.












Import Qav.












Import Qam QvY Qc0 Qac.

Import Qdh Qdm Qb2 QU QaB Qac Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.

Import Qb7 Qau.

Import Qav.






Import QSO.

Import QJ.

Import Qav.

Import QpZ.


Import QLf.
Import Qdh Qav.
Import Qdm QaN Qb2.
Import QUZ.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Lemma YX8 {F}(u v:state 64 F)args:
panSem.code u=Yi ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z /\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
Yyx args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

 



 



 
End Qagm.

Module QbTO.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs Qav QcG.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QKr.





Import Qmy QaG Qk2 Qtl.
Import Qbf Qh6.
Import Qc5Z Qckr.

Import QbKH QcbC.
Import QbKA QfW QfN QcbA.
Import Qcs.
Import QbbT.
Import Qx0 QfL Qe2 QlY QcbB.

 
Theorem YjDt input ctxt s0 k sys result fin lower bo off target ret owner tab stop(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaG(w2n stop)(globals result) ->
YrV result owner tab stop ->YayU sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->
exists ready last,reached body sys YkT ready /\evaluate(YkT,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w /\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap(hp & H & Bound & Cap)Row
(lookup & codefin & cv & At & Code & Key & Done & Keep)XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnH body=true)At));exact Name).
pose proof(YaN _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(YfcV _ start sys lookup lower bo(proj2(proj2 lookup_workspace_sites))M(Yad _ _ _ D)U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia)G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
destruct(Keep hp H Cap)as(next & New & Sizes & Ts & Dom & _ & Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:YrV lookup owner tab stop).
{ apply(YciI result lookup owner tab stop Row Ts Dom);unfold Yj.
- apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt hp);lia).
pose proof(Yeix lookup codefin next owner tab stop buf cv a(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)
New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as W.
pose proof(XBuf _ _ _ At(proj1(Live _ _(reached_root _ _))))as XB.
pose proof(Yeix lookup codefin next owner tab stop buf cv x(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)
New(proj2 Sizes)Look ltac:(lia)Gap ltac:(lia) (proj1(Live _ _(reached_root _ _)))ltac:(lia)ltac:(lia)ltac:(lia)Code)as WX.
destruct Done as(ready & finish & Visit & Eq & Tail & Frame & Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(Yl ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(Yl ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.

Theorem YhLJ input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaG(w2n stop)(globals st) ->
YrV st owner tab stop ->Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->Yc6M en bo owner tab gb gn) ->
YA gb gn x ->w2n x+8<=w2n bo ->w2n YF<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(YoL _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- change(memory(Yl last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(YkSg en fin bo owner tab gb gn val x Me(Own en MarkAt Entry Key)XGap Mark)as W.
assert(Ce:YaG(w2n stop)(globals en))by(change(YaG(w2n stop)(globals(Yl en)));now rewrite Entry).
pose proof(YdFF(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaG(w2n stop)(globals before))by(change(YaG(w2n stop)(globals(Yl before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
pose proof(Qaa.Yn _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaN _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")YnH body=true)Here));exact Name).
destruct(YfcV after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yad _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
pose proof(XNib _ _ _ Here(proj1(proj2(Live _ _(reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D(Qaa.Yn _ _ _ _ _ _ Sys Here)H Cap ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(YjH before done_ x rv(YN _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.

Theorem Yhfj input ctxt s0 k sys fin lower bo off ret gb gn(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->Yfcw sys lower bo gb gn ->
YA gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n YF<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->
exists ready last,reached body sys YkT ready /\evaluate(YkT,ready)=(Some(panSem.Return ret),last) /\
Yl fin=Yl last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w /\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(Yj0g sys lower bo gb gn OwnG)as Own.
destruct(YluM input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)
as(st & last & rv & target & At & Read & Cut & Addr & Fresh & (owner & tab & stop & Row & Old & Gap & Credit & Base & Prefix) & result & Exit & Carry).
destruct(YgnK input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time)Name Small Old Gap Credit Row Addr Read
(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast & Word).
pose proof(YhLJ input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time)Name Old Gap Credit Row Addr Read
(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix)XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yhk block_lookup_tail st last(w2n stop)rv(YN _ _(YN _ _(proj1 M)_ _ Sys)_ _ At)eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:YrV result owner tab stop)by(change(YrV(Yl result)owner tab stop);now rewrite Exit).
assert(Cr:YaG(w2n stop)(globals result))by(change(YaG(w2n stop)(globals(Yl result)));now rewrite Exit).
destruct(YjDt input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)
as(ready & finish & Visit & Tail & Frame & Clock & End & EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(Yl result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(Yl result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End QbTO.

Module QbTP.

Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaQ QaE Qaa Qac.

Import QcY.

Import Qam QQ Qab.


Import QaN.

Import QU.

Import QaE QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai Qfg Qam Qac.



Import QT Qai Qfg Qaf QJ Qac QN QG.

Import QcY Qeo QQ Qaj Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qan Qaj QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qby Qam.

Import QaE.
Import Parameters.
Import extra.

Import Qac.

Import Qfg QcY Qeo.

Import Qaa Qah QaE Qau.



Import Qe6.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai QcY.

Import Qac.


Import QG Qaf QJ Qaa QaE QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import Qfm.


Import Qeo.


Import QG QT QN QQ QaE QaQ QJ Qaf Qaa Qac QaB Qam QU.


Import Qab.

Import QaG.






Import Qai.

Import Qeo Qku QcY Qaj Qau QaN.


Import Qku Qeo QG Qai Qaj Qau QQ QT QN.

Import QT QN QU QaE QaQ QJ Qac.

Import QQ Qah Qad Qaa.



Import Qam Qab Qaf.










Import Qai QG Qaf Qau Qaj.


Import QcY Qku QcB.





Import QaN.




Import QwP Qfm Qaeu.

Import Qeo Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qx5 QwD Qfg QcY Qxd Qku Qi1 Qkq Qkx QG QnM QkF QeP Qb2 QcB Qau Qaj QQ QT QN QJ.


Import Qe6 Qaa.


Import Qeo QG QQ QT QN QJ Qau Qaj QU Qaa Qac Qai QaQ Qaf Qah.

Import QaE QaQ.

Import Qfm.

Import Relations.

Import Qai QaN QU QaE Qaa Qab QaQ.
Import QwP.

Import QcY.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ.

Import Qac.

Import QaE.

Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import QJ.

Import Qam.


Import Qaf Qab Qaa Qaj QG QJ.


Import Qad.

Import Qah Qar.





Import Qac.










Import Qku.



Import Qku.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qam.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import QnM QG QT QQ QJ.

Import Qb0 QN.





Import Qam.


Import QJ.






Import QcY.



Import QN QT QJ Qaf QU.

Import Qaa QaN.

Import QN QU.

Import QQ.
Import QT.


Import QJ.


Import alist.
Import panProps.
















Import Qan QG Qaj Qau.


Import QaN.

Import Qaa Qah.

Import QaN.

Import Qaf.

Import Qai.


Import QT QN QU.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qdm Qb2.


Import QaQ.


Import QT QU QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import Qku.









Import Qad.





















Import QaE QJ Qaf QN QT QQ Qah QeP Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QaE QU QN QT QJ Qaf Qab QQ Qah Qad Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QaE QaQ QJ Qac.


Import Qah Qam QaB.

Import Qaa.

Import Qah.


Import Qad.

Import Qab.







Import QaE QQ Qad QN QT QJ QU.
Import Qab Qaa.

Import QaE QQ Qad QN QT QJ QU Qab Qaa Qac Qah.




Import QT QN QU.

Import QaE QaQ QJ Qac.

Import QQ Qah Qad Qaa.


Import Qam Qab Qaf.








Import QaB.

Import QG.



Import Qan.

Import Qaj QaN Qba.

Import Qcs.

Import Qai.

Import QaG.






Import Qau.


Import Qbn Qaz.

Import Qb4 Qby.


Import Qbm Qaq.

Import Qbb Qar.







Import Qb0 Qb2.

Import Qck Qdm Qdh Qej Qfy.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qba.

Import QiO.











Import ZArith.










Import Qad.

Import Classical.


Import QN QQ QJ QU QaG.

Import Qbb.

Import Qby Qan.


Import Qbb Qby.

Import QN Qby.

Import Qar Qaq Qac.


Import Qab.

Import Qac.

Import Qar Qbn QaG.



Import Qah QaG.

Import Qba Qah QQ QaB.

Import Qbm.

Import Qaq.








Import Qbm.














Import QQ.

Import Qad.


Import Qaf.



Import Qah.


Import QT QN QU QaE Qam QQ Qah.







Import Qam QaB Qah.



Import QU QaE QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import QcB Qaj Qau Qai.





Import Qad.



Import QG QJ Qaf Qab QQ QN QT QU Qac QaE Qaj Qah Qaa QaQ.

Import QaE.
Import Qai.



Import Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaN Qai.

Import Qan QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qam QU Qab.



Import QaE.








Import QaE QQ Qad QN QT QJ QU Qab Qaa.

Import Qar.

Import Qac.

Import QaQ Qaj QcB Qku QG.

Import Qad Qau.


Import QcB.

Import QG Qai QJ Qaf Qaa Qaj Qau Qac QQ Qab QN QT QaQ QaN QU QaE Qah.


Import Qku.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import QaQ Qaf QG.
Import Qaj Qam.

Import Qah.

Import QcY.






Import Qad.











Import Qam.






Import Qau.


Import QT QN QU Qac.







Import QQ.

Import QJ.




Import Qad QU Qaq QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.




Import Qaq.









Import Qaq Qad.

Import QaE.




Import Qbb QaG.





Import QQ.

Import Qab Qaa.

Import Qac.




Import QaB.





Import QaE.










Import Qam QU QJ QT QN QQ Qac Qaa.


Import Qhq.








Import Qah.


Import Qac.



Import Qac.



Import Qad.


Import Qku.




Import QaN.



Import QT QQ QN QaE QJ QU.









Import QaN.


Import QN QT QJ Qah QaE Qaa QQ Qab.

Import QQ.

Import Qku QaE.



Import Qad.





Import QQ Qaq Qad.

Import Qku.

Import Qaq.







Import QaB.



Import Qku Qai QG Qaa Qaj QQ.


Import QaN.






Import Qku.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaB.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qad Qac QU Qaq.



Import QaB.

Import Qah.


Import Qaq.

Import Qam Qaf Qab.





Import Qaz.

Import Qbn.


Import QaG.

Import Qar Qbm.






Import Qbb.




Import Qbb Qbn QaG Qaq Qar Qad Qbm.

Import Qah Qau Qan Qaj QaN QQ Qcs Qai Qaf QJ QaG QN QG Qad.
Import Qaq.

Import QT Qah Qba Qcs Qaf QJ QiO QN QG.


Import Qbb.

Import Qbn Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU Qby.

Import Qba QG Qam QQ.

Import Qaa QG Qad.

Import Qab Qaj Qbb QG.



Import Qau QU Qan.

Import Qab Qam.

Import Qan.



Import Qan.


Import QaN.

Import QaB.


Import Qah.

Import Qb0.

Import Qb2.



Import Qck Qdm Qdh Qej Qac.

Import Qaz.

Import Qar Qb4 Qfy.


Import Qbm.



Import Qaq QaG.

Import Ast HostMemory.

Import QaB QT QU Qau Qan Qaj QQ Qab Qac QJ Qaa QaG QN QG Qad Qam.


Import Qar Qaq QaE.

Import Qbb Qbm QaG.





Import Qbb.

Import Qbb QT QU QQ Qac QaG QN Qaq Qar Qad Qbm.


Import QaB QT QU QQ Qab QJ Qac QaG QN.


Import Qaq.

Import Qbn.

Import Qbm.


Import Qbm.



Import QaG.




Import Qcs.



Import Qb4.




Import QaG Qaz.








Import QN QT Qbb QaG Qar Qaq Qad.





Import QN QT QU QQ Qad.

Import QJ Qaf Qai QG.


Import Qaa Qad.

Import Qac.








Import Qaq.







Import QaB Qah.


Import Qbb.


Import Qab.

Import Qba Qan Qab.




Import QiO Qcs.






Import Qaq.

Import QaG.




Import QN QT Qad QQ QU Qam.

Import QaB.

Import Qah.


Import Qaf QG Qau QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.

Import QaQ.

Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaN.


Import Qaa Qad.

Import Qan.

Import Qam.








Import Qab Qaa.


Import Qah.






Import Qau Qaj.
















Import QN QT QU QQ QaE.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB QnM.

Import QkF QeP Qb2.






Import Qaj Qau QQ.








Import QT QN QJ QU QaE QQ.






Import Qaq.

Import Qaq Qbm QaG Qaz.


Import Qaq.







Import Qad.



Import QN QT QU.

Import QQ.

Import Qad QaG Qar.


Import Qaq.

Import QT QU Qck QQ Qab Qbn Qac QJ QaG QN Qaq Qad.

Import Qbb Qbm.


Import Qaq QaG.


Import Qad.




Import Qad.

Import QU QN QT.

Import QQ QJ.

Import QQ Qah.




Import Qad.

Import QT QU QN QQ.

Import Qad QN QT.









Import Qac.




Import Qaq.






Import Qar QaG.







Import Qaq.









Import Qaj Qau Qah.





Import QQ QG QN QT Qaj Qau QJ Qad.

Import Qab Qaa Qac Qam QU Qah QaE Qaf Qar.


Import Qaq.





Import Qab.



Import Qaa Qai Qau QcB.




Import Qeo.


Import Qku QcY.



Import Qbn Qck Qfy.

Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qby Qba.

Import QG QQ Qam Qaa.

Import Qad.

Import Qab Qaj Qbb.

Import Qau Qan.



Import QaN.

Import QaB.

Import Qb0 Qb2.

Import Qck.

Import Qdm Qdh Qej Qac Qaz Qar Qb4.

Import Qfy Qaq.

Import Qbn Qbm.

Import Qcs.



Import QaG.
































Import QaQ.



Import Qaf Qaa.






Import Qau.

Import Qku.



Import QaE.








Import Qbb Qac QaG Qaq Qar Qad Qbm.




Import Qaj QG.

Import Qan Qai.








Import Qar Qaq QaE.

Import QaB.





Import Qaz.







Import QaG Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qau.

Import QN QJ Qaf.


Import QN QT QJ.

Import Qac.


Import QU.


Import Qab.

Import QaG.

Import Qaq QaG.



Import QaE.


Import QJ.


Import QQ.



Import QN QT QJ Qaf.

Import QU.


Import QN QQ QJ QG Qaa Qad Qaf.

Import QT QU.

Import Qam.



Import QJ.







Import Qac.


Import QN QQ.

Import Qbn.


Import QaG Qad.

Import Qaq.




Import QaE.




Import Qau Qaj.


Import Qac QN QT QJ Qaf QaQ QG Qam.


Import QaN QaQ Qaf QJ QN QG.

Import Qkm QaRT QaRa QvT.

Import QaQ.
Import QN QT QJ QU.

Import QG QQ.

Import Qab Qaj.

Import Qan.












Import QcB.



Import Qah QaN Qaf.

Import Qad.


Import QaE.


Import QG Qaj QQ Qab QaQ QT QN Qac QcB QJ Qau QaB.

Import Qe6 Qeo.



Import QaQ.
Import Qaz.

Import QN QT QJ Qaf Qah QU Qby.

Import Qba QG Qam QQ.

Import Qaa Qad.

Import Qab Qaj Qbb.

Import Qau Qan.






Import Qb0.


Import Qaq.










Import QaE.



Import Qb7.












Import Qb4.




Import Qab QaE.








Import Qbn.


Import Qbn.


Import Qar Qad.



Import QaG.



Import QaE.


Import Qbn.

Import Qbn Qaq.



Import Qcs.

















Import Qar Qbm.






Import QaQ.



Import QaE.

























Import QcY.





































Import QG QQ.

Import QN QT QJ QaQ QG.

Import QU.

Import Qaj QQ Qab QcB.


Import QN QJ QaQ QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa Qad.

Import Qab Qaj Qbb.


Import Qau Qan.
Import QaN.

Import Qb2.
Import Qdm Qdh Qac.

Import Qar Qb4.


Import Qbn.
























Import Qdh QaN.





Import Qbn.



Import Qbn.


Import QN QT QJ Qaf Qah QU.

Import Qba QG QQ.
Import Qab.

Import Qan.
Import Qdm Qdh Qej.


Import Qb7.




Import QN QT QJ Qaf QaQ QG Qam.

Import Qaf QU.



Import QaN.

Import QG.


Import QaN.


Import Qkm.

Import QaQ Qah Qai QJ Qaf QG QQ QN QT Qab Qad Qaj QU.

Import Qau.

Import Qaa QaN.



Import Qar QaG.

Import QaN QaE.



Import Qaa Qe6.

Import Qau.


Import QaG.



Import Qxj.

Import QaE Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qam.

Import Qad QfG Qaq.

Import QaE.


Import QU Qah QJ Qaf Qab QQ QG QN QT Qam.

Import QaE Qaj Qau Qaa QaN Qai.

Import QaQ Qeo QJ Qau.





Import Qaa.

Import Qby Qaj Qau.


Import QaE.





Import Qai.


Import QaN QaB Qaa.

Import Qad QaE.




Import Qah QN QQ QG Qaa QJ QU.



Import QaG QQ Qar Qad QU Qac QJ QN QT QaE.


Import QQ.


Import Qac.






Import QN QT Qah.




Import Qau QaG QfG Qaq Qad QaE Qaa Qac QJ Qaf QG QQ QN QT Qab QaQ QU Qaj Qai Qah.



Import Qan Qaz QaE Qam.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qam.



Import Qar Qaq Qad Qbn Qbm Qbb QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.


Import QaG.

Import QfG.

Import Qah Qac.




Import QaB.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN.

Import Qaa QU Qam Qah.

Import QaE.

Import Qah.


Import Qah.

Import Qar Qaq.

Import Qad.




Import Qar Qaq QU QaB Qad QQ QJ QN QT.

Import QN QT Qad QQ Qac QJ Qar Qaq QaB QU.



Import QaG.

Import Qaq Qar Qad.

Import Qbm.


Import Qkg QT Qah QU Qb7 Qan QaN QQ Qab QJ Qaa QN Qaq Qar Qad Qam QiK.

Import QaG Qar Qac Qaq.



Import QaG.





Import Qar Qaq Qah QQ QG QN QT QJ Qaf QU Qad Qab Qaa.

Import QaG.



Import Qar QaG Qaq Qad QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz Qb7 Qck Qan.

Import Qar Qbn Qmu Qaq Qad.

Import QaG.

Import Qbm QU Qaa QQ QN QT Qaf QJ.

Import Qbb Qbm.









Import QaG Qbm Qad Qaq Qar QU.

Import Qbn.

Import Qbb.



Import QG Qah Qam QJ Qar.


Import Qbb.


Import Qar.

Import QaG.





Import QaG.


Import Qaa Qab Qam Qah.



Import QZr.

Import Qah.



Import QfG Qaq Qad.




Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qaj Qaf.

Import QN QT Qam QaB Qad Qaa QJ.


Import QQ Qad.

Import QaB.






Import QJ Qac.






Import Qaa Qah.

Import Qaq.









Import Qah.








Import Qbb Qaq Qar QaG Qad Qbm.




Import Qan.








Import Qar.

Import Qar.


Import Qad QG Qaa Qaf QJ QU QQ QN QT Qab Qau Qaj.


Import Qar Qaq.

Import Qac.

Import Qah.



Import Qan.


Import QG QJ Qaf QN QT QU Qab Qam.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qam Qad QU.

Import QQ.


Import QG Qan Qaj.





Import Qar Qaq QU QaB Qad QQ QJ QN QT.

Import QaG Qac QN QJ Qaf.

Import Qbm.

Import QaN Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qba QQ Qaf QJ Qaa QG Qby Qad.

Import Qau Qaj Qaz Qb4 QQ Qaq Qar.

Import QU.

Import QaB.


Import QU QJ Qaf.

Import Qam.

Import QT QQ Qab QN Qac Qaq.


Import Qaa QG Qad.


Import QaG Qaq Qar Qbn.



Import Qar Qaq Qad.

Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qam Qab Qaa Qac Qad Qah QU Qaj.




Import QG QaB Qaq.








Import QJ QQ QfG Qaq Qad QU Qab Qaj QN QT.

Import Qac Qah QaN Qam.



Import QcY QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaN QG Qaa Qad.

Import HostMemory.

Import Qad Qaf.


Import QT QN QU.

Import QaB QQ.





Import QN.

Import Qam.


Import Qan.




Import Qam.


Import Qab Qaa.

Import QaG.








Import Qaq Qar.

Import QfG.

Import Qbm.




Import QaG Qar.




Import Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbm Qbn Qbb Qar Qaq Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qba Qcs Qad QG Qaa QQ QU.

Import QiO Qah Qam.


Import Qan.

Import QT QN QJ Qaf QG QQ Qaa Qad QU.


Import Qan.

Import Qah.






Import Qcs QiO.

Import Qcs.

Import Qcs.




Import Qam.

Import Qai.

Import QaQ Qaj Qad Qau.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa Qad QU.


Import QJ.



Import QN QJ Qaf Qaa QaN.







Import Qaf Qah.

Import Qbb.



Import Qam Qby QaQ Qba Qcs Qab.

Import Qah.

Import Qcs QaN Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qaj Qau Qad Qan.

Import Qcs.



Import Qah Qau Qaj QQ Qcs Qai Qaf QJ Qaa QN Qad QG Qam.







Import Qab QQ Qbb QJ Qaf Qaa QU QN QT Qad Qaq Qam.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab Qad QU QN QT Qam Qah.






Import QJ Qaa Qah Qam.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qam.



Import Qad QJ Qaa.














Import Qad QJ.

Import Qar.


Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU.


Import Qac QU Qab Qad.
Import Parameters.




Import QJ.



Import Qab Qac.







Import QaG.

Import Qbm QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN Qad.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac.

Import Qam QaB.




Import Qad.








Import Qah Qam QaB.




Import list rich_list.

Import QJ QN QT QU.







Import Qan.

Import QT.

Import Qaa Qam.


Import QU.

Import QT QN QJ Qan QG Qaa QQ.

Import Qau.

Import Qai.


Import QaB QT QU QQ Qab Qac Qaf QJ Qaa Qad Qam.
Import QN.








Import FunctionalExtensionality PropExtensionality.


Import Qau.


Import QG QT QN QJ Qaf Qab QQ Qaj Qau Qai QU QaQ.





Import Qdm Qb2.
Import Qej Qdh Qac.

Import Qb4 Qaz.

Import Qfy.


Import QN QT Qaa.

Import QN QT QU QaB QQ.

Import Qad.

Import QaB QJ QU.

Import Qam QG QJ Qaf Qab.


Import Qaz Qb4.



Import Qck Qfy Qbn.



Import Qb4 Qba Qah QG Qaf QJ QQ QT QN Qaa Qaz Qby Qau Qaj QaG.

Import Qbb Qaz.

Import QT Qah Qba QQ Qaf QJ Qaa QN QG Qby Qad Qam.

Import QaG.




Import QZr.

Import QZr.


Import Qbm Qar Qad QU Qac.


Import QZr.




Import QaB0 QYT.


Import Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbm Qbn Qbb Qar Qaq Qaz Qac QU Qab.

Import Qau QT.

Import QaN.

Import Qam.

Import Qkg.

Import QiK QpB.



Import QeP QaB.



Import QZ3 Qb7.

Import Qah Qba QiK.

Import Qb4.

Import Qdh Qb2 Qly.









Import Qb4.


Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qaf Qai QaN Qam Qdh Qb0 Qb7 Qad.

Import Qac.

Import QiK QaB.

Import Qb7 Qam QG QN QT QJ Qaf QQ Qab Qaa Qai Qad QaB.







Import Qb7 Qan Qad QG QJ Qaa QaN Qai QU QN QT QQ Qaj Qaf Qab.








Import QiK Qb7 Qck.

Import QT QN QJ Qb0 Qab QQ Qai Qam Qaa QG.

Import QaN Qah.



Import Qam.


Import Qad QN QT QU QQ Qab QG QJ Qam.

Import Qb0.

Import Qaa Qac QaN.

Import Qai Qly QiK Qb7.

Import QaaC QpZ.



Import QpZ Qb0 QQn.




Import Qly.

Import QpZ Qly QQn Qb0 Qb7.

Import Qah Qba.



Import Qam Qb7 QaB Qai.





Import QpZ QQn Qb0.

Import QJe QZ3.



Import QaJk.

Import QSO.




Import Qb7 Qck QG Qdm Qb2 Qdh Qb4 Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz.

Import Qlz.



Import Qah Qqh Qb0 QG QQ QN QT QJ QaN Qai Qab Qaa.

Import Qdm Qdh Qej Qaf.

Import QaB.

Import Qb2.

Import Qlz Qqh.

Import QaaC.

Import Qdm QaaC.
Import QaCP QbKE QJe.


Import Qlz QaN QvY.


Import Qb7 QZ3.


Import Qly Qar Qbb.
Import Qdm Qej Qac.

Import Qdh QaN Qai.


Import Qb7 Qck.
Import QZ3 QpB QJO Qtp QvY.





Import QGI.


Import QJO Qtp QvY.


Import Qb4 Qaz.


Import QaJk.

Import QGI.

Import QSO QJO QpZ.

Import QpZ QGI QSO QpB QJ Qaf QG QU QN QT QQ Qab Qaa Qaj Qau Qkg Qaz Qaq Qad Qam Qai Qan QaE Qb0 Qb4.

Import QaN QQn.

Import Qar.
Import List.

Import QpZ Qb7 Qaq Qar Qad QJ Qaf QG QQ Qab Qaa Qai Qam Qb0 Qac QiK.

Import QJO Qdm Qb2 Qly Qaz QvY QN QT.

Import Qqh QvY Qlz QG QaN.

Import Qar Qbm Qbn Qbb Qaz QU Qac QN QT QJ Qaf QQ QG Qad Qaq.

Import QaB.

Import Qbn Qbm Qar QaG Qbb Qad Qaq Qfy Qck QT QU QJ QQ Qaj Qab.

Import Qbn Qar Qaz QaG Qaq.

Import QaG.

Import QSO Qly.



Import QG QJ Qaa QU Qam Qkg Qan QaN Qai QQ QN QT Qau Qaj Qab Qad.


Import QaN QQn Qb0.

Import Qaf.



Import QbHj Qb4.

Import QJe Qau Qaj.


Import Qah QaN.



Import Qba Qah Qaa Qb4.

Import QSO QGI.

Import QaB Qafj Qah Qau QKS QGI Qan Qaj QaN Qba QQ Qab Qai QJ Qqh Qaa QG Qby Qad Qam.

Import QJe.

Import Qb0.

Import Q5Y.

Import QN QT QJ QQ QG Qab Qaa Qqh Qb0.

Import Qlz Qdm Qb2 QpZ Qly QiK QvY Qb7 QaN Qai Qac Qaa Qaf Qad QaB.




Import Qab Qam.







Import Qby.


Import Qab.


Import QT QN QJ Qaf Qan Qad QG Qaa QQ QU.

Import Qah.


Import Qam.

Import Qab.


Import Qba Qby Qah Qaf.

Import QaB QT QQ Qab Qaf QJ Qac QN Qad Qam.


Import Qba Qaa Qah.





Import QSO.

Import QcB Qam.

Import Qad Qb0 Qab QU.



Import Qqh Qah.


Import Qb0.

Import QaB.

Import Qb0 QaN.


Import QcB.


Import QN QT Qaf QJ QG Qba.



Import Qai QQ Qab QaN QU Qad.

Import Qah.

Import Qaa QaB.


Import Qqh.

Import QN QT QJ Qaf QG QQ Qam QcB.

Import QaB Qb0 Qaa QU Qaj Qau Qan QT QN.

Import QaB.


Import QT QN Qad QaB QQ.


Import QJ Qah Qam.

Import QiO QG Qam.

Import Qcs Qaf.

Import Qba Qaa QJ Qaf QG QT QN QU.


Import Qan Qad Qaj.

Import Qb4 Qah Qby Qcs QiO Qba.

Import Qan6 Q5Y Qafj QKS.

Import Qaxa.

Import Qbn Qck QaG Qdm Qdh Qej QcB Qai Qaq.















Import QaG.


Import QaG.

Import QaG.






Import Qam QvY Qac.

Import Qdh Qdm Qb2 QaQ QU QaB Qac Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.

Import Qb7 Qau.

Import QfG.




Import QaE.


Import QSO Qly Qar.

Import QJ.


Import QpZ.

Import Qdm Qdh.
Import QLf.

Import Qdh.
Import Qdm QaN Qb2.
Import QUZ.


Import QbKH.

Import Qcs.


Import Qmu.

Import Qbn.

Import Qaq.
Import Qagm QbTO QbKH.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Lemma Yf4w(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):
YhA first bo arr pl rows n bs ws s ->Yk4 s bs bo ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->
forall owner,Yo s owner ->Yeq4 s owner bo(YE bs)(w2n bo-w2n(YE bs)).
Proof.
intros(Ms & [O C] & Ptr & RowsR)Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG & _) & _ & Ix & _).
destruct Ix as(h & log & buf & items & r & Hh & _ & _ & _ & _ & _ & Bl & Gr & ND & Bounds & _).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(Ybg s bs _ _ YaC Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & r0 & post & -> & Slot & Width & Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(Y2c _ _ _ _ Gr)r0 In0)as(Ready & Sep).
assert(OwnBs:YB9 bs pl rows n log bo arr buf bs 80)by(unfold YB9,Ybp;tauto).
assert(OwnBo:YB9 bs pl rows n log bo arr buf bo 72)
by(unfold YB9,Ybp,journal_output_regions,YJu;tauto).
destruct(Bounds _ _ OwnBs)as(Lo & _ & Hi);destruct(Bounds _ _ OwnBo)as(BLo & _ & _).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(YeZ _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(YeZ _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.

 
Lemma YjwD(before sys:state 64 HostMemory.HostMemory)(x:word 64):
panSem.code before=Yi ->reached YoP before body sys ->YdtT before x ->
w2n YF<=w2n x /\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp & _ & Nib & Sk & _).
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(Yn _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(Yam _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key YaD YsQ YoP=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(Yn _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(Yam _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key Ydm YoP=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.

 





 



 
End QbTP.

Module QbYZ.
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
Import lemmas.
Import alignment.
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qai QZ QN QT QJ Qaf Qah QU QG QQ Qaj QY Qb2 Qac Qaz QgF Qir QpZ QvY QaQ QfG QaE QSO QqW Qalw QcJR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QOo.
Theorem YgdL input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
YhA first bo arr pl rows n bs ws sys ->Yk4 sys bs bo ->memory sys x=memory first x ->
 
w2n(YE bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,YgB pl bo a ->memory t a=memory s a) ->
YOh sys fin rv bs pl rows n bo arr ws ->
 
YOr start sys lower(bo+n2w 24)%w ->YOr start sys lower x ->
(exists ready last,reached body sys YkT ready /\evaluate(YkT,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w /\memory ready x=memory sys x) ->
YhA first bo arr pl rows n bs ws fin /\Yk4 fin bs bo /\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready & last & R & Tail & Frame & Clock & Prefix & PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof G as(Ms & [O C] & Ptr & Rows).
destruct(YaWp input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))
as(Cz & Count & RowsF0 & IKeep).
pose proof(YeGu start sys lower _(YN _ _(proj1 M)_ _ Sys)CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev)24 ltac:(lia)))as L24.
pose proof(YeGu start sys lower _(YN _ _(proj1 M)_ _ Sys)CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1 & buf1 & bs1 & tab1 & _ & _ & _ & BA & _);exact BA).
pose proof(YN _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")YnH body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(YfWm input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite Yq by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in *;lia);lia)L24)as K24.
pose proof(YfWm input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(Yl fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(Yl fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(Ylur sys fin bs bo arr KeyBo BoTop(fun _=>RowsF0)Gap Rows)as(GapF & RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(YP _ _ _ _ Run Ms)|split;[split|split]].
- exact(YUf fin bo arr pl rows n bs ws _ Cz(eq_trans Count(Ya8m sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold Yj;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End QbYZ.

Module QadW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qah QU Qb7 Qan QaN QQ Qab QJ Qaa QN Qaq Qam QiK.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaQ QaE Qaa Qac QcY Qam Qab QaN QU Qfg Qeo Qan Qaz Qby Qe6 Qfm QaB Qku QcB QwP Qaeu Qx5 QwD Qxd Qi1 Qkq Qkx QnM QkF QeP Qb2 Qb0 Qdm Qba Qb4 Qaq Qdh Qej Qhq Qkm QaRT QaRa QvT Qb7 Qxj QfG QZr QaB0 QYT QiK QpB QZ3 QaaC QpZ QQn QJe QaJk QSO Qlz Qqh QQM QaCP QbKE QvY QJO Qtp QGI QbHj Q5Y Qan6 Qafj QKS Qaxa QLf QUZ QbKH Qagm QbTO QbTP Qalw.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QOo QbYZ.
Definition YbUW(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,YgB pl bo a ->memory t a=memory s a) /\
YOh sys fin rv bs pl rows n bo arr ws /\
YOr start sys lower(bo+n2w 24)%w /\
YOr start sys lower x.
Definition Yafm(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=
forall ls rv z,let sys:=set_locals ls(dec_clock u)in
Yyx args u sys ->reached QG.entry_call start body sys ->
YhA first bo arr pl rows n bs ws sys ->Yk4 sys bs bo ->memory sys x=memory first x ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
YbUW start lower bo arr pl rows n bs ws x sys z rv.

 
Theorem YaeE input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
88<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=Yi ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->
Yafm start lower bo arr pl rows n bs ws x first u args ->
forall before:state 64 HostMemory.HostMemory,panSem.code before=Yi ->
reached YoP before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->YdtT before x ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n(YE bs)+52<=w2n x ->
YhA first bo arr pl rows n bs ws u /\Yk4 u bs bo /\memory u x=memory first x ->
YhA first bo arr pl rows n bs ws v /\Yk4 v bs bo /\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G & Gap & Wx).
destruct(YX8 u v args Code Run)as(ls & rv & z & Body & -> & Rs & Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:Yl(set_locals ls(dec_clock u))=Yl u)by reflexivity.
pose proof(Yarl first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:Yk4(set_locals ls(dec_clock u))bs bo)by(change(Yk4(Yl(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(Yl(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(Yn _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep & Inc & CB24 & CBx).
destruct(YjwD before _ x CodeB(Yn _ _ _ _ _ _ RuB Rs)Loc)as(XSp & XNib & XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_ & [O _] & _);destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
pose proof(YfUe _ lower bo _ _(Yf4w first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:YA(YE bs)(w2n bo-w2n(YE bs))x)by(unfold YA;lia).
pose proof(Yhfj input ctxt s0 k _ z lower bo 24 rv _ _ x D(Yn _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)
Own XGap ltac:(lia)XBo XSp XNib XBuf)as Dec.
destruct(YgdL input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl
(Yn _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz & Gapz & Wz).
assert(E2:Yl(set_locals(locals u)z)=Yl z)by reflexivity.
split;[exact(Yarl first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(Yk4(Yl(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(Yl(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.

 
Definition YccJ(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
YbO b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->
let guard:=YhA b bo arr pl rows n bs ws in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
Yafm start lower bo arr pl rows n bs ws(be+n2w 32)%w b b Yk9 /\
forall h hargs,reached YkD b Yke h ->
Yhl=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
Yafm start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
Yk4 u bs bo ->(guard v /\Yk4 v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter /\iteration_descriptor_ceiling iter).



Theorem Yj0F input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YF<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YccJ eligible start(lower+1) ->YaHW start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(YcDJ input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yawg input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YavF input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Yafb input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(YamT input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(YazM input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YF<=w2n bs)by lia.
assert(Gb:YhA b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YUf b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(Ya5u start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(Y2N start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(YaH _ _ _ _ ToB)as Tbb.
destruct(Y3i input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(Yam _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm YoP=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmH input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmH input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(Yam _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm YoP=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(Yk3,b)=(None,bret) ->lower+1<=clock bret ->
(YhA b bo arr pl rows n bs ws b /\Yk4 b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
YhA b bo arr pl rows n bs ws bret /\Yk4 bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaW b Yk3 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(YaeE input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(Yn _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkD b Yke h ->evaluate(Yhl,h)=(None,hret) ->lower+1<=clock hret ->
(YhA b bo arr pl rows n bs ws h /\Yk4 h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
YhA b bo arr pl rows n bs ws hret /\Yk4 hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yke h Yhl h).
{ change(reached(Seq Yhl Yib)h Yhl h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(YaeE input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->lower+1<=clock init ->
YhA b bo arr pl rows n bs ws init /\Yk4 init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(Ybto input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(YaBM b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(Yapy start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->
YhA b bo arr pl rows n bs ws init /\Yk4 init bs bo)
by(intros init R;pose proof(JointAt init R(Yapy start en init(lower+1)M Ren ltac:(lia)R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:Yawr start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfZ start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yar x ->lower+1<=clock x ->
YhA b bo arr pl rows n bs ws x /\Yk4 x bs bo).
{ intros x Rx Tx.
exact(Ybsa start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->YhA b bo arr pl rows n bs ws u ->YhA b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:YaoV start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yar pre ->lower+1+1<=clock pre ->
Yk8 bo arr pl rows n bs(fun c=>c=ws)pre ->Yk4 pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Ycoj input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc & JB & Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End QadW.

Module Qms.
Import Qaws.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qah QU Qb7 Qan QaN QQ Qab QJ Qaa QN Qaq Qam QiK.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaQ QaE Qaa Qac QcY Qam Qab QaN QU Qfg Qeo Qan Qaz Qby Qe6 Qfm QaB Qku QcB QwP Qaeu Qx5 QwD Qxd Qi1 Qkq Qkx QnM QkF QeP Qb2 Qb0 Qdm Qba Qb4 Qaq Qdh Qej Qhq Qkm QaRT QaRa QvT Qb7 Qxj QfG QZr QaB0 QYT QiK QpB QZ3 QaaC QpZ QQn QJe QaJk QSO Qlz Qqh QQM QaCP QbKE QvY QJO Qtp QGI QbHj Q5Y Qan6 Qafj QKS Qaxa QLf QUZ QbKH Qagm QbTO QbTP Qalw.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QOo QbYZ.
Import QadW Qaxy.
Definition YhD(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
YbO b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n YF<=w2n ws ->
let guard:=YhA b bo arr pl rows n bs ws in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
forall h hargs,reached YkD b Yke h ->
Yhl=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
Yafm start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
Yk4 u bs bo ->(guard v /\Yk4 v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter /\iteration_descriptor_ceiling iter).

Import Qax3 Qaw9.
Theorem Ycuu input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YhD start(lower+1) ->YaHW start(lower+1).
Proof.
intros D start U P Res.
refine(Yj0F input ctxt s0 k lower(fun ws=>w2n YF<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(Yal8 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(Yap5 Yk9 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YbCJ input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yap6 Yk9 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qms.

Module QaBo.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaB Qax3 Qaxy Qaw9 Qaws Qdm Qan6 Qb2 Qafj Qb0 QT Qah Qdh Qau Q5Y QKS QGI QJO QpB Qtp Qan QJe Qa7d QdEZ Qaj QaN QvY Qej Qba Qb4 QaaC Qaxa QQ QLf QpZ Qab Qai Qaf QJ Qqh QZ3 Qa8 Qaa QN QG Qaz Qby QbHj QadW Qms QSO Qam QQM QiK Qlz.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YgcZ(start:state 64 HostMemory.HostMemory)lower:=
forall sc,reached QG.entry_call start Ydd sc ->lower<=clock sc ->YdV7 start sc lower.
Theorem Yk6J input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YF<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YccJ eligible start(lower+1) ->YgcZ start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(YcDJ input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yawg input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YavF input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Yafb input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(YamT input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(YazM input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YF<=w2n bs)by lia.
assert(Gb:YhA b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YUf b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(Ya5u start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(Y2N start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(YaH _ _ _ _ ToB)as Tbb.
destruct(Y3i input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(Yam _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm YoP=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmH input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmH input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(Yam _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm YoP=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(Yk3,b)=(None,bret) ->lower+1<=clock bret ->
(YhA b bo arr pl rows n bs ws b /\Yk4 b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
YhA b bo arr pl rows n bs ws bret /\Yk4 bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaW b Yk3 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(YaeE input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(Yn _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkD b Yke h ->evaluate(Yhl,h)=(None,hret) ->lower+1<=clock hret ->
(YhA b bo arr pl rows n bs ws h /\Yk4 h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
YhA b bo arr pl rows n bs ws hret /\Yk4 hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yke h Yhl h).
{ change(reached(Seq Yhl Yib)h Yhl h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(YaeE input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->lower+1<=clock init ->
YhA b bo arr pl rows n bs ws init /\Yk4 init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(Ybto input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(YaBM b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(Yapy start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq YeU Ygg)init ->
YhA b bo arr pl rows n bs ws init /\Yk4 init bs bo)
by(intros init R;pose proof(JointAt init R(Yapy start en init(lower+1)M Ren ltac:(lia)R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:Yawr start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfZ start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yar x ->lower+1<=clock x ->
YhA b bo arr pl rows n bs ws x /\Yk4 x bs bo).
{ intros x Rx Tx.
exact(Ybsa start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->YhA b bo arr pl rows n bs ws u ->YhA b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:YaoV start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yar pre ->lower+1+1<=clock pre ->
Yk8 bo arr pl rows n bs(fun c=>c=ws)pre ->Yk4 pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Ycoj input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(YiYU input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem Yc8U input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YhD start(lower+1) ->YgcZ start(lower+1).
Proof.
intros D start U P Res.
refine(Yk6J input ctxt s0 k lower(fun ws=>w2n YF<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(Yal8 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(Yap5 Yk9 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YbCJ input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yap6 Yk9 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QaBo.

Module QbeW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import QY QT QeO QzF QZ QbF Qap QaUo QaE QdN Qamn Qeg QQ QdW Qcf QJ QaW Qac Qag QrV QN QwQ.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Parameters.

Theorem Ygjd {F}(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
let Live:=fun u=>Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b in
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->
Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->YasC r ->clock t<=clock z ->Live z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(YeV5 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Visit & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Pre:exists u,Live u /\Yx before=Yx u /\memaddrs t=memaddrs u /\be t=be u).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)];
rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)].
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(Yix z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst
(Pro en z _ Visit Entry Body eq_refl Time))as((V & R & B & P) & L).
exists u;split.
+ exact(conj(YUx st u ev rec err rv Mst B V Fr R Gap P Loc Hand)
(Yduh st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+ split;[exact(f_equal(@Yx F)Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du & _ & Bu & _).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal(@memaddrs _ _)Hst).
assert(Bs:be st=be z)by exact(f_equal(@be _ _)Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal(@memaddrs _ _)Entry)|symmetry;exact(f_equal(@be _ _)Entry)]. }
destruct Pre as(u & (Stack & L) & Data & Dom & Byte).
pose proof(YhF u before ev rec Data Stack)as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(YIT _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(YhF last t ev rec End).
split;[unfold YD in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(Yx2 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+ intros;now rewrite Gt,Gl,Gu.
+ intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros i I;unfold Yj;rewrite Mt,<-Mu;apply W;lia.
Qed.
End QbeW.

Module QaW6.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.

Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qar Qao QaV QaZ2 Q07 QNI.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b).

Definition Ybt1 f:=forall site args x body ls rt r y,
YJ site f args ->reached prologue p site x ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Live x ->Live y.

Theorem Ygi4 z outcome:
mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->YasC outcome ->lower<=clock z ->
Ybt1(strlit "move_ether") ->
Ybt1(strlit "emit_transfer_log") ->
Ybt1(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w /\Yx u=Yx w /\memaddrs w=memaddrs p /\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte(w & L & E & D & B).
exact(Yads w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B))L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Get z D B).
apply(Yb7c p z Inv lower outcome(proj1 M)Run Exit Time).
- intros u t E(w & L & A & Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy & _ & By & _).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(Y1u f Wr)as[->|[->| ->]].
+ exact(Move site args x body ls rt r y Here At En Call Good Low L).
+ exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+ exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End QaW6.

Module QaR2.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.

Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QaR2.

Module QaUG.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.

Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QaUG.

Module QcbU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QdN Qeg Qcf Qbf Qtv QbzA QbF QdX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YjtX input ctxt s0 k(x y:S)child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->scratchStart<=w2n floor ->YgE x child floor ->
Yg2 x child rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
Yg2 y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh((Ev & Cur & (w & Empty) & base & sp & cap & fp & top0 & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) &
R & (oldhp & Access) & Link)Run.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(YbqV input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity))_)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->Yj y child i=Yj x child i).
{ intros i H;unfold Yj;apply Keep;rewrite Off by lia;lia. }
split.
- unfold YD in Ev;unfold Ya0,YD,Ybd,Yge.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all: lazymatch goal with |- FLOOKUP _ ?key=_ =>
rewrite(YbD _ _(Ybw key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run);assumption end.
- destruct(YbFP x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte
(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A & L).
split;[|split;[exists hp;exact A|exact L]].
refine(YTM x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+ exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+ exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
Qed.
End QcbU.

Module QcbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbP QT QU QTI QdK QQ Qat QNg QN QaX Qav Qi3.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import Qbh4 QaYP QaFS QJ.
Import ListNotations.


Import Qdc Qah QbV.
Definition Ygqk:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition YjJA:=Eval vm_compute in fold_left Yp4 Ygqk storage_seed.
Lemma YeKe:arena_check YjJA(Yh guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ygqp {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(Yh guestFn_move_ether,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Ygqk storage_seed(Ydbk sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ YeKe s t _ M Sp Run Logic.I).
Qed.
Definition YeKf:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in Ydv(call_closure 5000[](Qdc.callees(Yh guestFn_move_ether))).
Lemma YjJB:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&
keeps_key key move_names(Yh guestFn_move_ether))YeKf=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygqo {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yh guestFn_move_ether,s)=(r,t) ->
forall key,List.In key YeKf ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)YjJB key K)as H;apply andb_true_iff in H as(A & B).
exact(Yao key move_names A(Yh guestFn_move_ether,s)C B r t Run).
Qed.
End QcbV.

Module Qcv5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Import QcbU Qeg QaW6 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcbV Qcf QdX QbF.
Theorem Yhaz {F}(en x t:state 64 F)ev rec site args body ls rt r:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->Yw2 en cell) ->
reached prologue en site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Ya0 x ev rec ->Ya0 t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow(Ev & R & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x t(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv & ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
pose proof(Ygqo(set_locals ls(dec_clock x))t _(proj1 Mx)Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj x ev i).
{ intros i H;unfold Yj;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YD in Ev;unfold Ya0,YD,Ybd,Yge.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(Ygqp(set_locals ls(dec_clock x))t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End Qcv5.

Module Qa0j.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Import QcbU Qeg QaW6 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcbV Qcf QdX QbF.

Import Qcv5 QdN QaG QgW Qcj QbA Qaq QeE.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition Yhay:=forall site args x ls rt rv y,
YJ site(strlit "move_ether")args ->reached prologue en site x ->
QJ.entry_call x(strlit "move_ether")args(Yh guestFn_move_ether)ls rt ->
evaluate(Yh guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yak y bs pl rows n bo arr tx log builder msg fence first /\
(forall i,i=152 \/i=160 ->Yj y msg i=Yj x msg i) /\
forall base len addr,(YV a base len \/YV b base len) ->
YA base len addr ->memory y addr=memory x addr.

Theorem YjtK:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->Yw2 en cell) ->
Yhay ->Ybt1 en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x y(strlit "move_ether")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv & ->).
assert(Fn:body=Yh guestFn_move_ether)by(rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables & Handles & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Live as(Stack & _ & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->Y8(memory y)ev i=Y8(memory x)ev i).
{ intros i H;unfold Y8;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->Y8(memory y)msg i=Y8(memory x)msg i).
{ intros i I;unfold Y8;f_equal;exact(Handles i I). }
split;[exact(Yhaz en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold YeH;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(Yed x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+ exact(Yed x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybf;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End Qa0j.

Module QaVu.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.

Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import ListNotations.
Import QaUG Qeo Qe6 Qfm Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QaVu.

Module QaR3.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.

Import Qag QU Qab Qft QhL QDD Qf0 Qdy Qa8 QfD QaZ Qas QaW6 QaR2 Qwg Qak QKj Qav QiD Qeg QdN Qcf QbeW QdW QrV Qc0.
Import List.
Import ListNotations.
Import QaUG Qeo Qe6 Qfm Qfg.
Import Qa0j QaVu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QaR3.

Module Qc50.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbb Qcq Qa9 Qbf QaG QN Qaq Qar Qad Qbm QaT Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.

Import QaO Qcjf QgW Qcj QbW QbA Qap QZ QY.
Import List.
Import ListNotations.
Lemma YkXr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
(forall hp,Yo s hp ->Ye3Q s t bs tx msg hp owns) ->
forall base len addr,(YV a base len \/YV b base len) ->
YA base len addr ->memory t addr=memory s addr.
Proof.
intros owns(hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya6 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya6 s floor hp b storage(proj1 Rb)Bready Pb)).

rewrite Aeq,Beq;intros base len addr[Seg|Seg]Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End Qc50.

Module Qc51.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import alignment.
Import Qiq QjC QT Qwa QqB Qcr Qau Qax QqC Qaj QaN QaV QZh QQ Qai QcL Qf9 QQN Qaf Qao QJ QN QG Qjv Qad Qaw Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YdMN(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")
|_=>false end.
Example pre_watch_checks:
forallb(YaE YdMN YlE)(functions guestAst)=true /\
forallb(YaE YdMN Yjl)(functions guestAst)=true /\
excludes_site YdMN Yjl Yf2=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma Ykc1:YpF(Yh guestFn_run_precompile).
Proof. unfold YpF,Yagw;intros k I;cbn[YHv map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YkcI:complete_pairs(Yh guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkcK input ctxt s0 k lower site x args body ls rt r y hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start site x ->YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Yo x hp ->w2n hp<=w2n Yy ->
exists top,Yo y top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YWn x y _ args body ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Entry
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top & Stop & Span).
assert(Fn:body=Yh guestFn_run_precompile)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x(Yh guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1 & C2 & C3).
assert(Ar:Y7 x).
{ refine(YkX YdMN start x site lower C1 C2 eq_refl eq_refl C3 _ _ M(Yad _ _ _ D)U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(evaluate_clock _ _ _ _ Run)(YA8 _ _ _ _ Edge))). }
destruct(Yae7 input ctxt s0 k lower _ y _ r D U P(reached_child _ _ _ _ _ _ At Edge)Ykc1 YkcI Run Flow Time
ltac:(destruct Ar as(h & f & sp & T);exists h,f,sp;exact T))as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Ah & _).
rewrite Stop in Hh;injection Hh as <-;exists top;auto.
Qed.
End Qc51.

Module Qc52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QY Qah Qcr QZ QbF Qap QaE QQs QaV Qo6 QdX QhN Qcf Qao QJ QN QG.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import ListNotations.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Definition pre_keys:=List.map strlit["ev";"cur_cont";"frame_mem_ptr";"evm_empty";"scratch_ptr";"bs";"ts"].
Definition YkcP:=List.map strlit["add_sat";
"alloc";
"be_top_bit";
"bit_length64";
"blake2_g";
"blake2b_f";
"bls_fp_add";
"bls_fp_add_raw";
"bls_fp_decode64";
"bls_fp_encode64";
"bls_fp_eq";
"bls_fp_from_be48";
"bls_fp_from_mont";
"bls_fp_half_can";
"bls_fp_inv";
"bls_fp_inv_raw";
"bls_fp_is_high";
"bls_fp_is_zero";
"bls_fp_lt_raw";
"bls_fp_mul";
"bls_fp_neg";
"bls_fp_pow";
"bls_fp_sgn0";
"bls_fp_shr1";
"bls_fp_sqr";
"bls_fp_sub";
"bls_fp_sub_raw";
"bls_fp_to_be48";
"bls_fp_to_mont";
"bls_g1_add_exec";
"bls_g1_msm_discount";
"bls_g1_msm_exec";
"bls_g2_add_exec";
"bls_g2_msm_discount";
"bls_g2_msm_exec";
"bls_map_fp2_to_g2_exec";
"bls_map_fp_to_g1_exec";
"bls_pairing_exec";
"bn254_g1_add";
"bn254_g1_mul";
"bn254_g1_to_bytes";
"bn254_init";
"bn254_miller_raw";
"bn254_pairing_check";
"bn254_parse_g1";
"bn254_parse_g2";
"bn_divmnu";
"bn_from_be";
"bn_mod";
"bn_mul";
"bn_to_be";
"bswap64";
"buffer_read";
"ceil32";
"charge_gas";
"digits_divmod";
"digits_len";
"digits_to_u256";
"div64by32";
"divmnu";
"ec_add_affine";
"ec_double";
"ec_is_infinity";
"ec_mul2";
"ec_set_affine";
"ec_set_infinity";
"ec_to_affine";
"ecp_add";
"ecp_double";
"ecp_is_inf";
"ecp_linefunc";
"ecp_mul";
"ecp_set_inf";
"fe_add";
"fe_eq";
"fe_is_zero";
"fe_mul";
"fe_mul_small";
"fe_neg";
"fe_set_one";
"fe_set_zero";
"fe_sqr";
"fe_sub";
"fn_inv";
"fn_mul";
"fp12_conj";
"fp12_copy";
"fp12_exp_x";
"fp12_final_exp";
"fp12_frob";
"fp12_inv";
"fp12_is_one";
"fp12_mul";
"fp12_pow_absx";
"fp12_set_one";
"fp2_add";
"fp2_conj";
"fp2_copy";
"fp2_eq";
"fp2_inv";
"fp2_is_zero";
"fp2_mul";
"fp2_mul_xi";
"fp2_neg";
"fp2_pow";
"fp2_scale";
"fp2_set_one";
"fp2_set_zero";
"fp2_sgn0";
"fp2_sqr";
"fp2_sub";
"fp6_add";
"fp6_copy";
"fp6_inv";
"fp6_mul";
"fp6_mul_v";
"fp6_neg";
"fp6_set_one";
"fp6_set_zero";
"fp6_sub";
"fp_add";
"fp_inv";
"fp_mul";
"fp_neg";
"fp_pow";
"fp_reduce";
"fp_sqr";
"fp_sqrt";
"fp_sub";
"fq12_cast";
"fq12_frob";
"fq12_inv";
"fq12_mul";
"fq12_pow_words";
"fq12_reduce";
"fq12_sqr";
"fq12_twist";
"fq2_mul";
"fq_add";
"fq_from_mont";
"fq_inv";
"fq_mul";
"fq_mul_small";
"fq_neg";
"fq_poly_deg";
"fq_poly_submul";
"fq_sub";
"fq_to_mont";
"g1_add";
"g1_copy";
"g1_decode";
"g1_double";
"g1_encode";
"g1_is_inf";
"g1_mul";
"g1_normalize";
"g1_on_curve";
"g1_set_inf";
"g1_subgroup_check";
"g2_add";
"g2_copy";
"g2_decode";
"g2_double";
"g2_encode";
"g2_is_inf";
"g2_mul";
"g2_neg";
"g2_normalize";
"g2_on_curve";
"g2_set_inf";
"g2_subgroup_check";
"heap_mark";
"heap_release";
"is_zero_bytes";
"iso_horner_fp";
"iso_horner_fp2";
"iso_map_g1";
"iso_map_g2";
"keccak256";
"keccak_absorb_block";
"keccak_f1600";
"kzg_decompress_g1";
"kzg_load_g1";
"kzg_neg_scalar";
"kzg_point_evaluation_exec";
"kzg_verify";
"map_fp2_to_g2";
"map_fp_to_g1";
"max";
"memcpy";
"memeq";
"memzero";
"min";
"mod_half";
"mod_sub";
"modexp";
"modexp_gas";
"modinv_bin";
"mul64x64";
"nlz32";
"p256_ec_add_affine";
"p256_ec_double";
"p256_ec_mul2";
"p256_fp_add";
"p256_fp_mul";
"p256_fp_reduce";
"p256_fp_sqr";
"p256_fp_sub";
"p256_on_curve";
"p256_set_affine";
"p256_set_infinity";
"p256_verify";
"pair_accumulate";
"pair_addition_step";
"pair_doubling_step";
"pair_ell";
"pair_miller_loop";
"pre_alt_bn128_add";
"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";
"pre_blake2f";
"pre_bls_g1_add";
"pre_bls_g1_msm";
"pre_bls_g2_add";
"pre_bls_g2_msm";
"pre_bls_map_fp2_to_g2";
"pre_bls_map_fp_to_g1";
"pre_bls_pairing";
"pre_ecrecover";
"pre_identity";
"pre_kzg_point_evaluation";
"pre_modexp";
"pre_p256verify";
"pre_ripemd160";
"pre_sha256";
"ripemd160";
"ripemd160_block";
"rmd_f";
"rmd_k";
"rmd_kp";
"run_precompile";
"sat_word";
"secp256k1_address_of_point";
"secp256k1_decompress_r";
"secp256k1_ecrecover";
"secp256k1_recover";
"sha256";
"sha256_block";
"sha256_finish";
"sha256_state_init";
"st_be32";
"st_be64";
"st_le32";
"st_le64";
"swu_g1";
"swu_g2";
"swu_sqrt_division_fp";
"swu_sqrt_division_fp2";
"trap_with";
"u256_add";
"u256_add_carry";
"u256_bit";
"u256_bit_length";
"u256_divmod";
"u256_eq";
"u256_fits_word";
"u256_from_be";
"u256_is_zero";
"u256_limb";
"u256_lt";
"u256_mod";
"u256_mul_full";
"u256_mulmod";
"u256_sub";
"u256_to_be32";
"u256_to_digits";
"udivmod";
"words_of"].

Import Ascii.
Fixpoint pre_eq(x y:list ascii):bool:=
match x,y with
|[],[]=>true
|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false
|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))YkcP.
Lemma YkcH:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&
keeps_key key pre_names(YgL))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgET {F}(s t:state 64 F)r:
code s=Yi ->evaluate(YgL,s)=(r,t) ->
forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)YkcH key K)as H;apply andb_true_iff in H as(A & B).
exact(Yao key pre_names A(YgL,s)C B r t Run).
Qed.

Local Opaque guestAst Yi evaluate.
Theorem YljJ input ctxt s0 k site x child rec args b ls rt outcome y:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst = Some s0 ->
code x=Yi ->reached QG.entry_call(set_clock k s0)site x ->
YJ site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
Ya0 x child rec -> YG child ->
evaluate(b,set_locals ls(dec_clock x))=(outcome,y) -> Yaf outcome ->
Ya0 y child rec.
Proof.
intros D Code At Call Entry(Active & Cur & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest)Fr Run Flow.
assert(Body : b=YgL).
{ rewrite(Qcr.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
pose proof(YgET(set_locals ls(dec_clock x))y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->Yj y child off=Yj x child off).
{ intros off Off.
assert(Above : scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Bottom & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YarB input ctxt s0 k site x args ls rt child(child+n2w off)%w
outcome y D At Call Entry Active Fr Above(or_intror(ex_intro _ off(conj(or_intror Off)eq_refl)))
(YZQ _ Above)Run Flow). }
unfold YD in Active;unfold Ya0,YD,Ybd,Yge.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End Qc52.

Module Qbcq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaA Qas QgW Qcj Qcr QZ Qap Qaj QaV QaW6 Qeg QQ Qai QhN QdW Qaf Qao QJ QbA Qaa Qc50 Qcjf QN Qaq Qar QG Qc51 Qabt Qc52 Qad QeE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition YhaA:=forall site args x ls rt r y hp,
YJ site(strlit "run_precompile")args ->reached prologue en site x ->
QJ.entry_call x(strlit "run_precompile")args YgL ls rt ->
evaluate(YgL,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->
lower<=clock y ->Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yo x hp ->
Ye3Q x y bs tx msg hp(YR bs pl rows n bo arr tx log builder fence first).

Theorem Ygi3 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->YG ev ->
YhaA ->Ybt1 en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(Yn _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Rx)as Cx.
assert(Fn:body=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack & Tables & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(YkXr x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables
(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links)
(fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(YkcK input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YgET(set_locals ls(dec_clock x))y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->Y8(memory y)ev i=Y8(memory x)ev i).
{ intros i H;unfold Y8;f_equal;exact(Yktg input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter(proj1 Stack)Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->Y8(memory y)msg i=Y8(memory x)msg i).
{ intros i I;unfold Y8;f_equal;apply(proj1 Frame);right;right;unfold YA.
destruct Tables as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & Top & First & _).
pose proof(w2n_lt h);rewrite Yq by lia;lia. }
split;[exact(YljJ input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj(YkXq x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span
(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Frame)(conj _ _)).
- exists floor;unfold YeH;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(Yed x y floor a Ra Dom Byte(fun p n c S=>Keep p n c(or_introl S))).
+ exact(Yed x y floor b Rb Dom Byte(fun p n c S=>Keep p n c(or_intror S))).
- unfold Ybf;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End Qbcq.

Module QaSF.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QaSF.

Module Qbiu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QaA Qas QgW Qcj Qcr QZ Qap Qaj QaV QaW6 Qeg QQ Qai QhN QdW Qaf Qao QJ QbA Qaa Qc50 Qcjf QN Qaq Qar QG Qc51 Qabt Qc52 Qad QeE.
Import Qbcq QpP QaYU Qc5 Qbf QaG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Pre.
Context(en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).

Theorem YgYC input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)prologue en ->YG ev ->
YhaA en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time(Stack & Tables & _)Ptr.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(YcuV input ctxt s0 k en(set_locals ls(dec_clock x))ev bs hp addr r y D Root Visit(proj1 Stack)Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr[[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg[Low End].
destruct(proj1 Group row I)as(Ready & Apart).
pose proof(Ykg bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yat9 x hp row bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
destruct Ready as(Base & Width & Wide & Rep).
destruct(Ycu x hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Upper).
apply Keep;lia.
Qed.
End Pre.
End Qbiu.

Module QaUH.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QaUH.

Module QbHk.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdL Qac Qad Qae.
Open Scope N_scope.


Import QaR Qad.
Import QTL QmF QmP.

Import QNR Qay7 QAs.

Lemma YgTD {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:
YZ x bs tx msg fence first owns ->Yo x hp ->
w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->
w2n first'+88<=w2n hp ->YZ x bs tx msg fence' first' owns.
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & _ & _ & _ & _ & Rest)Ptr A B C D.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End QbHk.

Module Qbuv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QO6 Q3B Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs & Args & _).
pose proof(YbMy en caller site args msg(proj1 M)At Here
(YUX en ev msg E(Yca en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ybwn en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(YaO9 caller _ _ from(Ybc _ _ _ _ Msg)A)
|exact(YaO9 caller _ _ to(Ybc _ _ _ _ Msg)B)].
Qed.
Import Qbf QciH QbHk Qfm QaA QaG.
End Qbuv.

Module QSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qdu Qbi Qdc Qat QkG QdW Qaf Qao QJ QbG QN.

Import extra.
Import Q9X QbCw QJw QkT.
Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdc.callees YjT).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(YaE move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name YjT=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)(Seq Yug YjT)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yug with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
Yug=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.


Local Lemma zero_test_entry {F}(s:state 64 F)body ls rt:
code s=Yi ->
QJ.entry_call(set_var(strlit "v")YIc s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=Yh guestFn_u256_is_zero /\FLOOKUP ls(strlit "a")=Some YIc.
Proof.
intros C(vs & Args & Lookup & _).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")YIc s))[Var Local(strlit "v")]=Some[YIc]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _;split;reflexivity|discriminate Lookup].
Qed.

Local Lemma YlT5 {F}(s caller:state 64 F)site:
code s=Yi ->eval s YaLD=Some YIc ->
reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed & _).
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb[One;One;One;One])YaLD
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s YaLD=Some _|-_=>rewrite V in Eq;injection Eq as <- end.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(p & u & Edge & Within)];[discriminate Move|].
cbv beta iota delta[guarded_transfer Yug prologue guestFn_frame_prologue Yh body]in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & _)end.
pose proof(YaT move_site dispatch_name Closed(Yh guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")YIc s)))site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & Arg)end.
match goal with E:evaluate(Yh guestFn_u256_is_zero,?st)=_|-_=>
rewrite(Yfk3 st Arg)in E;injection E as <- <- end.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(p' & u' & Branch & Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as <-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(YaT move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem YasI {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->YiL en msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag & Field & [->|Value]).
{ exact(YlUx en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:move_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(YaT move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(YUX en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ya7 _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=YBV en msg)in *.
destruct(Ya5 _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya5 _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s YaLD=Some YIc).
{ unfold YaLD;cbn[eval];rewrite(Ybc s(strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached(if ?test then _ else _)_ _ _=>destruct test in After end.
+ exact(YlT5 s caller site Code V After Move).
+ pose proof(YaT move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT move_site dispatch_name Closed YjT at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End QSL.

Module Qbxk.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End Qbxk.

Module Qbz9.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End Qbz9.

Module Qbuw.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbb Qcq Qa9 Qbf QaG QN Qaq Qar Qad Qbm QaT Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.

Import QaO Qcjf QgW Qcj QbW QbA Qap QZ QY.
Import List.
Import ListNotations.

Import Qk2 Qbo QaI QmP.

Import QaXX QA6 QdN.
Lemma YliQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YHm s t msg ->
forall base len addr,(YV a base len \/YV b base len) ->
YA base len addr ->memory t addr=memory s addr.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _) &
(floor & Access) & Links)(_ & _ & _ & Keep).
destruct(YSu s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> & _).
destruct(Keep hp Ptr)as(stop & _ & _ & W).
specialize(W[a;b]Rows(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))).
intros base len addr[Seg|Seg]Word.
- exact(W a(or_introl eq_refl)base len addr Seg Word).
- exact(W b(or_intror(or_introl eq_refl))base len addr Seg Word).
Qed.
End Qbuw.

Module Qc53.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QaTf Qavl Qay7 Qbif Qa1U QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD QcsP QQ QbZ Qa6 QeV Qa22 Qab Qai Qd7 Qaf QJ Qaa QN QdY QG Qaz Qby Qam Q1m.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Import QaXX Qbo Qad.
End Qc53.

Module QbAa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QO6 Q3B Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs & Args & _).
pose proof(YbMy en caller site args msg(proj1 M)At Here
(YUX en ev msg E(Yca en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ybwn en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(YaO9 caller _ _ from(Ybc _ _ _ _ Msg)A)
|exact(YaO9 caller _ _ to(Ybc _ _ _ _ Msg)B)].
Qed.
Import Qbf QciH QbHk Qfm QaA QaG.

Import QaXX Qc53 Qph.
End QbAa.

Module Qa8G.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJn Qs2 Qb4 Qzu Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaz Qby QaD QeH Qau Qaj QaG Qae QdW Qph QdY Qnl QY Qht Qa6 QcF.
Open Scope N_scope.
Local Opaque evaluate.

Import Qfm Qan.


Import Qnt.
Definition YfnQ {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
Ybu en bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs /\Yj en msg 16=panSem.Word sender /\
Yj en msg 32=panSem.Word recipient /\
(YcL bs sender \/YiV en bs tx msg fence first sender) /\(YcL bs recipient \/YiV en bs tx msg fence first recipient) /\
Yah bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)).

Definition YaL7 {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
Ybu en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Yj en msg 16=panSem.Word sender /\Yj en msg 32=panSem.Word recipient /\
(YcL bs sender \/YiV en bs tx msg fence first sender) /\(YcL bs recipient \/YiV en bs tx msg fence first recipient).

Theorem Ygao input ctxt s0 k en msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue en ->YaL7 en msg ->YfnQ en msg.
Proof.
intros D start At(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
Live & Journal & From & To & Sender & Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good prologue_requires_initialization At)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Msg & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(buf & G & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End Qa8G.

Module QdE0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaA Qf8 Qbe QY QT QbC4 QaQ9 QaqP Qax Qdl Qbjx QQ Qa6 Qdc QeV Qab Qd7 QJz Qaf Qao Qaq6 QJ QeR Qag QaG QN Qaq QaXX Qcjh QbzO Qcjg Qaz Qby QaO Qad Qeu Qam Qng QaT QAy.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation Yxy := (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaE clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yxy,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem Ylio {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->
YHm en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.

set(P:=fun s=>YHm en s msg).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(YMJ en s t msg Cov(Ybzq s t msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Seed:P en)by exact(YayE en en msg eq_refl).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\YbS s bs tx /\YbT s tx /\
(forall spec,List.In spec tx_rows ->YfH s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YA msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(Yz3 s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,Yj t tx off=Yj s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yhg s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(YAf s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(YavQ clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(Ydf _(@YbP F 10)p Good s t r
(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t(@YbP F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcG s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YR3 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).

pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YZb en z tx(proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
refine(YMJ en z t msg(Same s z eq_refl eq_refl eq_refl Live)_).
refine(Ydas z t bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)
storage_mark_row tab key(n2w 1)ret Tables _(or_introl(conj MemberMark Field))
(path_mapped _ _ _ _ Map Entered)T K V Run).
right;auto.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcG s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en Yxy z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YR3 en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yxy
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(Yb9m z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(Yjn z t(YE bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).

exact(YMJ en z t msg(Same s z eq_refl eq_refl eq_refl Live)
(YdYP z t bs pl rows n bo arr tx log builder msg fence first hp hp(YE bs)64
Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)).
Qed.
End QdE0.

Module QdE1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QY QT QU QZ QQ QmF Qjo QkQ QaG QN Qaq Qar Qfv QaXX QaO Qad Qbm QaT.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import lemmas.
Local Opaque evaluate Yi.
Theorem YliO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->
Yj s tx(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YHm s t msg.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)Member Slot M T Run.
destruct(Ybg s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.

assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(Yu7 s t target hp ret(proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c & k & Hit & [Lo Hi]).
assert(Owner:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U)_ _ c k Owner Hit)as Sep.
unfold YS in Sep;rewrite Yq in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Stop:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yg8 s hp hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:Yv target<>Yv r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yv front)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }

apply Keep;intros(c & k & Hit & [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold YS in Sep;unfold YA in Cell;lia.
Qed.
End QdE1.

Module QdE2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import QaA QY QT QP5 QaD Qge QQ QPV Qab Qbn QJ QeR QaGw QaG QaXX QdE1 Qcjh QbzO QaO Qeu Qng QaT.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem Yliy {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
YHm s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(Yayf clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Ybzq s t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- assert(Frame:YwP s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
destruct(YSg s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YH Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).

refine(YMJ s z t msg _(YMJ z last t msg _(YayE last t msg Exit))).
+ exact(YdYP s z bs pl rows n bo arr tx log builder msg fence first hp stop log YH Layout Ptr Stop(proj1 Span)
Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+ exact(YliO z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value
Tables Member Slot(path_mapped _ _ _ _ Map Seen)T Eval).
Qed.
End QdE2.

Module QcKY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaTf QbJ4 Qay7 QY QT QaQ9 QaD QQ Qa6 QJz QeR Qac Qag QaG Qaz QaZ4 Qby QaO Qeu Qng QaT QAy.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).

Import QaXX QbzO QdE0 QdE2.
Theorem Yg9Y {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
YHm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yatm en t ret(proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Ybzq en t msg(f_equal fst Early)(f_equal snd Early)Domain Byte).
- destruct(YR3 en caller(YHn)(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(Ym2 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).

refine(YMJ en caller t msg _(YMJ caller z t msg(YayE caller z msg Entry)
(YMJ z last t msg _(YayE last t msg Exit)))).
+ exact(Ylio en caller YHn(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+ exact(Yliy en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End QcKY.

Module Qc54.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qa06 QhC Qbdx Qb9 QNR QT Qbpt QU QaD QQ Qa6 Qab QJz QeR Qac Qag Qei QaDR QaYM QaG QN Qaq Qaz Qby QaO Qeu Qng QaT QAy.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Import Qnt QbwV QaXX QbzO QcKY.
Theorem YkJZ {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")ca ->YiV en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec) /\
Yb1 en t bs tx msg fence first /\
YHm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
Yb1 en st bs tx msg fence first /\
YHm en st msg).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Pass & Warm);split.
- exact(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YuU u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
exact(YMJ en u v msg Warm(Ybzq u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)). }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Warm).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YaZe en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr(YqK en u _ _ _ _ _ _ Pass CK)Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(YMJ en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YaqE u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(YMJ en u v msg Warm(Yg9Y u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(YYz en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(YayE en en msg eq_refl))))))).
Qed.
End Qc54.

Module QdE3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qa06 QbzC Qay7 QY QT Qa9A QU QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QHK QN Qar Qaz Qby QaO Qad Qeu Qng QaT QAy.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.


Import QaXX Qcjh QcKY.
Theorem YliE {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yv row) ->Ybb z hp row ->
Ya z(strlit "key")key ->Yas row=20 ->w2n tx+72<=w2n(Yv row) ->YLE z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
YHm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\YbS st bs tx /\YbT st tx /\
(forall spec,List.In spec tx_rows ->YfH st tx spec) /\
YHm en st msg).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables & Indexes & Ordered & Linked & Cov).
refine(conj(Yz3 u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YDv u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YMJ en u v msg Cov(Ybzq u v msg(f_equal fst Data)(f_equal snd Data)Dom Byte)))))).
- apply(Yhg u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YAf u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:YwI commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(YaDM en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YMJ en u v msg Cov _))))).

exact(Ylip en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y13 u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YMJ en u v msg Cov _))))).
exact(Yg9Y u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(YYz en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(Ybzq en en msg eq_refl eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End QdE3.

Module QdE4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import QbOJ Qay7 Qbcf QT QCT QBZ QU QaD QQ Qa6 Qab QJ QeR QaG QdY Qaz Qby Qeu Qng QaT QAy QaJe.
Import QNR QAs Qbds QVT QaAE.
Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation copy_body := (Yh guestFn_acct_copy).
Local Abbreviation commit := (Yh guestFn_modify_state_commit).

Import Parameters.

Import QaXX QdE3.
Theorem Ylil {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya en(strlit "addr")address ->Yol tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
YHm en t msg.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YliE en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx3 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QdE4.

Module Qc55.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe Qa06 Qbif QhC QbGQ Qbch Qbdx Qbcf QNR QT QBZ QU QaD QQ Qa6 Qab QJz QJ QeR Qac Qag Qei QaDR QaYM QaG QN QdY Qaz Qby QaO Qeu Qng QaT QAy QaJe.
Open Scope N_scope.


Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).


Import QaXX Qnt Qc54 QdE4 Qb9.
Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation copy_body := (Yh guestFn_acct_copy).


Import Parameters.

Theorem YhnN {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(Yol tx sender \/YiV z bs tx msg fence first sender) ->
(Yol tx recipient \/YiV z bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\Yb1 z t bs tx msg fence first /\YHm z t msg.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(Ym2 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key /\
(Yol tx key \/YiV z bs tx msg fence first key)).
{ destruct(YND en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key & Addr & [Sep|Own]).
- destruct(Ya25 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)
as(New & NewIndexes & NewFloor & NewLinks & High & Message).
pose proof(YbEH z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.

exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))
(conj(fun X V=>proj1(proj2 Step X V))(Ylil z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run))).
- destruct(YkJZ z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)
as(New & NewIndexes & NewFloor & NewLinks & Keep & Warm).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))(conj Keep Warm)).
Qed.
End Qc55.

Module QcKZ.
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
Import QdV QaB Qcp Qas QY QT QU Qan QZ Qaj QN1 QRr QKh Qg6 QMX QQ QbZ Qsk Qn5 QKg Q0P Qab Qai Qip QJ QfY Qac QmF Qaa QpP QaG QmP QKO QN QG QaXX QbzO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YdYO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YHm s t msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & Warm & Gr & _)H P Le D B Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(Yg8 s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready & Apart).
pose proof(Ykg bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(Yat9 s hp r bs base len Ready Seg(Apart _ _ base len Prefix Seg)).
pose proof(YOw s hp r base len Ready Seg).
apply Keep;lia.
Qed.

Lemma Yblg {F}(origin s t:state 64 F)(bs tx msg:word 64):
Yl t=Yl s ->YHm origin s msg ->YHm origin t msg.
Proof. intros E I;exact(YMJ _ _ _ _ I(YayE _ _ _ E)). Qed.

Lemma Yg9R {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
YHm origin s msg ->
(RM t /\YHm origin t msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run Init.
assert(Post:RM t /\YXW t tx /\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A & Hi & Fit)|Heap].
- destruct(Yarr s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt & At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(Yang phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt & At).
split;[exact Rt|destruct phase].
+ split;[|intro E;right;exact At]. destruct At as(h & r & H & S & Tr & W & _);exists h,r;auto.
+ split;[exact At|discriminate]. }
destruct Post as(R & PostIndex & Repeat).
refine(conj(conj R _)Repeat).

exact(YMJ _ _ _ _ Init(Yg9Q s t bs pl rows n bo arr tx log builder msg fence first addr R0 M K Run)).
Qed.

Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>YHm origin x msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t /\Pin t.

Lemma Ylim(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Yblg origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Yblg origin s mark bs tx msg Entry Init)as Pm.

pose proof(YMJ _ _ _ _ Pm(Yg9U mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Mm Write))as Pz.
destruct(Witness before done_ ret AtWitness(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read(Yblg origin marked before bs tx msg Next Pz))as(_ & End).
exact(Yblg origin done_ t bs tx msg Exit End).
Qed.

Lemma YliF(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(Yg9R origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A & PhaseU).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Yblg origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yg9R origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(Yblg origin u mark bs tx msg Entry(proj2 A)))as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Ylim marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(Yblg origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem YjwF origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YHm origin s msg ->YHm origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YliF bs pl rows n bo arr tx log builder msg fence first origin
(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].

exact(YMJ _ _ _ _ I(YdYO x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QcKZ.

Module Qc56.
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
Import Parameters SourceSemantics.
Import extra.
Import Qi7 Qavl QaJW QaAE QT QU Qan Qnl Qhk QbZ Qn5 Q0P Qai QJ Qaa Qbf QaG QN QdY QG QaXX QbzO QcKZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(Yh guestFn_get_account).
Theorem Yliv input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YcL bs key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YHm s t msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R & Ix & _ & Links).
assert(Mode:YdQ s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(YfL s bs tx key Ix Mode)as(Tx & Bl).

set(Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u /\YHm s u msg).
refine(proj2(YKR input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R(YayE s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L & Read).
exact(conj(proj1(YaX3 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(Yblg s u w bs tx msg Frame Read)).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live & Read)F.
pose proof(YHi u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YMJ _ _ _ _ Read(YdYO u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L & Read)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ At Here)as Visit.
pose proof(account_key_phase_frame true s en tx key Fr Tx)as Te.
pose proof(YhW s en bs key Fr Bl)as Be.
split.
+ exact(proj1(YbKW input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+ exact(YjwF s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End Qc56.

Module QdE5.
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
Import QdV QaBH QaOH QT QU Qan Qaj QMX QQ QbZ Qab Qai QJ Qnu Qaa QaG QKO QN Qar QG QaO Qbm QaT.
Import QY Qad QaFG QaJW Qbin QaCo Qbuk QfY Qac Qbf QEb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QaXX QbzO QcKZ.
Theorem YkKF origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YHm origin s msg ->YHm origin t msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(fun x=>YHm origin x msg)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run Init)).

- intros x y R E I;exact(Yblg origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
exact(YMJ _ _ _ _ I(Yg9Q x y bs pl rows n bo arr tx log builder msg fence first addr R Mx A Mark)).
- intros x y addr v R T Mx Kx A Mark I.
exact(YMJ _ _ _ _ I(Yg9U x y bs pl rows n bo arr tx log builder msg fence first v R Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].

exact(YMJ _ _ _ _ I(YdYO x y bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn(proj1 Span)Dom Be Keep)).
Qed.
End QdE5.

Module Qc57.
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
Import Parameters SourceSemantics.
Import extra.
Import Qi7 Qavl QaJW QaAE QT QU Qan Qnl Qhk QbZ Qn5 Q0P Qai QJ Qaa Qbf QaG QN QdY QG QaXX QbzO QcKZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation account:=(Yh guestFn_get_account).
Import QdE5 Qa5B Qnu.
Theorem YliI input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start account s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YeR s tx 8 20 key ->YeR s bs 72 20 key ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YHm s t msg.
Proof.
intros D start At U P Run Time Floor Addr Tx Bl(R & Ix & _ & Links).
set(Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun u:S=>Tables u /\YHm s u msg).
refine(proj2(YKR input ctxt initial k account s s t ret Q D At
(reached_root _ _)(conj R(YayE s s msg eq_refl))_ _ _ _ Run)).
- intros u w Frame(L & Read).
exact(conj(proj1(YaX3 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(Yblg s u w bs tx msg Frame Read)).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live & Read)F.
pose proof(YHi u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before After _ Span _ _ Dom Byte Keep].
split;[exact Post|].
exact(YMJ _ _ _ _ Read(YdYO u w bs pl rows n bo arr tx log builder msg fence first hp next Live Before After(proj1 Span)Dom Byte(fun a _=>Keep a))).
- intros en last rv Here Fr Ad(L & Read)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ Here Run Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ At Here)as Visit.
pose proof(Ynf s en tx 8 20 key Fr Tx)as Te.
pose proof(Ynf s en bs 72 20 key Fr Bl)as Be.
split.
+ exact(proj1(Yczb input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L _ L)).
+ exact(YkKF s input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Te Be(Ad key Addr)L Read).
Qed.
End Qc57.

Module QbpX.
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
Import Parameters SourceSemantics.
Import extra.
Import Qi7 QaTf Qay7 QhC QblH Qa1U QAs Qa5B QNR QT QU Qax Qan Qcu QbO Qvz QbZ QfC Qai Qf1 Qaf QJ Qag Qcm Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnt.
Theorem Ya8u input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->YiV s bs tx msg fence first ca ->
w2n YF<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\Yrk s t bs tx msg fence first /\Yahi s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\Yrk s u bs tx msg fence first /\Yahi s u tx msg).
refine(YKR input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I(conj(Yu6 s s bs tx msg fence first eq_refl)(Yb8i s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L & Own & Msg).
split;[exact(Yeb u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(Ypv s u w bs tx msg fence first Own(Yu6 u w bs tx msg fence first Frame))
(YbNw s u w tx msg Msg(Yb8i u w tx msg Frame))).
- intros u(((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live & Indexes & Ord & Links) & Own & Msg)F.
pose proof(YrL u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(Ypv s u w bs tx msg fence first Own(Yxg u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YbNw s u w tx msg Msg(Ybjv u w bs pl rows n bo arr tx log builder msg fence first hp Live
(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L & Own & Msg)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Yath en bs tx msg fence first ca(YqK s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key)
(proj1(proj2 L)))as(Tx & Bl).
destruct(YdSf input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New & Words).
split;[exact New|split].
+ exact(Ypv s en last bs tx msg fence first Own(Yczb input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+ exact(YbNw s en last tx msg Msg(proj2(YgT9 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
End QbpX.

Module Qc58.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QaTf Qavl Qay7 Qbci QhC Qbnt QawR Qa1U QaAE QAs Qb9 QNR QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD QQ QbZ Qa6 QeV Qa22 Qab Qai Qd7 Qaf QJ Qaa QN QdY QG Qaz Qby Qam Q1m.
Open Scope N_scope.


Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.

Import Qbo Qad QaXX QbzO Qnt Qc55 Qc56 Qc57 QbpX.
Theorem YliA input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiV en bs tx msg fence first sender) ->
(YcL bs recipient \/YiV en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
R fin /\Yb1 en fin bs tx msg fence first /\YHm en fin msg.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ Yb1 en x bs tx msg fence first /\YHm en x msg).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }

apply(YaZr en fin P value M(conj Live(conj(fun X V=>V) (YayE en en msg eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables & Pass & Word).
refine(conj(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+ intros X V;exact(proj1(YaoI x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+ exact(YMJ en x y msg Word(Ybzq x y msg(f_equal fst Same) (f_equal snd Same)Domain Byte)).
- intros x((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My((Tables & Idx & Floor & Links) & Pass & Word)Frame Upper _ _.
refine(conj(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+ intros X V;exact(proj1(Yxg x y bs tx msg fence first hp top Frame X(Pass X V))).
+ refine(YMJ en x y msg Word(YliP x y msg hp top Frame _)).
destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & End & Limit & _).
unfold Yo in Ptr;rewrite(table_heap_before _ _ _ _ Frame)in Ptr;injection Ptr as <-;lia.
- intros site args Here x body ls rt r y At(Tables & Pass & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/YiV z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YqK en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YqK en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).

assert(Out:R y /\Yb1 z y bs tx msg fence first /\YHm z y msg).
{ destruct Safe as[K|K].
- destruct(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
exact(conj Post(conj Own(Yliv input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz))).
- destruct(Ya8u input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post & Own & _).
destruct(Yath z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx & Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YliI input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr Tx Bl Tz))). }
destruct Out as(Post & Own & Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(YMJ en x y msg Word
(YMJ x z y msg(YayE x z msg eq_refl)Warm)))).
- intros u last rv Seen(Ready & Pass & Word)Run.
assert(Lift:forall key,YcL bs key \/YiV en bs tx msg fence first key ->
Yol tx key \/YiV u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(YqK en u _ _ _ _ _ _ Pass K)]. }
destruct(YhnN en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Own & Upper).

exact(conj New(conj(fun X V=>Own X(Pass X V))(YMJ en u last msg Word Upper))).
Qed.
End Qc58.

Module Qbux.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QO6 Q3B Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs & Args & _).
pose proof(YbMy en caller site args msg(proj1 M)At Here
(YUX en ev msg E(Yca en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ybwn en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(YaO9 caller _ _ from(Ybc _ _ _ _ Msg)A)
|exact(YaO9 caller _ _ to(Ybc _ _ _ _ Msg)B)].
Qed.
Import QciH Qfm QaA.

Import QaXX Qc53 Qph.

Import Qnt Qc58 Qa8G QbHk Qb9 QDM QaG Qbf QaR Qad.
Lemma YliG {F}(x y:state 64 F)bs tx msg fence first owns fence' first' other:
YHm x y msg ->Yb1 x y bs tx msg fence first ->
YZ x bs tx msg fence first owns ->
YZ x bs tx msg fence' first' other ->
YZ y bs tx msg fence' first' other.
Proof.
intros(_ & _ & _ & Cov)Rel(hp & _ & _ & _ & Ptr & _ & _ & _ & T & Fm & M & B & _)X.
pose proof X as(h & _ & _ & _ & H & _ & _ & _ & T' & Fm' & M' & B' & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Cov hp Ptr)as(stop & Stop & Span & _).
pose proof(YgTD x bs tx msg fence' first' other fence first hp X Ptr T Fm M B)as Y.
exact(YgTD y bs tx msg fence first other fence' first' stop(Rel other Y)Stop T' Fm' M' ltac:(lia)).
Qed.
Theorem YliB input ctxt s0 k lower en ev msg site args x ls rt rv y
bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->YD en ev ->YG ev ->
Yj en ev 112=panSem.Word msg ->YaL7 en msg ->
YJ site(strlit "move_ether")args ->reached prologue en site x ->
QJ.entry_call x(strlit "move_ether")args move ls rt ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->Yak x bs pl rows n bo arr tx log builder msg fence first ->
Yak y bs pl rows n bo arr tx log builder msg fence first /\
YHm x y msg.
Proof.
intros D start U P Pro Ev Fr Msg Index Here Visit Enter Run T Original.
destruct(Ygao input ctxt s0 k en msg D Pro Index)
as(block & pl' & rows' & n' & bo' & arr' & transaction & journal & builder' & fence' & first' & sender & recipient &
Live & Sponge & From & To & SR & RR & Order & Buffer & Before & After & Journal & Cap).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en x site args move ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en x site args move ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(_ & Same & Sender & Recipient).
set(m:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs x=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(J:FLOOKUP(globals m)(strlit "journal")=Some(ValWord journal))by(now rewrite G).
assert(Buf:FLOOKUP(globals m)sk_key=Some(ValWord(YE block)))by(now rewrite G).
assert(Cap':FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(now rewrite G).

assert(Lift:forall key,YcL block key \/YiV en block transaction msg fence' first' key ->
YcL block key \/YiV m block transaction msg fence' first' key).
{ intros key[K|K];[now left|right;refine(YqK en m _ _ _ _ _ _ _ K)].
intros X H;exact(YSi en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
destruct(YliA input ctxt s0 k m y rv lower block pl' rows' n' bo' arr' transaction journal builder' msg fence' first' sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR)(Lift _ RR)Order Buf Before After J Cap')as(_ & Pass & Warm).
pose proof(proj1 Initial)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & Tx & _).
pose proof Original as(hp & _ & _ & _ & H & A & L & _ & _ & _ & _ & _ & B0 & Tx0 & _).
change(globals m)with(globals x)in B,Tx;rewrite B0 in B;rewrite Tx0 in Tx;injection B as <-;injection Tx as <-.

split.
- refine(YliG m y bs tx msg fence' first'
(YR bs pl' rows' n' bo' arr' tx journal builder' fence' first')fence first
(YR bs pl rows n bo arr tx log builder fence first)Warm Pass(proj1 Initial)_).
exact(YTM x m _ _ _ _ _ _ _ _ _ _ _ _ hp hp Original H H A(conj(N.le_refl _)L)
eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).

- exact(YMJ x m y msg(Ybzq x m msg eq_refl eq_refl eq_refl eq_refl)Warm).
Qed.
End Qbux.

Module QaW7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Import Qbz9 Qbuw QbAa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa8G Qbux QaXX.
End QaW7.

Module Qbxl.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbK QfD QAf Q2J Qvm Qai QbG Qaw Qjm QA5 QdE Qft QZK QiX QbF QY QbB QcQ QDD QU QZ QaQ QbD QmU QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap QgB.
Definition opened_child_layout {F}(t:state 64 F)child:=
YG child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Import QatK QY QaE.
Theorem YdIE input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall m,Ya x(strlit "msg")m ->
Yj t child 112=panSem.Word m /\w2n m+176<=scratchStart /\
YD t child /\exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
set(en:=set_locals ls(dec_clock x))in *.
assert(Visit:reached QG.entry_call start YfI en).
{ eapply reached_child;[exact Site|unfold YnZ;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YX9 en t _ Run)as Strict.
pose proof(Y3X start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg /\Ya en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Y8j in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye4 v(eq_sym Shape))as[msg ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & msg & Arg & Msg).
destruct(YbAb start x msg C Site Arg)as(proc & Clock & At & Ptr & _).
assert(Ord:clock en<=clock x)by(unfold en;cbn[clock set_locals dec_clock set_clock];lia).
pose proof(YbMu start proc msg(lower+1)M(YQQ start(lower+1)M B U P)
ltac:(lia)At Ptr)as Extent.
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI en(strlit "ev")D Visit ltac:(cbn;auto))as(parent & Ev).
intros m Mx;unfold Ya in Mx,Arg;rewrite Mx in Arg;injection Arg as <-.
destruct(Ybst en t parent(n2w 0)m _ Me Arena Extent Ev Cur Kind Msg Run)
as(ev & rec & E & Active & Current & Gap & Cells & Value & _).
injection E as <-;exact(conj Value(conj Extent(conj Active(ex_intro _ rec(conj Current Gap))))).
Qed.
End Qbxl.

Module QbHl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.


 
Import Qe6 Qq5 QpU.

Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.

Import Qae Qnt Qa8G Qvz Qbo Qad QAs Qbg QdY Qnl Qac.
Lemma YhxT {F}(s en:state 64 F)msg:
globals en=globals s ->memaddrs en=memaddrs s ->be en=be s ->
(forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->
YaL7 s msg ->YaL7 en msg.
Proof.
intros G D B Keep(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
(R & Ix & Fl & Links) & J & From & To & SR & RR).
pose proof R as(hp & old & fresh & warm & Ptr & A & Limit & _ & _ & _ & Mf & Fh & _).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n Yy)with scratchStart in Limit;lia. }
assert(Lift:forall key,YcL bs key \/YiV s bs tx msg fence first key ->
YcL bs key \/YiV en bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(YqK s en _ _ _ _ _ _ _ K)].
intros X H;exact(proj1(Yxg s en bs tx msg fence first hp hp Frame X H)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,recipient.
refine(conj(YrL s en bs pl rows n bo arr tx log builder msg fence first hp hp R Ix Fl Links Frame)
(conj _(conj _(conj _(conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QbHl.

Module QaY3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Import Qbz9 Qbuw QbAa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
End QaY3.

Module Qa0k.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Import Qbz9 Qbuw QbAa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.


 
Import Qe6 Qq5 QpU.

Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.

Import QaY3.
End Qa0k.

Module Qa1g.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Import Qbz9 Qbuw QbAa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.


 
Import Qe6 Qq5 QpU.

Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.

Import QaY3.
Import Qa0k QYT QvR.
End Qa1g.

Module Qa12.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Import Qbz9 Qbuw QbAa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.


 
Import Qe6 Qq5 QpU.

Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.

Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.
End Qa12.

Module Qa1h.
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
Import Qkh QaV9 Qb9 QY Qqa Qnl QXX QeR QbW QS6 Qnu QaG QaR Qar QaO Qad Qbm QaT.
Open Scope N_scope.





Import Qbf Qa4 Qnt QbT Qdp Qaq QMq.
Lemma YbLt {F}(s:state 64 F)bs tx msg fence first addr owns:
aligned 3 addr ->Yb5 20 owns addr ->YZ s bs tx msg fence first owns ->
YiV s bs tx msg fence first addr.
Proof.
intros Al(Size & Cover)(hp & old & fresh & warm & Ptr & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tx & W & Gr & ND & Bounds).
split;[exact Al|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
assert(Lane:forall j,j<20 ->j mod 8=0 ->
exists b len,owns b len /\w2n b<=w2n addr+j /\w2n addr+j+8<=w2n b+len).
{ intros j J Mod.
destruct(Cover _(ex_intro _ j(conj J eq_refl)))as(b & len & O & L & H).
exists b,len;split;[exact O|].
rewrite(Ynn addr 20 j Size J)in L,H.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod j 8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia. }
destruct(Lane 0 ltac:(lia)eq_refl)as(b0 & l0 & O0 & L0 & H0).
destruct(Lane 8 ltac:(lia)eq_refl)as(b1 & l1 & O1 & L1 & H1).
destruct(Lane 16 ltac:(lia)eq_refl)as(b2 & l2 & O2 & L2 & H2).
exists(fun p len=>p=addr /\len=24);split;[|auto].
exists hp,old,fresh,warm.
refine(conj Ptr(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tx(conj W(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & Apart);split;[exact R|].
intros b len c k[-> ->]Seg.
pose proof(Apart _ _ c k O0 Seg);pose proof(Apart _ _ c k O1 Seg);pose proof(Apart _ _ c k O2 Seg).
destruct R as(Base & _ & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide c k Seg)as(_ & SizeK & _).
unfold YS in *;lia.
- intros b len[-> ->];pose proof(Bounds _ _ O0);pose proof(Bounds _ _ O2);lia.
Qed.
End Qa1h.

Module QaTU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY Qwg QU Qap QaR3 QaZ QdN Qf0 QaQ Qdy Qai QdW Qcf QJ Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa0j Qbcq.
Import QaSF Qbiu.
Import Qaf QT QaUH Qbuv Qfm QkT QSL Qao Qeg Qaq Qar Qaa QQ QaE.
Import Qbxk Qeo Qe6.
Import Qbz9 Qbuw QbAa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa8G Qbux QaXX.
Import QaW7 QbHl Qbl Qbg.
Import QND QaV Q6n QhN Qbe Qcv QdH Qd1 Qbv QN5 Qap Qeq QaF QaJ Qak QY QU Qce Qah Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.


 
Import Qe6 Qq5 QpU.

Import Qahg QfD QDD Qbxl Qft QhL Qcf QaH Qay QcW.

Import QaY3.
Import Qa0k QYT QvR.
Import Qa1g.

Import alignment.
Import Qa12 Qa1h QbHk QNW QaT Qeu Qng Qg6 Qad.
End QaTU.

Module Qa13.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY QT Qwg QU Qns Qap QaN Qg6 QaBo QaTU QaZ QdN Qeg QvR Qf0 QaQ Qdy QdH QdW Qcf QkT Qao QJ Qbv Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa8G Qeu Qng QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcC.
End Qa13.

Module QCK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qas QY QT Qwg QU Qns Qap QaN Qg6 QaBo QaTU QaZ QdN Qeg QvR Qf0 QaQ Qdy QdH QdW Qcf QkT Qao QJ Qbv Qac Qag QDD Qcl Qa8 QfD Qft QhL QrV QN QG Qa8G Qeu Qng QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QcC.

Import Qa13 QEz Qa7d.

Import QQ Qaj Qawd Qau Qai.
Definition Yhyc(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y2E start pre m env first lower bs pl rows n bo arr ws cells ->
YcB pre bs /\(Yau m ->Yau env).
End QCK.

Module Qcv6.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import SourceAllocation.

Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG Qai Qcy QJ QN Qaj QbK.
Import Qap QaQ QaE Qaa Qbj Qa5 QbE.
Import Qc6 QaN Qfg Qeo Qe6 Qhn.
Import Qfm QcE Qbl QbG Qld.
Import QiD QapH Qkm QCK.
Import Qxj Qms Qnb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Theorem YgZG(start:state 64 HostMemory.HostMemory)cut:
Ymi start(cut+1) ->
forall head pre child,reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->Yal Yap pre=true ->
cut+1<=clock pre ->YD(dec_clock pre)child ->YBQ(dec_clock pre)child.
Proof.
intros Warm head pre child At Past On Time Ev.
pose proof(YaH _ _ _ _(Ycf head pre Past))as Ck.
destruct(Warm head At ltac:(lia))as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
exact(YhwR bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)child Ev
(YIg bs pl rows n bo arr tx log builder msg fence first head(cut+1)Mh Seed Fin Oth pre Past On Time)).
Qed.
 
End Qcv6.

Module QTe.
Import Lia.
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
Import SourceSemantics Parameters.

Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.





Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import panSem.
Import QY Qbj Qa5 Qac QG QN QQ.
Import Qap QZ QaE QaQ QJ Qaf Qaa.
Import Qcy QbG Qcz QbH Qjy Qld QoX.
Import Qbl QmV QdC QcB Qaj Qau Qai.
Import Qae QbK QFR QMl Qky QjZ QaN.
Import QbA QJq Qp2 QaY QcE QAq.
Import Qhn QAd Qsm QiU Qex QqQ.
Import Qo9 Qkm Qcv6 Qnb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Lemma Yfzn {F}p(s:state 64 F)q u:child_run p s q u ->forall kind f args,p=panLang.Call kind f args ->clock u+1<=clock s.
Proof.
intros R kind0 f0 args0 E.
destruct R as[| | | |kind f args s body ls rt Ent| | | |dst tag key h f args s body ls rt exn u sh Ent Run Shape Eq Valid| ];try discriminate E.
- pose proof Ent as(vs & Get & Look & Tick);change(clock s-1+1<=clock s);lia.
- pose proof Ent as(vs & Get & Look & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock u<=clock s-1)in Le;change(clock u+1<=clock s);lia.
Qed.
 
Theorem Yi1w input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(lower+1) ->Ycmp start ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Qcz.finish_body fin ->lower<=clock fin ->
exists ev rec,YD fin ev /\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YG ev /\
YWP(Y8(memory fin)rec 48)(Y8(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YaA6 start fin C Site)as(head & pre & call & AtHead & Prefix & On & Route & Edge & Fin).
assert(Loop:reached driver head Ycc pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YasN|].
destruct(YeF a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeF pre On)as(w & G & Nz & Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaH _ _ _ _ Inside)as Clock;pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Route))as Site0;change(clock call<=clock pre-1)in Site0.
pose proof(Yfzn _ _ _ _ Edge _ _ _ eq_refl)as Two.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev & rec & Ev & Cur & Fr & Lo & Gap & Valid).
pose proof(YN _ _ C _ _ Iter)as Ci.
assert(EvFin:YD fin ev)by exact(eq_trans(YaHd _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Yetw _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yj fin rec off=Yj pre rec off).
{ intros off Small;destruct(classic(YWZ(dec_clock pre)))as[Clean|Dirty].
- pose proof(YbV6(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);now rewrite E.
- apply(Yf6b input ctxt s0 k(lower+1)head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YWs _ _ _ C Site CurFin)as(kind & Kind & NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold Y8 in *;change(YWP(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
 
Theorem Ygrs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaXC start ->(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yf1 start(lower+1)) ->Ycmp start ->Ygw start.
Proof.
intros D start Out Layout Records tag s Live Site U P;destruct tag.
- exact(Out _ _(or_introl eq_refl)Site U P).
- exact(Out _ _(or_intror eq_refl)Site U P).
- apply YgP8;intros sp fp S Fm.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YiKU start s sp fp C Site(YdK1 _ _ _ _ S Fm))as(fin & r & At & T & Rc & M48 & M56).
destruct(Yi1w input ctxt s0 k(clock s)fin D(Layout(clock s)U P)Records U P At T)as(ev & rec & _ & Cur & _ & Valid).
rewrite Cur in Rc;injection Rc as <-.
change(YWP(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true)in Valid.
rewrite M48,M56 in Valid;exact(Yg02 sp fp Valid).
- contradiction Live;reflexivity.
Qed.
 
Definition YTL(start:T)(cut:N):Prop:=
Ymi start(cut+1) /\Yf1 start(cut+1) /\YbV3 start cut.
 
Theorem Yi21(start:T):
code start=Yi ->YTL start 0 ->Yf1 start 0.
Proof.
intros C(Warm & (_ & Replay & _) & Made);split;[exact(YgZG start 0 Warm)|split;[|exact Made]].
intros head pre site fin child H P On Time Route Fs Fin Ev Need.
destruct(N.le_gt_cases(0+1+1)(clock pre))as[Late|Low];[exact(Replay head pre site fin child H P On Late Route Fs Fin Ev Need)|exfalso].
assert(Loop:reached driver head Ycc pre).
{ clear - P;induction P as[|a b P IH E S];[apply YasN|].
destruct(YeF a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
pose proof(YN _ _ C _ _(Yn _ _ _ _ _ _ H Loop))as Cp.
destruct(Ya4i(dec_clock pre)site Cp Route)as(mid & ep & Step & _ & Run & _).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock mid<=clock pre-1)in Le.
apply(Yaw0 _ _ _ _ _ Run);lia.
Qed.
 
Theorem Ya1C input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YaXC start ->
(forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YTL start lower) ->
Ycmp start ->Ygw start /\Yf1 start 0.
Proof.
intros D start Out Timed Records.
pose proof(Ygrs input ctxt s0 k D Out(fun lower U P=>proj1(proj2(Timed lower U P)))Records)as Pairs;split;[exact Pairs|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Pairs))as[U P].
destruct(Ya6w QG.entry_call start 0 1 ltac:(lia)U P)as(U1 & P1).
exact(Yi21 start(proj1 M) (Timed 0 U1 P1)).
Qed.
End QTe.

Module Qbj1.
Import Qa5l.
Import QTe QFR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai Qaa QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.

Local Opaque YaTK baselineSubmission YT6.
Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Lia.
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
Import SourceSemantics Parameters.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaE QaQ QJ Qaf.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qhn QAd Qnb Qsm.
Open Scope N_scope.

Open Scope N_scope.

Import Qbj Qa5 QaE Qcz Qjy Qap QbE Qce QaZ QJ Qaa Qsm Qnb.
Lemma YhhT input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ycmp start ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Qcz.finish_body fin ->lower<=clock fin ->
exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start Records U P Site T.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YaA6 start fin C Site)as(head & pre & call & AtHead & Prefix & On & Route & Edge & Fin).
assert(Loop:reached driver head Ycc pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YasN|].
destruct(YeF a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeF pre On)as(w & G & Nz & Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaH _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev & rec & Ev & Cur & Fr & Lo & Gap & Valid).
pose proof(YN _ _ C _ _ Iter)as Ci.
assert(EvFin:YD fin ev)by exact(eq_trans(YaHd _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Yetw _ _ Ci Inside)Cur).
exists rec;exact(conj CurFin Lo).
Qed.
End Qbj1.

Module Qgi.
Import Qa5l.
Import QTe QFR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai Qaa QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.

Local Opaque YaTK baselineSubmission YT6.
Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaE QaQ QJ Qaf.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qhn QAd Qnb Qsm.
Open Scope N_scope.
Open Scope N_scope.
Import Qbj Qa5 QaE Qcz Qjy Qap QbE Qce QaZ QJ Qaa Qsm Qnb.
Import Qbj1.
Import Qxd QcY.

 
Definition covered_starts(P:_ ->_ ->_ ->_ ->Prop):Prop:=
forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Y1Y input=18 ->YPD input=62 ->le64 input 474<=200000000 ->Yyj input<=134217712 ->
forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWV res out -> P input ctxt s0 k.

 
Definition Yham credit(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=
let start:=set_clock k s0 in let root:=QG.entry_call in
YcDK start credit /\YaXC start /\
(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->Yduo start(lower+1)) /\
(Ygw start ->YazX root start credit) /\
(forall b,reached root start YaW b ->YlA YaW b(YiJ start)YagU) /\
YcHP start /\(Ygw start ->YbSD start) /\
(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YTL start lower).

 
Definition Indexed(_:N):Prop:=covered_starts(Yham YSQ).

Theorem Yle4 credit score:
YgKk credit=Some score ->
(forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Y1Y input=18 ->YPD input=62 ->le64 input 474<=200000000 ->Yyj input<=134217712 ->
forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWV res out ->
let start:=set_clock k s0 in let root:=QG.entry_call in
YcDK start credit /\YaXC start /\
(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->Yduo start(lower+1)) /\
(Ygw start ->YazX root start credit) /\
(forall b,reached root start YaW b ->YlA YaW b(YiJ start)YagU) /\
YcHP start /\(Ygw start ->YbSD start) /\
(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YTL start lower)) ->
covered_starts(Yham credit).
Proof. intros _ Producer;exact Producer. Qed.
End Qgi.

Module Qgl.
Import Qa5l.
Import QTe QFR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Open Scope N_scope.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai Qaa QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7l QkF QtE QeP Qb2.

Local Opaque YaTK baselineSubmission YT6.
Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaE QaQ QJ Qaf.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qhn QAd Qnb Qsm.
Open Scope N_scope.
Open Scope N_scope.
Import Qbj Qa5 QaE Qcz Qjy Qap QbE Qce QaZ QJ Qaa Qsm Qnb.
Import Qbj1.
Import Qxd QcY Qgi QsH.
 
Lemma Yb9(P Q:_ ->_ ->_ ->_ ->Prop):(forall input ctxt s0 k,P input ctxt s0 k ->Q input ctxt s0 k) ->covered_starts P ->covered_starts Q.
Proof. intros Step H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact(Step _ _ _ _(H input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)). Qed.
Lemma YaI(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts P ->covered_starts Q ->covered_starts(fun input ctxt s0 k=>P input ctxt s0 k /\Q input ctxt s0 k).
Proof. intros A B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;split;[exact(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)|exact(B input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)]. Qed.
Definition start_setup(input:InputBlob)ctxt(s0:state 64 HostMemory.HostMemory) (k:N):Prop:=
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Lemma Yh1:covered_starts start_setup.
Proof. intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good;exact D. Qed.

 
Definition Ygu(_:InputBlob) (_:list(stcname*struct_info)) (s0:state 64 HostMemory.HostMemory)k:Prop:=
let start:=set_clock k s0 in let root:=QG.entry_call in
mapped start /\Ygw start /\Ycd2 start /\YbQO start /\
Y6H root start /\
(forall h,reached root start(Yh guestFn_run_frames)h ->mapped h ->exists n,Yfv h n /\n<=YSQ) /\
Ycj root start(Yh guestFn_mpt_set)YaKB /\
Ycj root start(Yh guestFn_mpt_root)Y6T /\
Ycj root start(Yh guestFn_htab_truncate) (8+YabR(2^64)) /\
(forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->Y7 u).
End Qgl.

Module QmQ.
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
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QbVX QBz QhZ Qa40 Qtk QBx QMd Qb0 Qxn Qyt.
Import QjV Qgi Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 

 
Definition Yfpr(P:state 64 HostMemory ->Prop):Prop:=
YfIE(fun input out=>forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWV res out ->P(set_clock k s0)).
 
Definition Yjj p n:Prop:=covered_starts(fun _ _ s0 k=>Ycj QG.entry_call(set_clock k s0)p n).

Inductive phase:=
| Oversized  
| Main  
| Merkle  
| Attempt  
| Init  
| Header  
| Block  
| Transactions  
| PayloadTrie  
| SystemCall  
| Withdrawals  
| Requests  
| AccessList  
| AccessCheck  
| StateRoot.  
Definition prices:=phase ->N.
Definition Ye36(a b:phase):bool:=match a,b with
| Oversized,Oversized|Main,Main|Merkle,Merkle|Attempt,Attempt|Init,Init|Header,Header|Block,Block
| Transactions,Transactions|PayloadTrie,PayloadTrie|SystemCall,SystemCall|Withdrawals,Withdrawals
| Requests,Requests|AccessList,AccessList|AccessCheck,AccessCheck|StateRoot,StateRoot=>true | _,_=>false end.
Lemma YkXZ a b:Ye36 a b=true ->a=b.
Proof. destruct a,b;(reflexivity || discriminate). Qed.

 
Definition Y0L(p:prices) (f:mlstring):N:=
if bool_decide(f=Yady)then p Transactions
else if bool_decide(f=strlit "build_mpt_indexed")then p PayloadTrie
else if bool_decide(f=strlit "process_unchecked_system_transaction")then p SystemCall
else if bool_decide(f=strlit "process_withdrawals")then p Withdrawals
else if bool_decide(f=strlit "process_general_purpose_requests")then p Requests
else if bool_decide(f=strlit "build_block_access_list_rlp")then p AccessList
else if bool_decide(f=strlit "validate_block_access_list_gas_limit")then p AccessCheck
else p StateRoot.

Definition phase_ok(ph:phase) (n:N):Prop:=match ph with
| Oversized=>forall input out,1073741808<Yyj input ->Ybf8 input out n
| Main=>Yfpr(fun start=>forall hash verify,
Ycj QG.entry_call start(Yh guestFn_htr_new_payload_request)hash ->
Ycj QG.entry_call start(Yh guestFn_verify_stateless_new_payload)verify ->
Ycj QG.entry_call start(Yh guestFn_main) (n+hash+verify))
| Merkle=>Yfpr(fun start=>Ycj QG.entry_call start(Yh guestFn_htr_new_payload_request)n)
| Attempt=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall init header block,
Ycj QG.entry_call start(Yh guestFn_state_init)init ->
Ycj QG.entry_call start(Yh guestFn_payload_header)header ->
Ycj QG.entry_call start(Yh guestFn_execute_block)block ->
Ycj QG.entry_call start(Yh guestFn_run_attempt) (n+init+header+block))
| Block=>covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall cost,
Yafd QG.entry_call start cost ->Ycj QG.entry_call start YeU(4+cost Yady) ->
Ycj QG.entry_call start Yjd(open_value cost(n,YaFP)))
| Init=>Yjj(Yh guestFn_state_init)n
| Header=>Yjj(Yh guestFn_payload_header)n
| Transactions=>Yjj YeU(4+n)
| PayloadTrie=>Yjj(Yh guestFn_build_mpt_indexed)n
| SystemCall=>Yjj(Yh guestFn_process_unchecked_system_transaction)n
| Withdrawals=>Yjj(Yh guestFn_process_withdrawals)n
| Requests=>Yjj(Yh guestFn_process_general_purpose_requests)n
| AccessList=>Yjj(Yh guestFn_build_block_access_list_rlp)n
| AccessCheck=>Yjj(Yh guestFn_validate_block_access_list_gas_limit)n
| StateRoot=>Yjj(Yh guestFn_compute_state_root)n
end.
Definition YHQ(p:prices):Prop:=forall ph,phase_ok ph(p ph).

Definition replaced(p:prices) (ph:phase) (n:N):prices:=fun x=>if Ye36 ph x then n else p x.
Theorem YBZ p ph n:YHQ p ->phase_ok ph n ->YHQ(replaced p ph n).
Proof. intros H Here x;unfold replaced;destruct(Ye36 ph x)eqn:E;[apply YkXZ in E;subst x;exact Here|exact(H x)]. Qed.

Definition YedM(p:prices):N:=p Block+(2*p SystemCall+p Transactions+p Withdrawals+p Requests+p AccessList+p AccessCheck+p StateRoot+3*p PayloadTrie).
Definition Yebh(p:prices):N:=p Attempt+p Init+p Header+YedM p.
Definition entry_total(p:prices) (attempt:N):N:=1+(p Main+p Merkle+(attempt+119)).
Definition YbmP(p:prices):N:=N.max(p Oversized) (entry_total p(Yebh p)).

Lemma YhMa p:open_value(Y0L p) (p Block,YaFP)=YedM p.
Proof.
unfold open_value,YaFP;cbn[fst snd map fold_right].
change(Y0L p(strlit "$transaction_loop"))with(p Transactions).
change(Y0L p(strlit "build_mpt_indexed"))with(p PayloadTrie).
change(Y0L p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
change(Y0L p(strlit "process_withdrawals"))with(p Withdrawals).
change(Y0L p(strlit "process_general_purpose_requests"))with(p Requests).
change(Y0L p(strlit "build_block_access_list_rlp"))with(p AccessList).
change(Y0L p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
change(Y0L p(strlit "compute_state_root"))with(p StateRoot).
unfold YedM;lia.
Qed.

Local Ltac named_callee D name fn args ret Bound:=
let Fn:=fresh in assert(Fn:FLOOKUP Yi(strlit name)=Some(args,(Yh fn,ret)))by(vm_compute;reflexivity);
rewrite Fn in D;injection D as _ <- _;exact Bound.
Lemma Yedt(start:state 64 HostMemory)p:let root:=QG.entry_call in
Ycj root start(Yh guestFn_build_mpt_indexed) (p PayloadTrie) ->
Ycj root start(Yh guestFn_process_unchecked_system_transaction) (p SystemCall) ->
Ycj root start(Yh guestFn_process_withdrawals) (p Withdrawals) ->
Ycj root start(Yh guestFn_process_general_purpose_requests) (p Requests) ->
Ycj root start(Yh guestFn_build_block_access_list_rlp) (p AccessList) ->
Ycj root start(Yh guestFn_validate_block_access_list_gas_limit) (p AccessCheck) ->
Ycj root start(Yh guestFn_compute_state_root) (p StateRoot) ->
Yafd root start(Y0L p).
Proof.
cbv zeta;intros T S W R A C O f args q sh Member D.
unfold Y9P in Member;cbn[map List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- change(Y0L p(strlit "process_unchecked_system_transaction"))with(p SystemCall).
named_callee D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)]One S.
- change(Y0L p(strlit "process_withdrawals"))with(p Withdrawals).
named_callee D "process_withdrawals" guestFn_process_withdrawals[(strlit "pl",One)]One W.
- change(Y0L p(strlit "process_general_purpose_requests"))with(p Requests).
named_callee D "process_general_purpose_requests" guestFn_process_general_purpose_requests(@nil(mlstring*shape))One R.
- change(Y0L p(strlit "build_block_access_list_rlp"))with(p AccessList).
named_callee D "build_block_access_list_rlp" guestFn_build_block_access_list_rlp(@nil(mlstring*shape)) (Comb[One;One])A.
- change(Y0L p(strlit "validate_block_access_list_gas_limit"))with(p AccessCheck).
named_callee D "validate_block_access_list_gas_limit" guestFn_validate_block_access_list_gas_limit[(strlit "block_gas_limit",One)]One C.
- change(Y0L p(strlit "compute_state_root"))with(p StateRoot).
named_callee D "compute_state_root" guestFn_compute_state_root[(strlit "out",One)]One O.
- change(Y0L p(strlit "build_mpt_indexed"))with(p PayloadTrie).
named_callee D "build_mpt_indexed" guestFn_build_mpt_indexed[(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)]One T.
Qed.

 
Lemma YdtM(s:state 64 HostMemory)n:mapped s ->
Ycj QG.entry_call s(Yh guestFn_main)n ->
Qdx.YbV s QG.entry_call(1+n).
Proof.
intros M Body r t k.
refine(Y6m QG.entry_call s(fun _ _=>None) (YcZA(strlit "main")n)_ QG.entry_call(1+n)Logic.I eq_refl s r t k(reached_root _ _)M).
intros f args q sh price Decl Q;unfold YcZA in Q;destruct(bool_decide _)eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as <-.
named_callee Decl "main" guestFn_main(@nil(mlstring*shape))One Body.
Qed.

Theorem Yj9q p:YHQ p ->Ydo2(YbmP p).
Proof.
intros H input Gas out events E O.
destruct(N.ltb_spec 1073741808(Yyj input))as[Big|Fits].
{ apply(YcF0 input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(YcF0 input out(entry_total p(Yebh p)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Try:Ycj QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (Yebh p)).
{ destruct(YbxH input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(YeBv input ctxt s0 k u D Path);congruence. }
unfold YbxH in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YPD input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k)by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _(H Attempt));[exact(Use _(H Init))|exact(Use _(H Header))|].
rewrite <-YhMa;apply(Use _(H Block)).
- exact(Yedt(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests))
(Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
- exact(Use _(H Transactions)). }
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (Yd6b _ _ _ Try))as Whole.
exact(YdtM(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work).
Qed.
End QmQ.

Module QdE6.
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
| crepLang.While e q => comparison_cost e + 2 + post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some(_,None)=>1+(fee name+post-rate) | Some(_,Some(_,h))=>3+(fee name+N.max post(seg h post)-rate)end
| crepLang.Return es => comparisons es
| crepLang.Raise _ | crepLang.Break _ | crepLang.Continue _ => 0
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max(cycles q) (cycles r)
| crepLang.While e q => N.max(comparison_cost e+seg q 0) (cycles q)
| crepLang.Call(Some(_,Some(_,h)))_ _ => cycles h
| _=>0 end.
Definition due {A} (r:option A)post:N:=match r with None=>post|_=>0 end.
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
assert(paid : lower p sb + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | | n | n | vs | eid | f]|];try(injection E as <- _;congruence).
all: destruct k as[[rts[[tag h]|]]|];cbn[YzP]in *.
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
all: try solve[destruct outcome;[cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia|repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;discriminate]].
- unfold Yaji. destruct(crepSem.eval s e)as[w|]; [|injection E as <- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as <- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay : o<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o; [injection E as <- <-;cbn[due]in *;lia|]. cbn[due]in left.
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
pose proof(IHp entry x st 0 C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid : comparison_cost e+grade_layer lower p entry <= rate*(crepSem.clock s-crepSem.clock st)).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHf];try solve[injection E as <- <-;cbn[due];lia].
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
End QdE6.

Module QdE7.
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
Import QaNI QdE6.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))FrontendCrep.crep.
Definition fee_step r(f:funname->N):=
let m:=alist_to_fmap(List.map(fun p=>(fst p,seg f r(snd p)0))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r(fees r k)end.
Definition fee38:=fees 38 4.
Definition entry_ok(f:funname->N) (p:funname * crepLang.prog 64):=
andb(N.leb(seg f 38(snd p)0) (f(fst p))) (N.leb(cycles f 38(snd p))38).
Lemma checked_table:List.forallb(entry_ok fee38)prgs=true /\ fee38(strlit "main")<=38.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate38 : table_rate fee38 38(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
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
r<>Some crepSem.Error -> guest_entry_grade input mem k<=38*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YCJ input mem))in *.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in run.
pose proof(crep_steps_bound fee38 38 _ rate38(crepLang.Call None(strlit "main") []) (YHR s)r(YHR u))as B.
assert(C:crepSem.code(YHR s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold YHR;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YCJ input mem)).
rewrite Ybsb;reflexivity. }
specialize(B C(N.le_0_l _)run ok).
assert(Z:seg fee38 38(crepLang.Call(a:=64)None(strlit "main") [])0 = 0).
{ change(0+(fee38(strlit "main")-38)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QdE7.

Module Qbr2.
 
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
Import Qb1e Qb1f QG QfX Qaj.
Import QbkL.
Local Opaque structured simplified guestAst sourceDeclarations.

 
Definition Yadb input out C := forall ctxt s0 k res t,
decs_stcnames[]guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
evaluate(entry_call,set_clock k s0)=(res,t) -> YWV res out -> k<=C+clock t.

Theorem Ylp7 input out events cap :
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
exists c0 res ct,evaluate_decls(set_structs[] (sourceInitialState input))structured=Some c0 /\
evaluate(entry_call,set_clock cap c0)=(res,ct) /\
YWV res out /\ events=io_events(ffi ct).
Proof.
intros price original. destruct(QG.Ylf3 input out events cap original price)
as(ctx & s0 & r & t & C & D & E & O & obs). rewrite guest_ast_structs_empty in C;injection C as <-.
destruct(Ylp5 input s0 _ _ _ D E ltac:(intros ->;exact O))as(c0 & ct & decls & run & clk & same).
exists c0,r,ct;repeat split;try assumption;now rewrite same.
Qed.
Theorem YiWu input mem ls out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr = mem addr) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
exists ctx s r t,
decs_stcnames[]FrontendGlobals.globals=Some ctx /\
evaluate_decls(set_structs ctx(Yb3k input mem ls))FrontendGlobals.globals=Some s /\
evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YWV r out /\ events=io_events(ffi t).
Proof.
intros M price src. destruct(Ylp7 input out events cap price src)as(c0 & r & ct & D & E & O & obs).
pose proof(YiZb input mem ls cap M ltac:(rewrite src;discriminate))as walk.
assert(priced : YaPK cap(sourceInitialState input) (strlit "main")structured = Some(r,events)).
{ unfold YaPK;rewrite Ylp4,D. unfold Yan8;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YfWV _ _ _ _ _ _ priced)as(ctx & s & t & C & A & R & same).
exists ctx,s,r,t;repeat split;try assumption;symmetry;exact same.
Qed.
End Qbr2.

Module QbY0.
 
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
Import Qb1e Qb1f QG QfX Qaj.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import QbkL.
Import QaMa Qbr2.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Theorem Ycko input mem out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (YCJ input mem))=(res,u) /\
Ydqc res out /\ events=io_events(crepSem.ffi u).
Proof.
intros M price src. destruct(YiWu input mem FEMPTY out events cap M price src)
as(ctx & st & r & final & C & D & E & O & obs).
destruct(YfLB(SUC cap) (Yb3k input mem FEMPTY)
(YCJ input mem)FrontendGlobals.globals(strlit "main")ctx st r final out)
as(res & u & run & out_ok & clocks & fs).
- unfold state_rel;repeat split;reflexivity.
- rewrite <-globals_eq;apply pan_globalsProof.ALL_DISTINCT_compile_top,YfbT.
- reflexivity.
- rewrite Ybsb,YiZj;reflexivity.
- reflexivity.
- reflexivity.
- rewrite <-globals_eq;apply pan_globalsProof.compile_top_localised.
- rewrite <-globals_eq;apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact YiWr.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite <-fs].
Qed.
End QbY0.

Module QcK0.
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
Theorem loop_run_at_clock input mem target_mem out events cap :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YCJ input mem)) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
let k:=SUC cap in
exists ck r u,ck<=guest_entry_grade input mem k /\
evaluate(loopLang.Call None(Some first_name) []None,Yam8 input mem(k+ck)target_mem)=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Ycko input mem out events cap source_mem priced src)as(r & u & E & O & obs).
assert(ok : r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YCJ input mem))in *.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in simp.
set(t:=Yam8 input mem k target_mem).
assert(R : rels(YHR s)t Ybfo LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(code_rel2 Ybfo(crepSem.code(YCJ input mem))
(fromAList(compile_prog(ISA riscv_config)FrontendCrep.crep))).
rewrite Ybsb,loops_eq;exact YiB4.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck & final & B & run & S & rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] => change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yeq1 in run.
exists ck,(nc_res r),final;split; [exact B|]. split; [exact run|].
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End QcK0.

Module QbDI.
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

 
Definition YbKr input ms(B:N) : Prop := exists n out ms' io,
n<=B /\ targetSem.evaluate(machineConfig baselineSubmission) (sourceFfi input)n ms=(Halt out,(ms',io)).

Lemma YdHg input ms B C : B<=C -> YbKr input ms B -> YbKr input ms C.
Proof. intros L(n & out & m & io & bound & run);exists n,out,m,io;split;[lia|exact run]. Qed.

Theorem YfYG B :
(forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> YbKr input ms B) ->
Certificate baselineSubmission infinity ->
Certificate(YT6 baselineSubmission(23077+B)) (finite(23077+B)).
Proof.
intros halts baseline. apply YiL0;[exact baseline|].
intros input G out events E Cov ms Rel. destruct(halts input G out events E Cov ms Rel)as(n & o & m & io & bound & run).
pose proof(targetProps.evaluate_clock_le _ _ _ _ _ _ _ _ run ltac:(discriminate)bound)as done_.
unfold YalC;rewrite done_;discriminate.
Qed.

 
End QbDI.

Module QbTQ.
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

 
End QbTQ.

Module QcK1.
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
 
Definition premium(name:funname) : N :=
if bool_decide(name=strlit "op_dispatch")then 82 else 0.
Section Segments.
Context {a : N}.
Fixpoint segment_cost(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + segment_cost q
| crepLang.Seq q r => segment_cost q + segment_cost r
| crepLang.If e q r => comparison_cost e + N.max(segment_cost q) (segment_cost r) + 1
| crepLang.While e q => comparison_cost e + 2
| crepLang.Call k name es => premium name + comparisons es + match k with
| None=>0 | Some(_,None)=>1 | Some(_,Some(_,h))=>segment_cost h+3 end
| _ => match crep_block_ticks p with Some x=>x|None=>0 end end.
Fixpoint loop_rate(p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => loop_rate q
| crepLang.Seq q r | crepLang.If _ q r => N.max(loop_rate q) (loop_rate r)
| crepLang.While e q => N.max(comparison_cost e+segment_cost q) (loop_rate q)
| crepLang.Call(Some(_,Some(_,h)))_ _ => loop_rate h
| _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname(list N * crepLang.prog a).
Variable rate : N.
Definition table_rate := forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
segment_cost p<=rate+premium name /\ loop_rate p<=rate.
Definition segment_bound(g : @grader a F)cap := forall p s r u,
crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s <= segment_cost p + rate*(crepSem.clock s-crepSem.clock u).
Lemma cost_chain x y b1 b2 k m n :
m<=k -> n<=m -> x<=b1+rate*(k-m) -> y<=b2+rate*(m-n) ->
x+y<=b1+b2+rate*(k-n).
Proof. intros;replace(k-n)with((k-m)+(m-n))by lia;rewrite N.mul_add_distr_l;lia. Qed.
Lemma call_segment lower cap s k name es r u :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> loop_rate(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate(crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower(crepLang.Call k name es)s <= segment_cost(crepLang.Call k name es)+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[segment_cost].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as <- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as <- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as <- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as <- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ destruct k as[[vs[[eid h]|]]|];cbn[YzP];generalize(rate*(crepSem.clock s-crepSem.clock u));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s))in *.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok : br<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b : crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid : lower p sb <= premium name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | | n | n | vs | eid | f]|];try(injection E as <- _;congruence).
all: destruct k as[[rts[[tag h]|]]|];cbn[YzP]in *.
all: repeat match type of E with context[if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] => destruct(OPT_MMAP f xs)eqn:? in E |- * end.
all: try solve[injection E as <- _;congruence].
all: try solve[injection E as <- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in *.
assert(Cmid : crepSem.code sh=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in *.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u,crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s <= segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u C R cap_ok E ok;
try solve[cbn[segment_cost grade_layer crep_block_ticks];apply N.le_add_r];
try solve[eapply call_segment;eassumption].
all: cbn[segment_cost grade_layer loop_rate]in *;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
- unfold Yaji. destruct(crepSem.eval s e)as[w|]; [|injection E as <- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s |+ (v,w))s)in *.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as <- <-.
specialize(IHp st x t C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay : o<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
pose proof(IHp1 _ _ _ C ltac:(lia)cap_ok A okay)as left.
destruct o; [injection E as <- <-;lia|].
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ cs ltac:(lia)ltac:(lia)E ok). eapply cost_chain;eassumption.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as <- _;congruence].
destruct(negb _)eqn:guard; [|generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [apply N.le_0_l|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in *.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok : x<>Some crepSem.Error)by(intros ->;injection E as <- _;congruence).
assert(entry_clock : crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid : comparison_cost e+grade_layer lower p entry <= rate*(crepSem.clock s-crepSem.clock st)).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs : crepSem.code st=code0)by(rewrite <-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHf];try solve[injection E as <- <-;lia].
all: pose proof(small(crepLang.While e p)_ _ _ cs R ltac:(lia)E ok)as more;
cbn[segment_cost]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p(s : crepSem.state a F)r u,crepSem.code s=code0 -> loop_rate p<=rate ->
crepSem.evaluate(p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all : forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok;eapply all;try eassumption;lia.
Qed.
End Segments.
End QcK1.

Module QdE8.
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
Import QaNI QcK1.
Definition normalized_rate(ds : list(funname * (list N * crepLang.prog 64))) :=
List.fold_right(fun f acc => let p:=crep_arith.simp_prog(snd(snd f))in
N.max(N.max(segment_cost p - premium(fst f)) (loop_rate p))acc)0 ds.
Lemma normalized_rate_sound ds :
table_rate(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap ds)) (normalized_rate ds).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP ds name)as[[args body]|]eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L. induction ds as[|[f[xs q]]ds IH]; [contradiction|].
destruct L as[A|L];cbn[normalized_rate List.fold_right snd fst].
- injection A as -> -> ->;lia.
- specialize(IH L);fold(normalized_rate ds);lia.
Qed.
Theorem guest_loop_rate_value : normalized_rate FrontendCrep.crep=103.
Proof. vm_compute;reflexivity. Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YCJ input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=103*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YCJ input mem))in *.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in run.
pose proof(normalized_rate_sound FrontendCrep.crep)as table.
rewrite guest_loop_rate_value in table.
eapply(crep_steps_bound _ _ table(crepLang.Call None(strlit "main") []) (YHR s)r(YHR u)); [|apply N.le_0_l|exact run|exact ok].
unfold YHR;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YCJ input mem)).
rewrite Ybsb;reflexivity.
Qed.
End QdE8.

Module QcbW.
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


 
Definition word_inputs n : Prop := forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->
YaIO(compiled_word_start input ms)out events n.




 
Definition Yfj3 f n := f*n+1.
 
Definition Yhrt f : Prop := forall n,word_inputs n -> renamed_run_budget(Yfj3 f n).

Theorem word_renamed_runs : Yhrt Yd5Y.
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k & r & u & bound & E & outcome & trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=Yd5Y*n+1 /\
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









 
Definition YeKN f x y n := 23077+(x*Yfj3 f n+y).
Theorem YjSe f x y n : Yhrt f -> native_rate x y -> word_inputs n ->
Certificate(YT6 baselineSubmission(YeKN f x y n)) (finite(YeKN f x y n)).
Proof. intros front rate cost. exact(certificate_at_native_rate x y(Yfj3 f n)rate(front n cost)). Qed.

 







 
End QcbW.

Module QbgJ.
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
Import ZArith.
Import QaCW QaDc Qa87.

 
Definition work(a:N) := (asm_or_cbw a + asm_with_lab a)%type.
Definition Ya5Q {a} (l:line a) : option(work a) := match l with
| Label _ _ _ => None | Asm x _ _ => Some(inl x) | LabAsm y _ _ _ => Some(inr y)end.
Definition Ycrj {a} (cost:work a->N) (l:line a) : N :=
match Ya5Q l with Some x=>cost x | None=>0 end.

Section Weight.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s t u:labSem.state a c ffi_t).

 
Definition YPp s : option(labSem.state a c ffi_t) :=
if labSem.clock s =? 0 then None else
match labSem.evaluate_body(fun t=>(targetSem.TimeOut,t))s with
| (targetSem.TimeOut,t)=>Some t | _=>None end.

Fixpoint weight_f(n:nat)s : N := match n with
| O=>0
| Datatypes.S n=>if labSem.clock s =? 0 then 0 else
match asm_fetch s with None=>0 | Some l=>
Ycrj cost l+match YPp s with Some t=>weight_f n t | None=>0 end end end.
 
Definition YHc s := weight_f(Datatypes.S(N.to_nat(labSem.clock s)))s.

Ltac body_cases :=
repeat match goal with
| |- context[match ?x with _ => _ end] =>
lazymatch x with context[match _ with _ => _ end] => fail | _ => idtac end;
let E := fresh "E" in destruct x eqn:E;cbn beta iota zeta end.



 
Lemma YfUS s u : YPp s=Some u -> labSem.evaluate s=labSem.evaluate u.
Proof.
intro H. rewrite labSem.evaluate_def. change(labSem.evaluate_body labSem.evaluate s=labSem.evaluate u).
unfold YPp in H. destruct(labSem.clock s =? 0)eqn:Z0; [discriminate H|].
unfold labSem.evaluate_body in *. rewrite Z0 in *. revert H. body_cases;intro H;
first[discriminate H|injection H as <-;reflexivity].
Qed.
Lemma Yb2f s u : YPp s=Some u -> labSem.clock s<>0 /\ labSem.clock u=labSem.clock s-1.
Proof.
intro H. unfold YPp in H. destruct(labSem.clock s =? 0)eqn:Z0; [discriminate H|].
split; [apply N.eqb_neq;exact Z0|].
unfold labSem.evaluate_body in H. rewrite Z0 in H. revert H. body_cases;intro H;
first[discriminate H|injection H as <-];
try match goal with E:share_mem_op _ _ _ _=Some(FFI_return _ _,_) |- _=>
apply share_mem_op_clock in E;cbn;rewrite E;reflexivity end;
cbn[labSem.clock inc_pc labSem.dec_clock upd_pc upd_reg set_pc labSem.set_clock labSem.set_regs
labSem.set_code_buffer];rewrite ?asm_inst_clock;reflexivity.
Qed.


 



Lemma YlLH : forall n m s, (N.to_nat(labSem.clock s)<n)%nat -> (N.to_nat(labSem.clock s)<m)%nat ->
weight_f n s=weight_f m s.
Proof.
induction n as[|n IH];intros m s A B; [lia|]. destruct m as[|m]; [lia|]. cbn[weight_f].
destruct(labSem.clock s =? 0); [reflexivity|]. destruct(asm_fetch s)as[l|]; [|reflexivity].
destruct(YPp s)as[t|]eqn:E; [|reflexivity].
apply Yb2f in E as[nz C]. rewrite(IH m t); [reflexivity|lia|lia].
Qed.
Lemma Ybgy s : YHc s=if labSem.clock s =? 0 then 0 else match asm_fetch s with None=>0 | Some l=>
Ycrj cost l+match YPp s with Some t=>YHc t | None=>0 end end.
Proof.
unfold YHc at 1. cbn[weight_f]. destruct(labSem.clock s =? 0); [reflexivity|].
destruct(asm_fetch s)as[l|]; [|reflexivity]. destruct(YPp s)as[t|]eqn:E; [|reflexivity].
apply Yb2f in E as[nz C]. unfold YHc. f_equal. apply YlLH;lia.
Qed.
Lemma YgfZ s u l : asm_fetch s=Some l -> YPp s=Some u ->
YHc s=Ycrj cost l+YHc u.
Proof.
intros F N0. rewrite Ybgy,F,N0. destruct(Yb2f _ _ N0)as[nz _].
rewrite(proj2(N.eqb_neq _ _)nz). reflexivity.
Qed.
Lemma YdCD s l : asm_fetch s=Some l -> YPp s=None -> YHc s<=Ycrj cost l.
Proof. intros F N0. rewrite Ybgy,F,N0. destruct(labSem.clock s =? 0);lia. Qed.

 

 
Definition paid t1 t2(W:N) : Prop := exists ck,forall K,
labSem.evaluate(labSem.set_clock(labSem.clock t1+ck+K)t1)=
labSem.evaluate(labSem.set_clock(labSem.clock t2+K)t2) /\
YHc(labSem.set_clock(labSem.clock t1+ck+K)t1)<=
W+YHc(labSem.set_clock(labSem.clock t2+K)t2).
 
Definition halted t1 res t2(W:N) : Prop := exists ck,
labSem.evaluate(labSem.set_clock(labSem.clock t1+ck)t1)=(res,t2) /\
YHc(labSem.set_clock(labSem.clock t1+ck)t1)<=W.

Lemma YdKU t : paid t t 0.
Proof. exists 0;intro K;rewrite N.add_0_r;split; [reflexivity|lia]. Qed.
Lemma paid_trans t1 t2 t3 V W : paid t1 t2 V -> paid t2 t3 W -> paid t1 t3(V+W).
Proof.
intros[c1 A] [c2 B]. exists(c1+c2);intro K.
destruct(A(c2+K))as[A1 A2], (B K)as[B1 B2].
replace(labSem.clock t1+(c1+c2)+K)with(labSem.clock t1+c1+(c2+K))by lia.
replace(labSem.clock t2+(c2+K))with(labSem.clock t2+c2+K)in A1,A2 by lia.
split; [rewrite A1;exact B1|lia].
Qed.
Lemma Yj4Z t1 t2 V W : V<=W -> paid t1 t2 V -> paid t1 t2 W.
Proof. intros L[ck A]. exists ck;intro K;destruct(A K);split; [assumption|lia]. Qed.


Lemma YcSi t1 t2 res t3 V W : paid t1 t2 V -> halted t2 res t3 W -> halted t1 res t3(V+W).
Proof.
intros[c1 A] (c2 & B1 & B2). exists(c1+c2). destruct(A c2)as[A1 A2].
rewrite N.add_assoc. split; [rewrite A1;exact B1|lia].
Qed.


 

 
Definition one_step t(x:work a)u : Prop :=
(exists l,asm_fetch t=Some l /\ Ya5Q l=Some x) /\
forall K,K<>0 -> YPp(labSem.set_clock K t)=Some(labSem.set_clock(K-1)u).

Lemma YeMq t x u K : one_step t x u -> K<>0 ->
labSem.evaluate(labSem.set_clock K t)=labSem.evaluate(labSem.set_clock(K-1)u) /\
YHc(labSem.set_clock K t)=cost x+YHc(labSem.set_clock(K-1)u).
Proof.
intros[(l & F & X)S]nz. specialize(S K nz). split; [exact(YfUS _ _ S)|].
rewrite(YgfZ(labSem.set_clock K t)_ l F S). unfold Ycrj. rewrite X. reflexivity.
Qed.
 
Lemma paid_step t x u : one_step t x u -> labSem.clock t<=labSem.clock u+1 -> paid t u(cost x).
Proof.
intros S le. exists(labSem.clock u+1-labSem.clock t). intro K.
replace(labSem.clock t+(labSem.clock u+1-labSem.clock t)+K)with(labSem.clock u+K+1)by lia.
destruct(YeMq t x u(labSem.clock u+K+1)S ltac:(lia))as[A B].
replace(labSem.clock u+K+1-1)with(labSem.clock u+K)in A,B by lia.
split; [exact A|rewrite B;reflexivity].
Qed.
Lemma YjQZ t x u k : one_step t x u -> one_step t x(labSem.set_clock k u).
Proof. intro S;exact S. Qed.
 
Lemma YbLJ t x u : one_step t x u -> labSem.clock u=labSem.clock t -> paid t(labSem.dec_clock u) (cost x).
Proof.
intros S E. apply paid_step; [exact(YjQZ _ _ _ _ S)|].
change(labSem.clock t<=labSem.clock u-1+1). lia.
Qed.

Ltac step_tac F := intros;split; [eexists;split; [exact F|reflexivity]|];
let K := fresh "K" in let nz := fresh "nz" in intros K nz;unfold YPp;
change(labSem.clock(labSem.set_clock K _))with K;rewrite(proj2(N.eqb_neq _ _)nz);
unfold labSem.evaluate_body;change(labSem.clock(labSem.set_clock K _))with K;
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.

Lemma YfaA t i b n : asm_fetch t=Some(Asm(Asmi(asm.Inst i))b n) -> failed(asm_inst i t)=false ->
one_step t(inl(Asmi(asm.Inst i))) (inc_pc(asm_inst i t)).
Proof.
intros F ok. step_tac F. cbv zeta. rewrite asm_inst_with_clock.
change(failed(labSem.set_clock K(asm_inst i t)))with(failed(asm_inst i t)). rewrite ok. reflexivity.
Qed.
Lemma Yha4 t b n : asm_fetch t=Some(Asm(Asmi(asm.Inst asm.Skip))b n) -> failed t=false ->
one_step t(inl(Asmi(asm.Inst asm.Skip))) (inc_pc t).
Proof. exact(YfaA t asm.Skip b n). Qed.
Lemma YdaO t r b n l1 l2 p : asm_fetch t=Some(Asm(Asmi(JumpReg r))b n) ->
read_reg r t=Loc l1 l2 -> loc_to_pc l1 l2(labSem.code t)=Some p ->
one_step t(inl(Asmi(JumpReg r))) (upd_pc p t).
Proof.
intros F R L. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t). rewrite R.
change(labSem.code(labSem.set_clock K t))with(labSem.code t). rewrite L. reflexivity.
Qed.
Lemma YhaW t r1 r2 b n w1 w2 cb : asm_fetch t=Some(Asm(Cbw r1 r2)b n) ->
read_reg r1 t=Word w1 -> read_reg r2 t=Word w2 -> buffer_write(labSem.code_buffer t)w1(w2w w2)=Some cb ->
one_step t(inl(Cbw r1 r2)) (inc_pc(labSem.set_code_buffer cb t)).
Proof.
intros F R1 R2 B. step_tac F. change(read_reg r1(labSem.set_clock K t))with(read_reg r1 t).
change(read_reg r2(labSem.set_clock K t))with(read_reg r2 t). rewrite R1,R2.
change(labSem.code_buffer(labSem.set_clock K t))with(labSem.code_buffer t). rewrite B. reflexivity.
Qed.
Lemma YbQR t l1 l2 w b n p : asm_fetch t=Some(LabAsm(Jump(Lab l1 l2))w b n) ->
loc_to_pc l1 l2(labSem.code t)=Some p -> one_step t(inr(Jump(Lab l1 l2))) (upd_pc p t).
Proof.
intros F L. step_tac F. cbn[get_pc_value]. change(labSem.code(labSem.set_clock K t))with(labSem.code t).
rewrite L. reflexivity.
Qed.
Lemma YfaC t cmp r ri l1 l2 w b n p :
asm_fetch t=Some(LabAsm(JumpCmp cmp r ri(Lab l1 l2))w b n) ->
wordSem.word_cmp cmp(read_reg r t) (reg_imm ri t)=Some true -> loc_to_pc l1 l2(labSem.code t)=Some p ->
one_step t(inr(JumpCmp cmp r ri(Lab l1 l2))) (upd_pc p t).
Proof.
intros F C L. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t).
change(reg_imm ri(labSem.set_clock K t))with(reg_imm ri t). rewrite C.
cbn[get_pc_value]. change(labSem.code(labSem.set_clock K t))with(labSem.code t). rewrite L. reflexivity.
Qed.
Lemma YfaB t cmp r ri lb w b n : asm_fetch t=Some(LabAsm(JumpCmp cmp r ri lb)w b n) ->
wordSem.word_cmp cmp(read_reg r t) (reg_imm ri t)=Some false -> one_step t(inr(JumpCmp cmp r ri lb)) (inc_pc t).
Proof.
intros F C. step_tac F. change(read_reg r(labSem.set_clock K t))with(read_reg r t).
change(reg_imm ri(labSem.set_clock K t))with(reg_imm ri t). rewrite C. reflexivity.
Qed.
Lemma YdZl t r l1 l2 w b n p : asm_fetch t=Some(LabAsm(labLang.LocValue r(Lab l1 l2))w b n) ->
loc_to_pc l1 l2(labSem.code t)=Some p ->
one_step t(inr(labLang.LocValue r(Lab l1 l2))) (inc_pc(upd_reg r(Loc l1 l2)t)).
Proof.
intros F L. step_tac F. cbn[get_pc_value lab_to_loc]. change(labSem.code(labSem.set_clock K t))with(labSem.code t).
rewrite L,lab_filterProof.bd_some_none. reflexivity.
Qed.
 
Definition YesY t idx(ffi':ffi_state ffi_t) (bytes:list word8) (ad:word a) (p k:N) : labSem.state a c ffi_t :=
labSem.mk_state(fun r=>targetSem.get_reg_value(io_regs t 0(ExtCall idx)r) (labSem.regs t r)Word)
(fun n=>io_fp_regs t 0 n) (write_bytearray ad bytes(mem t) (mem_domain t) (labSem.be t))
(mem_domain t) (shared_mem_domain t)p(labSem.be t)ffi' (shift_seq 1(io_regs t)) (cc_regs t)
(shift_seq 1(io_fp_regs t)) (cc_fp_regs t) (labSem.code t) (labSem.compile t) (labSem.compile_oracle t)
(labSem.code_buffer t)k(failed t) (ptr_reg t) (len_reg t) (ptr2_reg t) (len2_reg t) (link_reg t).
Section External.
Variables(t:labSem.state a c ffi_t) (idx:mlstring) (w:word a) (b:list word8) (n:N) (wl wp wl2 wp2:word a)
(l1 l2:N) (bytes bytes2:list word8) (p:N).
Hypothesis F : asm_fetch t=Some(LabAsm(CallFFI idx)w b n).
Hypothesis R1 : labSem.regs t(len_reg t)=Word wl.
Hypothesis R2 : labSem.regs t(ptr_reg t)=Word wp.
Hypothesis R3 : labSem.regs t(len2_reg t)=Word wl2.
Hypothesis R4 : labSem.regs t(ptr2_reg t)=Word wp2.
Hypothesis R5 : labSem.regs t(link_reg t)=Loc l1 l2.
Hypothesis B1 : read_bytearray wp(w2n wl) (mem_load_byte_aux(mem t) (mem_domain t) (labSem.be t))=Some bytes.
Hypothesis B2 : read_bytearray wp2(w2n wl2) (mem_load_byte_aux(mem t) (mem_domain t) (labSem.be t))=Some bytes2.
Hypothesis L : loc_to_pc l1 l2(labSem.code t)=Some p.
Lemma YhaV ffi' new k : call_FFI(labSem.ffi t) (ExtCall idx)bytes bytes2=FFI_return ffi' new ->
one_step t(inr(CallFFI idx)) (YesY t idx ffi' new wp2 p k).
Proof.
intro C. step_tac F.
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
Lemma YiZz o : call_FFI(labSem.ffi t) (ExtCall idx)bytes bytes2=FFI_final o ->
halted t(targetSem.Halt(FFI_outcome o)) (labSem.set_clock(labSem.clock t+1)t) (cost(inr(CallFFI idx))).
Proof.
intro C. exists 1. assert(nz:labSem.clock t+1<>0)by lia.
split.
- rewrite(lev_callffi(labSem.set_clock(labSem.clock t+1)t)idx w b n nz F).
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
- apply(YdCD(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YPp,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg mem mem_domain labSem.be labSem.code labSem.ffi].
rewrite R1,R2,R3,R4,R5,B1,B2,L,C. reflexivity.
Qed.
End External.
Lemma Yha3 t op r ad b n f l u : asm_fetch t=Some(Asm(ShareMem op r ad)b n) ->
share_mem_op op r ad t=Some(FFI_return f l,u) ->
one_step t(inl(ShareMem op r ad)) (set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u)).
Proof. intros F S. step_tac F. rewrite share_mem_op_set_clock,S. reflexivity. Qed.
Lemma YiZE t op r ad b n o u : asm_fetch t=Some(Asm(ShareMem op r ad)b n) ->
share_mem_op op r ad t=Some(FFI_final o,u) ->
halted t(targetSem.Halt(FFI_outcome o)) (labSem.set_clock(labSem.clock t+1)t) (cost(inl(ShareMem op r ad))).
Proof.
intros F S. pose proof(share_mem_op_final _ _ _ _ _ _ S)as ->.
exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_shm(labSem.set_clock(labSem.clock t+1)t)op r ad b n nz F),share_mem_op_set_clock,S. reflexivity.
- apply(YdCD(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YPp,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F,share_mem_op_set_clock,S. reflexivity.
Qed.
Lemma YiZB t w b n v : asm_fetch t=Some(LabAsm labLang.Halt w b n) ->
labSem.regs t(ptr_reg t)=Word v ->
halted t(halt_word_view(Word v)) (labSem.set_clock(labSem.clock t+1)t) (cost(inr labLang.Halt)).
Proof.
intros F R. exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_halt(labSem.set_clock(labSem.clock t+1)t)w b n nz F). cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R.
cbn[halt_word_view]. destruct(bool_decide _);reflexivity.
- apply(YdCD(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YPp,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. destruct(bool_decide _);reflexivity.
Qed.

 
Lemma YiZC t w b n l1 l2 : asm_fetch t=Some(LabAsm labLang.Halt w b n) ->
labSem.regs t(ptr_reg t)=Loc l1 l2 ->
halted t targetSem.Error(labSem.set_clock(labSem.clock t+1)t) (cost(inr labLang.Halt)).
Proof.
intros F R. exists 1. assert(nz:labSem.clock t+1<>0)by lia. split.
- rewrite(lev_halt(labSem.set_clock(labSem.clock t+1)t)w b n nz F).
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
- apply(YdCD(labSem.set_clock(labSem.clock t+1)t)_ F). unfold YPp,labSem.evaluate_body.
change(labSem.clock(labSem.set_clock(labSem.clock t+1)t))with(labSem.clock t+1).
rewrite(proj2(N.eqb_neq _ _)nz),lset_clock_fetch,F.
cbn[labSem.regs labSem.set_clock ptr_reg]. rewrite R. reflexivity.
Qed.
End Weight.

 
Section Conclusion.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s:stackSem.state a c ffi_t) (t:labSem.state a c ffi_t).

 
Definition wpost(r:option(result a)) (s2:stackSem.state a c ffi_t)t1 t2(W:N) (lines:list(line a))
(n:N) (cs bs:list N) : Prop :=
match halt_view r with
| SOME res => halted cost t1 res t2 W /\ labSem.ffi t2=ffi s2
| NONE =>
paid cost t1 t2 W /\
len_reg t2 = len_reg t1 /\
ptr_reg t2 = ptr_reg t1 /\
len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\
link_reg t2 = link_reg t1 /\
isPREFIX(labSem.code t1) (labSem.code t2) /\
match OPTION_MAP(fun w => result_view w n cs bs)r with
| NONE =>
pc t2 = pc t1 + LENGTH(FILTER(negb ∘ is_Label)lines) /\ state_rel s2 t2
| SOME(Vloc n1 n2) =>
(forall n,IS_SOME(lookup n(code s2)) -> IS_SOME(loc_to_pc n 0(labSem.code t2))) /\
forall w,loc_to_pc n1 n2(labSem.code t2) = SOME w -> w = pc t2 /\ state_rel s2 t2
| SOME(Vcont n1 n2) =>
state_rel s2 t2 /\
code_installed(pc t2) [LabAsm(Jump(Lab n1 n2)) (n2w 0) []0] (labSem.code t2)
| SOME Vtimeout => labSem.ffi t2 = ffi s2 /\ labSem.clock t2 = 0
| _ => False
end
end.




Lemma Ycef r s2 t1 t1' t2 V W(L L':list(line a))n cs bs :
paid cost t1 t1' V -> wpost r s2 t1' t2 W L' n cs bs ->
len_reg t1' = len_reg t1 -> ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 ->
ptr2_reg t1' = ptr2_reg t1 -> link_reg t1' = link_reg t1 ->
isPREFIX(labSem.code t1) (labSem.code t1') ->
pc t1' + LENGTH(FILTER(negb ∘ is_Label)L') = pc t1 + LENGTH(FILTER(negb ∘ is_Label)L) ->
wpost r s2 t1 t2(V+W)L n cs bs.
Proof.
intros Hstep Hp E1 E2 E3 E4 E5 Hpre Hpc. unfold wpost in *. destruct(halt_view r)as[res|].
- destruct Hp as[H F]. split; [exact(YcSi _ _ _ _ _ _ _ Hstep H)|exact F].
- destruct Hp as(P & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))));try congruence.
+ exact(paid_trans _ _ _ _ _ _ Hstep P).
+ exact(isPREFIX_trans' _ _ _ Hpre Hpre').
+ destruct(OPTION_MAP _ r)as[[]|];try exact Hm. destruct Hm as[Hm1 Hm2]. split; [lia|exact Hm2].
Qed.
Lemma Yfko r s1 s2 t1 t2 t3 V W(L1 L2 L:list(line a))n cs bs :
wpost NONE s1 t1 t2 V L1 n cs bs -> wpost r s2 t2 t3 W L2 n cs bs ->
LENGTH(FILTER(negb ∘ is_Label)L) =
LENGTH(FILTER(negb ∘ is_Label)L1) + LENGTH(FILTER(negb ∘ is_Label)L2) ->
wpost r s2 t1 t3(V+W)L n cs bs.
Proof.
intros H1 H2 HL. cbn[wpost halt_view OPTION_MAP]in H1.
destruct H1 as(P & F1 & F2 & F3 & F4 & F5 & Hpre & Hpc & _).
apply(Ycef _ _ _ t2 _ _ _ _ L2);try assumption;try congruence. lia.
Qed.
Lemma Ydfv r s2 t1 t2 W(L L':list(line a))n cs bs :
r <> NONE -> wpost r s2 t1 t2 W L n cs bs -> wpost r s2 t1 t2 W L' n cs bs.
Proof.
intros Hr Hp. unfold wpost in *. destruct(halt_view r); [exact Hp|].
destruct r as[r|]; [|congruence]. exact Hp.
Qed.
Lemma Ydfw s t n cs bs : state_rel s t -> wpost NONE s t t 0[]n cs bs.
Proof.
intros Hs. cbn[wpost halt_view OPTION_MAP].
refine(conj(YdKU _ _) (conj _(conj _(conj _(conj _(conj _(conj _ _)))))));try reflexivity;try apply isPREFIX_REFL.
split; [cbn;lia|exact Hs].
Qed.
 
Lemma YaSN r s2 t1 p V W t2(L' L:list(line a))n cs bs :
paid cost t1(upd_pc p t1)V -> wpost r s2(upd_pc p t1)t2 W L' n cs bs ->
p + LENGTH(FILTER(negb ∘ is_Label)L') = pc t1 + LENGTH(FILTER(negb ∘ is_Label)L) ->
wpost r s2 t1 t2(V+W)L n cs bs.
Proof.
intros Hstep Hp Hpc. apply(Ycef _ _ _ _ _ _ _ _ L' _ _ _ Hstep Hp);try reflexivity.
- apply isPREFIX_REFL.
- exact Hpc.
Qed.
End Conclusion.

 
Definition wcredited {a c ffi_t} (cost:work a->N) (R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) : Prop :=
forall(t:bool)r s2 n l cs bs t1,
evaluate x=(r,s2) -> r<>SOME Error -> r<>SOME TimeOut -> state_rel(snd x)t1 ->
call_args(fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
code_installed(pc t1) (append(FST(flatten t(fst x)n l cs bs))) (labSem.code t1) ->
EVERY(fun k=>IS_SOME(loc_to_pc n k(labSem.code t1))) (cs++bs++[0]) ->
exists b W t2,charge P r=Some b /\ (Z.of_N W<=b+R*spent(snd x)s2)%Z /\
wpost cost r s2 t1 t2 W(append(FST(flatten t(fst x)n l cs bs)))n cs bs.
Lemma YhoL {a c F} cost R P Q(x:prog a*stackSem.state a c F) :
ple P Q -> wcredited cost R P x -> wcredited cost R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct(H t r s2 n l cs bs t1 A B C D E G I)as(b & W & t2 & X & Y & Z0).
destruct(YfBB _ _ _ _ L X)as(d & X' & le). exists d,W,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
End QbgJ.

Module Qbr3.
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
Import ZArith.
Import QaCW QaDc Qa87 QbgJ.
Import ZArith.
Import Qa87 Qbd7.
Local Open Scope N_scope.

 
Record kinds(a:N) := mk_kinds {
k_inst : asm.inst a -> N;k_reg : N;k_cbw : N;k_share : memop -> N;
k_jump : N;k_cmp : N;k_loc : N;k_ffi : N;k_halt : N }.
Arguments mk_kinds {a}. Arguments k_inst {a}. Arguments k_reg {a}. Arguments k_cbw {a}.
Arguments k_share {a}. Arguments k_jump {a}. Arguments k_cmp {a}. Arguments k_loc {a}.
Arguments k_ffi {a}. Arguments k_halt {a}.

 
Definition YoC {a} (W:kinds a) (x:work a) : N := match x with
| inl(Asmi(asm.Inst i))=>k_inst W i
| inl(Asmi(JumpReg _))=>k_reg W
| inl(Asmi _)=>0
| inl(Cbw _ _)=>k_cbw W
| inl(ShareMem op _ _)=>k_share W op
| inr(Jump _)=>k_jump W
| inr(JumpCmp _ _ _ _)=>k_cmp W
| inr(labLang.LocValue _ _)=>k_loc W
| inr(CallFFI _)=>k_ffi W
| inr labLang.Halt=>k_halt W
| inr _=>0 end.

Section WeightRules.
Context {a:N} (W:kinds a) (R:Z).
Definition ofw(n:N) := Z.of_N n.
Definition YaOZ(d:(N+N)%type) := match d with inl _=>k_jump W | inr _=>k_reg W end.

Definition YbsB(x y:prog a)P Q :=
if(is_Skip x && is_Skip y)%bool then pmax P Q else
pmax(pshift(ofw(k_cmp W))P) (pshift(ofw(k_cmp W))
(if(is_Skip x || is_Skip y || noret x || noret y)%bool then Q else YaPD(ofw(k_jump W))Q)).

 
Definition Yb3e B : option price :=
let ok := match zmax(p_next B) (level(p_continue B)0)with
Some d=>(d+ofw(k_jump W)<=?R)%Z | None=>true end in
if ok then Some(mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))else None.

Definition Ybem j F := let E := zshift(ofw j-R)in
mk_price None(E(p_return F)) (E(p_raise F)) (E(p_halt F)) [] [].
Definition YdFs F := pmax(YadF(ofw(k_cmp W))) (Ybem(k_cmp W)F).
Definition Yaz8 d F Q(H:option price) :=
let E := zshift(ofw(k_loc W+YaOZ d)-R)in
let ends := mk_price None None(match H with None=>E(p_raise F) | Some _=>None end) (E(p_halt F)) [] []in
pmax ends(match H with
| None=>after(E(p_return F))Q
| Some K=>pmax(after(E(p_return F)) (YaPD(ofw(k_jump W))Q)) (after(E(p_raise F))K)end).

Fixpoint wcost(T:table) (p:prog a) : option price := match p with
| Skip=>Some(YadF 0)
| stackLang.Inst i=>Some(YadF(ofw(k_inst W i)))
| stackLang.LocValue _ _ _=>Some(YadF(ofw(k_loc W)))
| CodeBufferWrite _ _=>Some(YadF(ofw(k_cbw W)))
| Tick=>Some(YadF(ofw(k_inst W asm.Skip)-R)%Z)
| ShMemOp op _ _=>Some(mk_price(Some(ofw(k_share W op)-R)%Z)None None(Some(ofw(k_share W op))) [] [])
| FFI _ _ _ _ _ _=>let e := ofw(k_loc W+k_ffi W)in Some(mk_price(Some e)None None(Some e) [] [])
| stackLang.Halt _=>Some(YeMr(ofw(k_halt W)))
| Return _=>Some(YdIA(ofw(k_reg W)))
| Raise _=>Some(YdIz(ofw(k_reg W)))
| stackLang.Break k=>Some(YdIw k(ofw(k_jump W)))
| stackLang.Continue k=>Some(YdIx k 0)
| Seq x y=>bind(wcost T x) (fun P=>bind(wcost T y) (fun Q=>Some(pthen P Q)))
| If _ _ _ x y=>bind(wcost T x) (fun P=>bind(wcost T y) (fun Q=>Some(YbsB x y P Q)))
| Loop x=>bind(wcost T x)Yb3e
| Call None d None=>bind(target T d) (fun F=>Some(Ybem(YaOZ d)F))
| Call None _(Some _)=>None
| RawCall i=>bind(raw T i) (fun F=>Some(Ybem(k_jump W)F))
| JumpLower _ _ i=>bind(whole T i) (fun F=>Some(YdFs F))
| Call(Some(q,_))d h=>bind(target T d) (fun F=>bind(wcost T q) (fun Q=>
match h with None=>Some(Yaz8 d F Q None)
| Some(k,_)=>bind(wcost T k) (fun K=>Some(Yaz8 d F Q(Some K)))end))
| _=>None end.

Definition wcovers T i(p:prog a) :=
(exists C P,wcost T p=Some C /\ whole T i=Some P /\ ple C P /\ (forall A,any T=Some A -> ple P A)) /\
(forall x y F,p=Seq x y -> raw T i=Some F -> exists C,wcost T y=Some C /\ ple C F).
Definition YaEV {c F} T(s:stackSem.state a c F) :=
(forall i p,lookup i(code s)=Some p -> wcovers T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End WeightRules.

 
End Qbr3.

Module Qb4t.
Import Base.
Import words.
Import asm.


Import Qbr3.
Open Scope N_scope.

 
Definition Yh76(w:word 64) : N := let n := w2n w in
if(n <? 2^11) || (2^64-2^11 <=? n)then 1
else if(n <? 2^31) || (2^64-2^31 <=? n)then 2 else 6.

 
Definition Yjgz(i:asm.inst 64) : N := match i with
| asm.Skip => 0
| asm.Const _ w => Yh76 w
| asm.Arith(asm.Shift ast.Ror _ _(asm.Imm _)) => 3
| asm.Arith(asm.Shift ast.Ror _ _(asm.Reg _)) => 5
| asm.Arith(asm.LongMul _ _ _ _) => 2
| asm.Arith(asm.AddCarry _ _ _ _) | asm.Arith(asm.AddOverflow _ _ _ _)
| asm.Arith(asm.SubOverflow _ _ _ _) => 6
| _ => 1 end.

 
Definition Ybsc : kinds 64 := {|
k_inst := Yjgz;k_reg := 1;k_cbw := 1;k_share := fun _ => 2;
k_jump := 2;k_cmp := 2;k_loc := 2;k_ffi := 2;k_halt := 3 |}.

 
End Qb4t.

Module Qb4u.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qbys Qb1o Qb1p Qb1q.
Import QbMC.

Import Qb70 QbRp QnM QbgJ.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.



 
Definition need(x:work 64) (w:N) : N := match x with
| inl(ShareMem _ _ _)=>1
| inl(Asmi(JumpReg _))=>N.max 1 w
| inr(CallFFI _) | inr labLang.Halt=>1+w
| _=>w end.
Definition installs(x:work 64) := match x with inr Install=>true | _=>false end.

 
Definition YfIL(cost:work 64->N) (source target_code:labLang.prog 64) := forall pc line,
asm_fetch_aux pc source=Some line ->
exists x,Ya5Q line=Some x /\ need x(Y5Q target_code pc)<=cost x /\ installs x=false.

 
Definition Yehd(cost:work 64->N) (line:labLang.line 64) (tail:N*bool) : N*bool :=
match Ya5Q line with
| None=>(line_length line+fst tail,snd tail)
| Some x=>(0,(need x((line_length line+fst tail)/4)<=?cost x) && negb(installs x) && snd tail)%bool end.
Definition YboV(cost:work 64->N) (code:labLang.prog 64) : N*bool :=
fold_right(fun section tail=>match section with Section_ _ lines=>fold_right(Yehd cost)tail lines end) (0,true)code.

Lemma Yjjb {b} (line:labLang.line b) : is_Label line=match Ya5Q line with None=>true | Some _=>false end.
Proof. destruct line;reflexivity. Qed.

Lemma YhZb cost code :
(forall base,pos_val 0 base code=base+fst(YboV cost code)) /\
(snd(YboV cost code)=true -> forall pc line,asm_fetch_aux pc code=Some line ->
exists x w,Ya5Q line=Some x /\ need x(w/4)<=cost x /\ installs x=false /\
forall base,pos_val(pc+1)base code=pos_val pc base code+w).
Proof.
induction code as[|[k lines]rest IH].
{ split; [intro base;change(base=base+0);lia|intros _ pc line F;discriminate F]. }
induction lines as[|line lines IHlines]; [exact IH|].
destruct IHlines as[zero step].
change(YboV cost(Section_ k(line::lines)::rest))with
(Yehd cost line(YboV cost(Section_ k lines::rest))).
unfold Yehd. pose proof(Yjjb line)as L. destruct(Ya5Q line)as[x|]eqn:X.
- split.
+ intro base. rewrite(proj2(proj2(pos_val_def _ _ _ _ _ _))),L. change(base=base+0);lia.
+ cbn[snd]. intros ok pc line' F. apply Bool.andb_true_iff in ok as[ok more].
apply Bool.andb_true_iff in ok as[le inst]. apply N.leb_le in le. apply Bool.negb_true_iff in inst.
rewrite(proj2(proj2 asm_fetch_aux_def)),L in F. destruct(N.eqb_spec pc 0)as[->|nz].
* injection F as <-. exists x,(line_length line+fst(YboV cost(Section_ k lines::rest))).
split; [exact X|]. split; [exact le|]. split; [exact inst|]. intro base.
rewrite !(proj2(proj2(pos_val_def _ _ _ _ _ _))),L.
change(0+1 =? 0)with false. change(0 =? 0)with true. cbn iota. change(0+1-1)with 0. rewrite zero. lia.
* destruct(step more _ _ F)as(y & w & Y & le' & inst' & move). exists y,w.
split; [exact Y|]. split; [exact le'|]. split; [exact inst'|]. intro base.
rewrite !(proj2(proj2(pos_val_def _ _ _ _ _ _))),L.
rewrite(proj2(N.eqb_neq(pc+1)0)),(proj2(N.eqb_neq pc 0))by lia.
replace(pc+1-1)with(pc-1+1)by lia. apply move.
- split.
+ intro base. rewrite(proj2(proj2(pos_val_def _ _ _ _ _ _))),L,zero. cbn[fst]. lia.
+ cbn[snd]. intros ok pc line' F. rewrite(proj2(proj2 asm_fetch_aux_def)),L in F.
destruct(step ok _ _ F)as(y & w & Y & le' & inst' & move). exists y,w.
split; [exact Y|]. split; [exact le'|]. split; [exact inst'|]. intro base.
rewrite !(proj2(proj2(pos_val_def _ _ _ _ _ _))),L. apply move.
Qed.
Lemma Ylct(x y:labLang.line 64) : line_similar x y -> Ya5Q x=Ya5Q y.
Proof. destruct x,y;cbn;try contradiction; [reflexivity|intros ->;reflexivity|intros ->;reflexivity]. Qed.
Theorem Yehc cost source target_code : code_similar source target_code ->
snd(YboV cost target_code)=true -> YfIL cost source target_code.
Proof.
intros sim ok pc line F.
pose proof(code_similar_IMP_asm_fetch_aux_line_similar pc _ _ sim)as same. rewrite F in same.
destruct same as[[bad _]|(x & y & E & Y & lines)]; [discriminate|]. injection E as <-.
destruct(proj2(YhZb cost target_code)ok _ _ Y)as(z & w & W & le & inst & move).
exists z. split; [rewrite(Ylct _ _ lines);exact W|]. split; [|exact inst].
unfold Y5Q. rewrite move. replace(pos_val pc 0 target_code+w-pos_val pc 0 target_code)with w by lia. exact le.
Qed.


Definition YfIy {L} (cost:work 64->N) (l:option(labLang.prog 64*L)) : bool :=
match l with Some(layout,_)=>snd(YboV cost layout) | None=>false end.
Lemma Yics {L} cost(l:option(labLang.prog 64*L))layout labs : YfIy cost l=true ->
l=Some(layout,labs) -> snd(YboV cost layout)=true.
Proof. intros C ->. exact C. Qed.

 
Import QbRq.
Local Opaque YbZ8 Yetk.
Definition YbZ7(cost:work 64->N) : bool := YfIy cost YbZ8.
Lemma Yew1 cost layout labs : YbZ7 cost=true -> YbZ8=Some(layout,labs) ->
snd(YboV cost layout)=true.
Proof. exact(Yics cost YbZ8 layout labs). Qed.
End Qb4u.

Module Qc59.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qbys Qb1o Qb1p Qb1q.
Import QbMC.

Import Qb70 QbRp QnM QbgJ.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.
Import Qbr3 Qb4t Qb4u QbRq.

 
Theorem Yf43 : YbZ7(YoC Ybsc) = true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque YbZ8.



 
End Qc59.

Module QdE9.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.




Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import Configuration ReducedEncoderCases.
Import Qbys.
Section SharedPrice.
Context {Ffi : Type}.
 
Theorem Yg6q(ev:labSem.state 64 config Ffi->targetSem.machine_result*labSem.state 64 config Ffi)p code2 labs tail res s2(s1 : labSem.state 64 config Ffi)m r ad bytes len :
clock s1 <> 0 ->
asm_fetch s1 = SOME(Asm(ShareMem m r ad)bytes len) ->
(forall s',clock s' < clock s1 -> code s' = code s1 -> ev s' = (res,s2) ->
YanF tail p code2 labs s' res(ffi s2)) ->
(match share_mem_op m r ad s1 with
| SOME(FFI_final outcome,s') => (Halt(FFI_outcome outcome),s')
| SOME(FFI_return _ _,s') =>
ev(set_io_fp_regs(shift_seq 1(io_fp_regs s'))
(set_io_regs(shift_seq 1(io_regs s'))s'))
| NONE => (Error,s1)
end) = (res,s2) ->
res <> Error ->
YanF(1+tail)p code2 labs s1 res(ffi s2).
Proof.
intros Hc Hf IH Hev Hres mc_conf t1 ms1 Et Ho R.
assert(Henc : encoder_correct mc_conf.(target))by(rewrite Et;exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set(cfg := asmProps.config mc_conf.(target))in *.
set(ffis := TAKE(THE(mmio_pcs_min_index mc_conf.(ffi_names)))mc_conf.(ffi_names)).
destruct(IMP_bytes_in_memory_ShareMem mc_conf s1 t1 code2 labs ffis p m r ad bytes len
(conj(asm_fetch_aux_of _ _ Hf) (conj(sr_code_similar R0) (conj(sr_all_enc_ok R0) (sr_code_bytes R0)))))
as(bytes' & Hfa2 & He & Hbm & Hbm' & Hpv & Hok).
destruct(sr_mmio R0)as(i & Hi & _).
pose proof(sr_share_mem_domain_code_rel R0)as(D1 & D2 & D3 & D4).
destruct(D1(pc s1)m r ad bytes' (LENGTH bytes')i(conj Hfa2 Hi))as(index & Hle & Hfind & Hinfo).
destruct(get_memop_info m)as[name nb]eqn:Hgm.
destruct Hinfo as[HEL HAL].
destruct(memop_nb m name nb Hgm)as[Hnb1 Hnb2].
pose proof(sr_tsr R0)as Htsr. pose proof Htsr as(_ & Hpc1 & Hmem1 & Hregs1 & _).
rewrite(sr_pc R0)in Hpc1.
rewrite <- Hpc1 in Hfind.
pose proof(sr_share_mem_state_rel R0)as[S1 S2].
assert(Hidx : index < LENGTH mc_conf.(ffi_names)).
{ pose proof(find_index_LESS_LENGTH _ _ _ _ Hfind)as[_ H]. rewrite(sr_ffi_length R0). lia. }
destruct(S2 index i(conj Hi(conj Hidx Hle)))as[Hnh Hnc].
pose proof(find_index_EL _ _ _ _ Hfind)as Eidx. rewrite N.sub_0_r in Eidx.
rewrite Eidx in Hnh,Hnc.
assert(Hmemp : is_true(MEM(get_pc mc_conf.(target)ms1)mc_conf.(ffi_entry_pcs))).
{ destruct(MEM _ _)eqn:E; [reflexivity|]. exfalso.
pose proof(proj1(find_index_NOT_MEM mc_conf.(ffi_entry_pcs) (get_pc mc_conf.(target)ms1)0))as X.
rewrite X in Hfind; [discriminate|rewrite E;discriminate]. }
destruct ad as[r0 off].
cbn[asm_ok inst_ok]in Hok. apply Bool.andb_true_iff in Hok as[Hok _].
apply Bool.andb_true_iff in Hok as[Hokr Hokr0].
assert(Hgr : forall q,reg_ok q cfg -> get_reg mc_conf.(target)ms1 q = asmSem.regs t1 q)
by(intros q Hq;exact(reg_ok_tsr mc_conf t1 ms1 q Htsr Hq)).
assert(Hreg : forall q w0,regs s1 q = Word w0 -> asmSem.regs t1 q = w0).
{ intros q w0 E. pose proof(sr_regs R0 q)as E'. rewrite E in E'. cbn[word_loc_val]in E'.
injection E' as E'. auto. }
assert(Hbytes_ms : bytes_in_memory(get_pc mc_conf.(target)ms1)
(encode cfg(Inst(Mem m r(Addr r0 off)))) (get_byte mc_conf.(target)ms1)
mc_conf.(prog_addresses)).
{ apply enc_with_nop_thm in He as[nn Hb]. rewrite Hb in Hbm. apply bytes_in_memory_APPEND in Hbm as[Hbm _].
rewrite Hpc1, (sr_prog_addresses R0).
apply(bytes_in_memory_eq_mem t1 mc_conf ms1). split; [|exact Hbm].
intros a0 Ha0. apply Hmem1,Ha0. }
 
assert(Hstep : forall K,K <> 0 ->
targetSem.evaluate mc_conf(ffi s1)K ms1 =
targetSem.evaluate_body(fun mc ffi ms => targetSem.evaluate mc ffi(K - 1)ms)mc_conf(ffi s1)ms1)
by(intros K HK;rewrite targetSem.evaluate_eqn, (proj2(N.eqb_neq _ _)HK);reflexivity).
assert(HnotinD : get_pc mc_conf.(target)ms1 NOTIN mc_conf.(prog_addresses)DIFF set mc_conf.(ffi_entry_pcs))
by(intros[_ H2];apply H2,IN_set,MEM_In,Hmemp).
rewrite share_mem_op_split,Hgm in Hev.
destruct name.
-  
unfold share_mem_load,labSem.addr in Hev.
destruct(regs s1 r0)as[w0|]eqn:Er0; [|injection Hev as <- _;contradiction].
set(v := (w0 + off)%w)in *.
assert(Hv : (get_reg mc_conf.(target)ms1 r0 + off)%w = v)
by(unfold v;rewrite(Hgr _ Hokr0), (Hreg _ _ Er0);reflexivity).
destruct(if w2n nb =? 0 then _ else _)eqn:Econd; [|injection Hev as <- _;contradiction].
assert(Hcond : (if decide(nb = n2w 0)then w2n v MOD(dimindex 64 DIV 8) = 0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite(D4 : mc_conf.(shared_addresses) = shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct(decide(nb = n2w 0))as[E0|E0].
- rewrite(proj2(bool_decide_spec _)E0)in Econd.
apply Bool.andb_true_iff in Econd as[E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split;assumption.
- rewrite(bool_decide_false _ E0)in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3,Econd. }
rewrite Hnb1 in Hev.
destruct(call_FFI(ffi s1) (SharedMem MappedRead) [nb] (word_to_bytes v false))as[new_ffi new_bytes|outcome]eqn:Ecall.
+  
set(s1' := set_clock(clock s1 - 1) (set_pc(pc s1 + 1)
(set_regs((r =+ Word(word_of_bytes false(n2w 0)new_bytes)) (regs s1))
(set_ffi new_ffi s1))))in Hev.
set(s1'' := set_io_fp_regs(shift_seq 1(io_fp_regs s1')) (set_io_regs(shift_seq 1(io_regs s1'))s1'))in Hev.
set(ms3 := mc_conf.(ffi_interfer)0(index, (new_bytes,ms1))).
set(pc' := (p + n2w(pos_val(pc s1)0 code2 + LENGTH bytes'))%w)in *.
set(t1'' := asmSem.set_regs
(fun n => if decide(n = r)then word_of_bytes false(n2w 0)new_bytes else asmSem.regs t1 n)
(asmSem.set_pc pc' t1)).
assert(Hvalid : is_valid_mapped_read(get_pc mc_conf.(target)ms1)nb(Addr r0 off)r pc'
mc_conf.(target)ms1 mc_conf.(prog_addresses))
by exact(memop_read_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)pc' Hgm Hbytes_ms).
assert(Htsr3 : target_state_rel mc_conf.(target)t1'' ms3).
{ assert(Htsr0 : target_state_rel mc_conf.(target)
(asmSem.set_pc(EL index mc_conf.(ffi_entry_pcs))t1)ms1)
by(rewrite Eidx,Hpc1, <- (sr_pc R0),set_pc_same;exact Htsr).
destruct(S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target)ms1 r0 + off)%w
(ffi s1)new_ffi i
(conj Hi(conj Hle(conj Hidx(conj(RTC_REFL _ _) (conj HAL
(conj(sr_prog_addresses R0) (conj eq_refl Htsr0))))))))
as(op & Eop & X).
rewrite HEL in Eop. injection Eop as <-.
apply X. rewrite Hv. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
split; [exact Hvalid|]. exact Ecall. }
destruct(IH s1'' ltac:(unfold s1'',s1';lst_cbn;lia)eq_refl Hev
(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)
t1'' ms3 Et)as(k' & ms' & bound & E).
{ apply(oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3
(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'',s1';lst_cbn;repeat split].
apply(next_interference_SharedMem mc_conf ms1 index MappedRead nb r0 off r pc' (ffi s1)new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact(fun E => Hnh(eq_sym E))|].
split; [exact(fun E => Hnc(eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv;intros E0;destruct(decide(nb = n2w 0)); [exact(proj1 Hcond)|contradiction]|].
split; [rewrite Hv;exact(proj2 Hcond)|].
split; [intros _;split; [exact Hvalid|rewrite HEL,Hv;exact Ecall]|]. intros E0;discriminate E0. }
{
apply(state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);
unfold s1'',s1',t1'';lst_cbn;ast_cbn;try reflexivity;try exact Htsr3.
- exists(SharedMem MappedRead), [nb], (word_to_bytes v false),new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- intros q. rewrite APPLY_UPDATE_THM. destruct(decide(r = q))as[<-|Hne].
+ destruct(decide(r = r)); [reflexivity|congruence].
+ destruct(decide(q = r)); [congruence|]. apply(sr_regs R0). }
assert(HK : 1+k' <> 0)by lia.
exists(1+k'),ms'. split; [lia|]. rewrite(Hstep _ HK). unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;split; [exact(proj1 Hcond)|split; [exact(proj2 Hcond)|exact Hvalid]]].
rewrite Ecall. unfold apply_oracle.
unfold s1'',s1' in E. lst_cbn. replace(1+k'-1)with k' by lia. exact E.
+  
injection Hev as <- <-. exists 1,ms1. split; [lia|]. rewrite(Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn].
2:{ exfalso. apply Hn. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
exact(memop_read_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)_ Hgm Hbytes_ms). }
rewrite Ecall. reflexivity.
-  
unfold share_mem_store,labSem.addr in Hev.
destruct(regs s1 r)as[wr|]eqn:Er; [|injection Hev as <- _;contradiction].
destruct(regs s1 r0)as[w0|]eqn:Er0; [|injection Hev as <- _;contradiction].
set(v := (w0 + off)%w)in *.
assert(Hv : (get_reg mc_conf.(target)ms1 r0 + off)%w = v)
by(unfold v;rewrite(Hgr _ Hokr0), (Hreg _ _ Er0);reflexivity).
assert(Hwr : get_reg mc_conf.(target)ms1 r = wr)by(rewrite(Hgr _ Hokr);exact(Hreg _ _ Er)).
destruct(if w2n nb =? 0 then _ else _)eqn:Econd; [|injection Hev as <- _;contradiction].
assert(Hcond : (if decide(nb = n2w 0)then w2n v MOD(dimindex 64 DIV 8) = 0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite(D4 : mc_conf.(shared_addresses) = shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct(decide(nb = n2w 0))as[E0|E0].
- rewrite(proj2(bool_decide_spec _)E0)in Econd.
apply Bool.andb_true_iff in Econd as[E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split;assumption.
- rewrite(bool_decide_false _ E0)in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3,Econd. }
rewrite Hnb1, (memop_store_bytes m nb wr(sr_good_dimindex R0)Hgm)in Hev.
set(wbytes := (if decide(nb = n2w 0)then word_to_bytes wr false
else word_to_bytes_aux(w2n nb)wr false) ++ word_to_bytes v false)in Hev.
assert(Hvalid : forall pc0 : word 64,is_valid_mapped_write(get_pc mc_conf.(target)ms1)nb(Addr r0 off)r pc0
mc_conf.(target)ms1 mc_conf.(prog_addresses))
by(intros pc0;exact(memop_write_valid mc_conf.(target)ms1 _ m nb _ r(Addr r0 off)pc0 Hgm Hbytes_ms)).
destruct(call_FFI(ffi s1) (SharedMem MappedWrite) [nb]wbytes)as[new_ffi new_bytes|outcome]eqn:Ecall.
+  
set(s1' := inc_pc(dec_clock(set_ffi new_ffi s1)))in Hev.
set(s1'' := set_io_fp_regs(shift_seq 1(io_fp_regs s1')) (set_io_regs(shift_seq 1(io_regs s1'))s1'))in Hev.
set(ms3 := mc_conf.(ffi_interfer)0(index, (new_bytes,ms1))).
set(pc' := (p + n2w(pos_val(pc s1)0 code2 + LENGTH bytes'))%w)in *.
set(t1'' := asmSem.set_pc pc' t1).
assert(Ecall' : call_FFI(ffi s1) (SharedMem MappedWrite) [nb]
((let w := get_reg mc_conf.(target)ms1 r in
if decide(nb = n2w 0)then word_to_bytes w false
else word_to_bytes_aux(w2n nb)w false) ++
word_to_bytes(get_reg mc_conf.(target)ms1 r0 + off)%w false) =
FFI_return new_ffi new_bytes)
by(cbv zeta;rewrite Hwr,Hv;exact Ecall).
assert(Htsr3 : target_state_rel mc_conf.(target)t1'' ms3).
{ assert(Htsr0 : target_state_rel mc_conf.(target)
(asmSem.set_pc(EL index mc_conf.(ffi_entry_pcs))t1)ms1)
by(rewrite Eidx,Hpc1, <- (sr_pc R0),set_pc_same;exact Htsr).
destruct(S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target)ms1 r0 + off)%w
(ffi s1)new_ffi i
(conj Hi(conj Hle(conj Hidx(conj(RTC_REFL _ _) (conj HAL
(conj(sr_prog_addresses R0) (conj eq_refl Htsr0))))))))
as(op & Eop & X).
rewrite HEL in Eop. injection Eop as <-.
apply X. rewrite Hv. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|].
split; [exact(Hvalid pc')|]. rewrite <- Hv. exact Ecall'. }
destruct(IH s1'' ltac:(unfold s1'',s1';lst_cbn;lia)eq_refl Hev
(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)
t1'' ms3 Et)as(k' & ms' & bound & E).
{ apply(oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3
(set_ffi_interfer(shift_seq 1 mc_conf.(ffi_interfer))mc_conf)new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'',s1';lst_cbn;repeat split].
apply(next_interference_SharedMem mc_conf ms1 index MappedWrite nb r0 off r pc' (ffi s1)new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact(fun E => Hnh(eq_sym E))|].
split; [exact(fun E => Hnc(eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv;intros E0;destruct(decide(nb = n2w 0)); [exact(proj1 Hcond)|contradiction]|].
split; [rewrite Hv;exact(proj2 Hcond)|].
split; [intros E0;discriminate E0|].
intros _. split; [exact(Hvalid pc')|rewrite HEL;exact Ecall']. }
{
apply(state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);
unfold s1'',s1',t1'';lst_cbn;ast_cbn;try reflexivity;try exact Htsr3.
- exists(SharedMem MappedWrite), [nb],wbytes,new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- exact(sr_regs R0). }
assert(HK : 1+k' <> 0)by lia.
exists(1+k'),ms'. split; [lia|]. rewrite(Hstep _ HK). unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn];
[|exfalso;apply Hn;split; [exact(proj1 Hcond)|split; [exact(proj2 Hcond)|exact(Hvalid _)]]].
rewrite Hwr. cbv zeta in Ecall'. rewrite Hwr,Hv in Ecall'. rewrite Ecall'. unfold apply_oracle.
unfold s1'',s1' in E. lst_cbn. replace(1+k'-1)with k' by lia. exact E.
+  
injection Hev as <- <-. exists 1,ms1. split; [lia|]. rewrite(Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct(classical_dec _)as[Hin|_]; [exfalso;exact(HnotinD Hin)|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(halt_pc)))as[Eh|_];
[exfalso;exact(Hnh(eq_sym Eh))|].
destruct(decide(get_pc mc_conf.(target)ms1 = mc_conf.(ccache_pc)))as[Ecc|_];
[exfalso;exact(Hnc(eq_sym Ecc))|].
rewrite Hfind,HEL,HAL. cbv zeta. rewrite Hv.
destruct(classical_dec _)as[_|Hn].
2:{ exfalso. apply Hn. split; [exact(proj1 Hcond)|]. split; [exact(proj2 Hcond)|exact(Hvalid _)]. }
rewrite Hwr. unfold wbytes in Ecall. rewrite Ecall. reflexivity.
Qed.


 
Theorem YlaU p code2 labs tail(s1 : labSem.state 64 config Ffi)m r ad bytes len f l u res(s2 : labSem.state 64 config Ffi) :
clock s1 <> 0 -> asm_fetch s1 = SOME(Asm(ShareMem m r ad)bytes len) ->
share_mem_op m r ad s1=Some(FFI_return f l,u) -> res<>Error ->
YanF tail p code2 labs(set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))res(ffi s2) ->
YanF(1+tail)p code2 labs s1 res(ffi s2).
Proof.
intros nz F S ok rest.
set(v:=set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))in *.
apply(Yg6q(fun s'=>if classical_dec(s'=v)then(res,s2)else(Error,s'))_ _ _ _ _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. destruct(classical_dec(s'=v))as[->|_]; [exact rest|]. injection E as E _. congruence.
- rewrite S. fold v. destruct(classical_dec(v=v))as[_|n]; [reflexivity|contradiction n;reflexivity].
- exact ok.
Qed.
Theorem YlaV p code2 labs(s1 : labSem.state 64 config Ffi)m r ad bytes len o u :
clock s1 <> 0 -> asm_fetch s1 = SOME(Asm(ShareMem m r ad)bytes len) ->
share_mem_op m r ad s1=Some(FFI_final o,u) ->
YanF 1 p code2 labs s1(Halt(FFI_outcome o)) (ffi u).
Proof.
intros nz F S. apply(Yg6q(fun s'=>(Error,s'))_ _ _ 0 _ _ _ _ _ _ _ _ nz F).
- intros s' _ _ E. discriminate E.
- rewrite S. reflexivity.
- discriminate.
Qed.
End SharedPrice.
End QdE9.

Module QcK2.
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
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qbys Qb1o Qb1p Qb1q.
Import QbMC.

Import Qb70 QbRp QnM QbgJ QdE9 Qb4u.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.



Ltac lab_error H R := injection H as <- _;exfalso;apply R;reflexivity.
Section Weighted.
Context {F:Type} (cost:work 64->N).
Implicit Types(s u:labSem.state 64 config F).

Lemma Yfaz s x u : one_step s x u -> clock s<>0 ->
labSem.evaluate s=labSem.evaluate(labSem.set_clock(clock s-1)u) /\
YHc cost s=cost x+YHc cost(labSem.set_clock(clock s-1)u).
Proof.
intros S nz. pose proof(YeMq cost _ _ _(clock s)S nz)as R.
replace(labSem.set_clock(clock s)s)with s in R by(destruct s;reflexivity). exact R.
Qed.
Lemma Yfiz s line x : clock s<>0 -> asm_fetch s=Some line -> Ya5Q line=Some x -> cost x<=YHc cost s.
Proof.
intros nz Hf X. rewrite Ybgy,Hf,(proj2(N.eqb_neq _ _)nz). unfold Ycrj. rewrite X. lia.
Qed.

 
Theorem YfiA p target_code labs source(covered:YfIL cost source target_code) :
forall s res t,labSem.code s=source -> labSem.evaluate s=(res,t) -> res<>Error ->
YanF(YHc cost s)p target_code labs s res(ffi t).
Proof.
intros s1. remember(clock s1)as n eqn:E. revert s1 E.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s1 E res t code_ok Hev Hres.
assert(recur : forall x u v,one_step s1 x u -> v=labSem.set_clock(clock s1-1)u -> clock s1<>0 ->
labSem.code u=labSem.code s1 -> YbtE(need x(Y5Q target_code(pc s1)))p target_code labs s1 v ->
need x(Y5Q target_code(pc s1))<=cost x -> YanF(YHc cost s1)p target_code labs s1 res(ffi t)).
{ intros x u v S -> nz C edge le. destruct(Yfaz _ _ _ S nz)as[A B]. rewrite B.
eapply YaNV; [apply N.add_le_mono_r;exact le|]. eapply Yetq; [exact edge|].
eapply(IH(clock s1-1)); [lia|reflexivity|exact(eq_trans C code_ok)|rewrite <- A;exact Hev|exact Hres]. }
pose proof Hev as whole_run. rewrite labSem.evaluate_def in Hev.
destruct(N.eqb_spec(clock s1)0)as[Hc0|Hc].
{ injection Hev as <- <-. intros mc a ms Et Ho R. exists 0,ms. split; [lia|].
rewrite targetSem.evaluate_eqn;reflexivity. }
destruct(asm_fetch s1)as[line|]eqn:Hf; [|lab_error Hev Hres].
assert(B:exists x,Ya5Q line=Some x /\ need x(Y5Q target_code(pc s1))<=cost x /\ installs x=false).
{ apply covered. rewrite <- code_ok. exact Hf. }
destruct B as(work_ & B & le & static).
destruct line as[k1 k2 l | b bytes len | x w bytes len]; [discriminate B|injection B as <-|injection B as <-].
- destruct b as[i|r1 r2|m r ad].
+ destruct i as[i|w0|cmp0 rr ri w0|w0|r|r w0];try(lab_error Hev Hres).
* cbv zeta in Hev. destruct(failed(asm_inst i s1))eqn:Efl; [lab_error Hev Hres|].
destruct(asm_inst_consts i s1)as[_[Ccode[Cclock _]]].
eapply recur; [exact(YfaA _ _ _ _ Hf Efl)| |exact Hc|exact Ccode| |exact le].
2:{ apply(Ygb7 _ _ _ _ _ _ _ Hc Hf ltac:(rewrite Efl;discriminate)). }
apply state_eq_intro;try reflexivity. lst_cbn. rewrite Cclock. reflexivity.
* destruct(regs s1 r)as[w1|n1 n2]eqn:Er; [lab_error Hev Hres|].
destruct(loc_to_pc n1 n2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YdaO _ _ _ _ _ _ _ Hf Er Ex)|reflexivity|exact Hc|reflexivity| |exact le].
pose proof(YgeK p target_code labs _ _ _ _ _ _ _ Hf Er Ex)as edge.
intros mc a ms Et Ho R. destruct(edge mc a ms Et Ho R)as(c1 & a1 & m1 & small & rest).
exists c1,a1,m1. split; [cbn[need];lia|exact rest].
+ destruct(regs s1 r1)as[w1|]eqn:Er1; [|lab_error Hev Hres].
destruct(regs s1 r2)as[w2|]eqn:Er2; [|lab_error Hev Hres].
destruct(wordSem.buffer_write(code_buffer s1)w1(w2w w2))as[cb|]eqn:Cb; [|lab_error Hev Hres].
eapply recur; [exact(YhaW _ _ _ _ _ _ _ _ Hf Er1 Er2 Cb)|reflexivity|exact Hc|reflexivity| |exact le].
exact(YfxF p target_code labs _ _ _ _ _ _ _ _ Hc Hf Er1 Er2 Cb).
+ cbn[need]in le. destruct(share_mem_op m r ad s1)as[[[f l|o]u]|]eqn:Es; [| |lab_error Hev Hres].
* pose proof(Yha3 _ _ _ _ _ _ _ _ _ Hf Es)as S.
destruct(lab_filterProof.share_mem_op_return_frame _ _ _ _ _ _ _ Es)as(Cc & _ & _ & _ & Ck & _).
destruct(Yfaz _ _ _ S Hc)as[_ W]. rewrite W.
eapply YaNV; [apply N.add_le_mono_r;exact le|].
apply(YlaU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es Hres).
set(v:=set_io_fp_regs(shift_seq 1(io_fp_regs u)) (set_io_regs(shift_seq 1(io_regs u))u))in *.
replace(labSem.set_clock(clock s1-1)v)with v
by(apply state_eq_intro;try reflexivity;exact Ck).
eapply(IH(clock v)); [change(clock v)with(clock u);lia|reflexivity|exact(eq_trans Cc code_ok)|exact Hev|exact Hres].
* injection Hev as <- <-. eapply YaNV; [|exact(YlaV _ _ _ _ _ _ _ _ _ _ _ Hc Hf Es)].
eapply N.le_trans; [exact le|]. exact(Yfiz _ _ _ Hc Hf eq_refl).
- destruct x as[[l1 l2]|cmp rr ri[l1 l2]|lab|r[l1 l2]|name| |].
+ cbn[get_pc_value]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YbQR _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_Jump p target_code labs _ _ _ _ _ _ _ Hc Hf Ex).
+ destruct(wordSem.word_cmp cmp(regs s1 rr) (labSem.reg_imm ri s1))as[[|]|]eqn:Ec; [| |lab_error Hev Hres].
* cbn[get_pc_value]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex; [|lab_error Hev Hres].
eapply recur; [exact(YfaC _ _ _ _ _ _ _ _ _ _ Hf Ec Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_JumpCmp_true p target_code labs _ _ _ _ _ _ _ _ _ _ Hc Hf Ec Ex).
* eapply recur; [exact(YfaB _ _ _ _ _ _ _ _ Hf Ec)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_JumpCmp_false p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ec).
+ intros mc a ms Et Ho R. exfalso. exact(cc_Call _ _ _ _ _ Hf _ _ _ _ _ _ R).
+ cbn[get_pc_value lab_to_loc]in Hev. destruct(loc_to_pc l1 l2(labSem.code s1))as[x|]eqn:Ex.
* eapply recur; [exact(YdZl _ _ _ _ _ _ _ _ Hf Ex)|reflexivity|exact Hc|reflexivity| |exact le].
exact(price_LocValue p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ex).
* rewrite(proj2(bool_decide_spec(NONE = @NONE N))eq_refl)in Hev. lab_error Hev Hres.
+ destruct(regs s1(len_reg s1))as[wl|]eqn:El1; [|lab_error Hev Hres].
destruct(regs s1(ptr_reg s1))as[wp|]eqn:Ep1; [|lab_error Hev Hres].
destruct(regs s1(len2_reg s1))as[wl2|]eqn:El2; [|lab_error Hev Hres].
destruct(regs s1(ptr2_reg s1))as[wp2|]eqn:Ep2; [|lab_error Hev Hres].
destruct(regs s1(link_reg s1))as[wlk|n1 n2]eqn:Elk; [lab_error Hev Hres|].
destruct(read_bytearray wp(w2n wl) (mem_load_byte_aux(mem s1) (mem_domain s1) (be s1)))
as[xb|]eqn:Exb; [|lab_error Hev Hres].
destruct(read_bytearray wp2(w2n wl2) (mem_load_byte_aux(mem s1) (mem_domain s1) (be s1)))
as[xb2|]eqn:Exb2; [|lab_error Hev Hres].
destruct(loc_to_pc n1 n2(labSem.code s1))as[new_pc|]eqn:Enp; [|lab_error Hev Hres].
cbn[need]in le. rewrite N.add_comm in le.
destruct(call_FFI(ffi s1) (ExtCall name)xb xb2)as[io bs|outcome]eqn:Ecall.
* destruct(Yfaz _ _ _(YhaV _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp _ _(clock s1-1)Ecall)Hc)as[A W].
rewrite W. eapply YaNV; [apply N.add_le_mono_r;exact le|].
apply(Yesy _ _ _ _ res(ffi t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp).
rewrite Ecall. cbv zeta.
eapply(IH(clock s1-1)); [lia|reflexivity|exact code_ok|exact Hev|exact Hres].
* injection Hev as <- <-. eapply YaNV; [eapply N.le_trans; [|exact(Yfiz _ _ _ Hc Hf eq_refl)];exact le|].
eapply YaNV; [|apply(Yesy _ _ _ 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp)];
[lia|rewrite Ecall;auto].
+ discriminate static.
+ destruct(regs s1(ptr_reg s1))as[v|]eqn:Ev; [|lab_error Hev Hres].
pose proof(Yf5k p target_code labs s1 _ _ _ _ Hf Ev)as endprice.
destruct(bool_decide(v = n2w 0))eqn:zero;injection Hev as <- <-;
(eapply YaNV; [|exact endprice];eapply N.le_trans; [exact le|exact(Yfiz _ _ _ Hc Hf eq_refl)]).
Qed.
End Weighted.




 
End QcK2.

Module Qc6a.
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
Import QbgJ.

 
Section Transfer.
Context {a:N} {c ffi_t:Type} (cost:work a->N).
Implicit Types(s t u:state a c ffi_t).

Ltac st_cbn :=
cbn[regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs
cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg
ptr2_reg len2_reg link_reg
set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be
set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile
set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg
set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert shift_seq fst snd
filter_skip]in *.

Ltac split_hyp H :=
match type of H with
| context[match ?x with _ => _ end] =>
lazymatch x with
| context[match _ with _ => _ end] => fail
| filter_skip ?v => is_var v;destruct v as[|[? ?] ?]
| context[option_map _ ?y] => let E := fresh "E" in destruct y eqn:E
| _ => let E := fresh "E" in destruct x eqn:E
end
end.

Ltac norm_H H :=
cbn beta iota zeta in H;st_cbn;
rewrite ?asm_inst_set_compile, ?asm_inst_set_compile_oracle, ?asm_inst_set_pc,
?asm_inst_set_code, ?share_mem_op_set_compile, ?share_mem_op_set_compile_oracle,
?share_mem_op_set_pc, ?share_mem_op_set_code, ?loc_to_pc_filter in H;
rewrite ?option_map_SOME, ?option_map_NONE in H;rewrite ?bd_some_none, ?bd_none_none in H;
cbn beta iota zeta in H;st_cbn.

Ltac rw_eqs :=
repeat(match goal with
| E : ?x = _ |- context[?x] => progress rewrite E
end;cbn beta iota zeta;st_cbn).

Ltac norm_goal :=
cbn beta iota zeta;st_cbn;
rewrite ?asm_inst_with_clock, ?asm_inst_set_pc, ?share_mem_op_set_clock, ?share_mem_op_set_pc;
cbn beta iota zeta;st_cbn.

Ltac frames :=
rewrite ?asm_inst_code, ?asm_inst_compile, ?asm_inst_compile_oracle, ?asm_inst_pc,
?asm_inst_clock in *;
repeat match goal with
| E : share_mem_op _ _ _ _ = SOME(FFI_return _ _, ?s') |- _ =>
lazymatch goal with
| _ : code s' = _ |- _ => fail
| _ => destruct(share_mem_op_return_frame _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ?)
end
end;
repeat match goal with
| F : ?p ?v = _ |- context[?p ?v] =>
is_var v;
lazymatch p with
| code => idtac | compile => idtac | compile_oracle => idtac
| pc => idtac | clock => idtac | failed => idtac
end;
progress rewrite F
end.

Ltac field_tac S :=
first[reflexivity | assumption | lia
| apply adjust_pc_all_skips;exact S
| eapply loc_to_pc_adjust_pc_append;eassumption
| rewrite filter_skip_append;reflexivity
| apply functional_extensionality;intros;reflexivity].

Ltac al_cbn :=
cbn[regs fp_regs mem mem_domain shared_mem_domain pc be ffi io_regs cc_regs io_fp_regs
cc_fp_regs code compile compile_oracle code_buffer clock failed ptr_reg len_reg
ptr2_reg len2_reg link_reg
set_regs set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc set_be
set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs set_code set_compile
set_compile_oracle set_code_buffer set_clock set_failed set_ptr_reg set_len_reg
set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg dec_clock inc_pc assert
align_dm align_sdm]in *.

Ltac split_goal :=
match goal with
| |- context[match ?x with _ => _ end] =>
lazymatch x with
| context[match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E
end
end.

 
Section Mapped.
Variable f : state a c ffi_t->state a c ffi_t.
Hypothesis keeps_clock : forall s,clock(f s)=clock s.
Hypothesis keeps_fetch : forall s,asm_fetch(f s)=asm_fetch s.
Hypothesis keeps_next : forall s,YPp(f s)=option_map f(YPp s).
Lemma YgfY s : YHc cost(f s)=YHc cost s.
Proof.
remember(clock s)as n eqn:E. revert s E. induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s E.
rewrite(Ybgy cost(f s)),(Ybgy cost s),keeps_clock,keeps_fetch,keeps_next.
destruct(clock s =? 0); [reflexivity|]. destruct(asm_fetch s)as[l|]; [|reflexivity].
destruct(YPp s)as[t|]eqn:S; [|reflexivity]. cbn[option_map].
apply Yb2f in S as[nz C]. rewrite(IH(clock t)); [reflexivity|lia|reflexivity].
Qed.
End Mapped.

Lemma YjnP s : good_dimindex a -> YPp(align_dm s)=option_map align_dm(YPp s).
Proof.
intros Hg. unfold YPp,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
repeat(split_goal;cbn beta iota zeta;al_cbn;
rewrite ?(asm_inst_align_dm _ _ Hg), ?reg_imm_align_dm, ?share_mem_op_align_dm_eq,
?mem_load_byte_aux_INTER, ?write_bytearray_INTER;al_cbn).
all: cbn[option_map];try congruence;try reflexivity.
all: try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Lemma YjnQ s : good_dimindex a -> YPp(align_sdm s)=option_map align_sdm(YPp s).
Proof.
intros Hg. unfold YPp,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
repeat(split_goal;cbn beta iota zeta;al_cbn;
rewrite ?asm_inst_align_sdm, ?reg_imm_align_sdm, ?(share_mem_op_align_sdm_eq _ _ _ _ Hg);al_cbn).
all: cbn[option_map];try congruence;try reflexivity.
all: try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Theorem YgfX s : good_dimindex a -> YHc cost(align_dm(align_sdm s))=YHc cost s.
Proof.
intros Hg. rewrite(YgfY align_dm); [apply(YgfY align_sdm)|..];try(intros;reflexivity).
- intro;apply YjnQ;exact Hg.
- intro;apply YjnP;exact Hg.
Qed.

 
Lemma YgfW s K : clock s<>0 -> K<>0 ->
YPp(set_clock K s)=option_map(set_clock(K-1)) (YPp s).
Proof.
intros nz Knz. unfold YPp,evaluate_body,asm_fetch,get_pc_value,get_ret_Loc. al_cbn.
rewrite(proj2(N.eqb_neq _ _)nz), (proj2(N.eqb_neq _ _)Knz).
repeat(split_goal;cbn beta iota zeta;al_cbn;
rewrite ?asm_inst_with_clock, ?reg_imm_with_clock, ?share_mem_op_set_clock in *;al_cbn).
all: cbn[option_map];try congruence;try reflexivity.
all: try(f_equal;apply state_eq_intro;al_cbn;reflexivity).
Qed.
Lemma YjnR s r t k : evaluate s=(r,t) -> r<>TimeOut ->
YHc cost(set_clock(clock s+k)s)=YHc cost s.
Proof.
remember(clock s)as n eqn:E. revert s E. induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s -> run ok.
destruct(N.eq_dec(clock s)0)as[z|nz].
{ rewrite evaluate_def,z in run. injection run as <- _. congruence. }
rewrite(Ybgy cost(set_clock(clock s+k)s)),(Ybgy cost s).
change(clock(set_clock(clock s+k)s))with(clock s+k). change(asm_fetch(set_clock(clock s+k)s))with(asm_fetch s).
rewrite(proj2(N.eqb_neq _ _)nz),(proj2(N.eqb_neq(clock s+k)0))by lia.
destruct(asm_fetch s)as[l|]; [|reflexivity]. rewrite YgfW by lia.
destruct(YPp s)as[u|]eqn:S; [|reflexivity]. cbn[option_map].
destruct(Yb2f _ _ S)as[_ C]. replace(clock s+k-1)with(clock u+k)by lia.
rewrite(IH(clock u)); [reflexivity|lia|reflexivity|rewrite <- (YfUS _ _ S);exact run|exact ok].
Qed.

 
Lemma Yg7T : forall k s K,all_skips(pc s) (code s)k -> failed s=false ->
YHc cost(set_clock K(set_pc(pc s+k)s))<=YHc cost(set_clock(K+k)s).
Proof.
intros k;induction k as[|k IH]using N.peano_ind;intros s K S ok.
{ rewrite !N.add_0_r. destruct s;apply N.le_refl. }
destruct S as[A B]. destruct(B 0 ltac:(lia))as(x & y & F0). rewrite N.add_0_r in F0.
destruct(YeMq cost s _ _(K+N.succ k) (Yha4 s x y F0 ok)ltac:(lia))as[_ W]. rewrite W.
replace(K+N.succ k-1)with(K+k)by lia.
specialize(IH(inc_pc s)K). change(pc(inc_pc s))with(pc s+1)in IH. change(code(inc_pc s))with(code s)in IH.
replace(pc s+N.succ k)with(pc s+1+k)by lia.
change(set_clock K(set_pc(pc s+1+k)s))with(set_clock K(set_pc(pc s+1+k) (inc_pc s))).
eapply N.le_trans; [apply IH; [split|exact ok]|lia].
- intros x' y'. replace(pc s+1+k)with(pc s+N.succ k)by lia. apply A.
- intros i Hi. replace(pc s+1+i)with(pc s+(i+1))by lia. apply B. lia.
Qed.

Ltac next_goal Ec :=
unfold YPp,evaluate_body;st_cbn;rewrite Ec;
unfold asm_fetch,get_pc_value,get_ret_Loc,reg_imm;st_cbn;
repeat(norm_goal;rw_eqs;norm_goal;
rewrite ?bd_some_none, ?bd_none_none;cbn beta iota zeta);reflexivity.

Lemma YiKi s1 t1 s2 kk : state_rel s1 t1 -> all_skips(pc t1) (code t1)kk ->
asm_fetch_aux(pc t1+kk) (code t1)=asm_fetch_aux(adjust_pc(pc t1) (code t1)) (filter_skip(code t1)) ->
YPp s1=Some s2 -> exists t2,YPp(set_pc(pc t1+kk)t1)=Some t2 /\ state_rel s2 t2.
Proof.
intros((s1c & -> & Hc) & Hf)S E0 H. apply not_true_is_false in Hf.
unfold YPp,evaluate_body in H. st_cbn.
destruct(clock t1 =? 0)eqn:Ec; [discriminate H|].
unfold asm_fetch,get_pc_value,get_ret_Loc,reg_imm in H. st_cbn.
rewrite <- E0 in H. clear E0.
rewrite <- (get_lab_after_adjust _ _ _ S)in H.
repeat(split_hyp H;norm_H H).
all: try discriminate H.
all: injection H as <-;eexists;split; [next_goal Ec|];
split; [exists s1c;split; [apply state_eq_intro;st_cbn;frames;field_tac S
|st_cbn;frames;first[exact Hc|reflexivity]]
|st_cbn;frames;congruence].
Qed.

Lemma YiKk : forall n s1 t1,clock s1=n -> state_rel s1 t1 ->
exists k,YHc cost s1<=YHc cost(set_clock(clock t1+k)t1).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0). intros s1 t1 E R.
pose proof R as R0. destruct R0 as((s1c & Es & Hc) & Hf). apply not_true_is_false in Hf.
assert(same:clock s1=clock t1)by(rewrite Es;reflexivity).
destruct(asm_fetch_aux_eq(pc t1) (code t1))as(kk & E0 & S).
assert(fetch:asm_fetch s1=asm_fetch(set_pc(pc t1+kk)t1))by(rewrite Es;symmetry;exact E0).
destruct(N.eq_dec(clock t1)0)as[z|nz].
{ exists 0. rewrite Ybgy,same,z. apply N.le_0_l. }
rewrite Ybgy,same,(proj2(N.eqb_neq _ _)nz),fetch.
destruct(asm_fetch(set_pc(pc t1+kk)t1))as[l|]eqn:F; [|exists 0;apply N.le_0_l].
destruct(YPp s1)as[s2|]eqn:N1.
- destruct(YiKi _ _ _ _ R S E0 N1)as(t2 & N2 & R2).
destruct(Yb2f _ _ N1)as[_ C1]. destruct(Yb2f _ _ N2)as[_ C2].
change(clock(set_pc(pc t1+kk)t1))with(clock t1)in C2.
destruct(IH(clock s2)ltac:(lia)s2 t2 eq_refl R2)as(k & le).
exists(k+kk). rewrite N.add_assoc. eapply N.le_trans; [|apply(Yg7T kk t1(clock t1+k)S Hf)].
pose proof(YgfW(set_pc(pc t1+kk)t1) (clock t1+k)nz ltac:(lia))as N3.
rewrite N2 in N3. cbn[option_map]in N3.
rewrite(YgfZ cost(set_clock(clock t1+k) (set_pc(pc t1+kk)t1))_ l F N3).
replace(clock t1+k-1)with(clock t2+k)by lia. lia.
- exists kk. eapply N.le_trans; [|apply(Yg7T kk t1(clock t1)S Hf)].
rewrite(Ybgy cost(set_clock(clock t1) (set_pc(pc t1+kk)t1))).
change(clock(set_clock(clock t1) (set_pc(pc t1+kk)t1)))with(clock t1).
change(asm_fetch(set_clock(clock t1) (set_pc(pc t1+kk)t1)))with(asm_fetch(set_pc(pc t1+kk)t1)).
rewrite F,(proj2(N.eqb_neq _ _)nz). lia.
Qed.

 
Theorem YfXU filtered original fuel r u : state_rel filtered original ->
evaluate(set_clock fuel original)=(r,u) -> r<>TimeOut ->
YHc cost(set_clock fuel filtered)<=YHc cost(set_clock fuel original).
Proof.
intros R run ok.
assert(R' : state_rel(set_clock fuel filtered) (set_clock fuel original)).
{ destruct R as[(cc & -> & comp)fine]. split; [exists cc;split; [reflexivity|exact comp]|exact fine]. }
destruct(YiKk _ _ _ eq_refl R')as(k & le).
rewrite(YjnR _ _ _ k run ok)in le. exact le.
Qed.
End Transfer.
End Qc6a.

Module QdFa.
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
forall ticks out u,
let original := make_init mc_conf ffi t m dm sdm ms code(lab_to_target.compile asm_conf)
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
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre ticks out u orig run.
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
apply state_eq_intro;try reflexivity. cbn[orig make_init labSem.pc]. rewrite lab_filterProof.adjust_pc_0;reflexivity. }
destruct(YfXT _ _ _ _ _ Rel E)as(w & halt & trace). exists w. split;[exact halt|]. split;[exact trace|].
change(labSem.set_clock ticks(align_dm(align_sdm orig)))with(align_dm(align_sdm(labSem.set_clock ticks orig))).
rewrite(YgfX cost(labSem.set_clock ticks orig)dim).
exact(YfXU cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.

End Entry.
End QdFa.

Module QdFb.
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
Import QbDI QbgJ Qb4u QcK2 QdFa.

 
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
ticks out u run)as(layout & labs & check & machine & tie & v & halt & trace & light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _ => set(st:=s)in *;set(p:=pc)in *;set(aa:=a)in * end.
pose proof(Yehc cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine))
(Yew1 cost layout labs checked check))as covered.
destruct(YfiA cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt
ltac:(discriminate)mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps & ms' & B & done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End QdFb.

Module Qck1.
Import ZArith NArith List Bool Lia.
Import Base.
Import words.
Import alist sptree.

Import stackLang.
Import Qa87 Qbd7 QbVU Qbr3.
Import ListNotations.
Open Scope Z_scope.

 
Definition YfBX {a} (W:kinds a)R T(F:option price) (p:prog a) := match F,p with
| Some F,Seq _ y=>below(wcost W R T y) (Some F) | _,_=>true end.
Definition Yehf {a} (W:kinds a)R T(f:N*prog a) : bool := let '(i,p) := f in
(below(wcost W R T p) (whole T i) && Yhls(whole T i) (any T) && YfBX W R T(raw T i)p)%bool.
Definition YbVO {a} (W:kinds a)R(d:table_data) (ds:list(N*prog a)) : bool :=
let T := Yah7 d in List.forallb(Yehf W R T)ds.

Lemma YhZk {a} (W:kinds a)R T i p : Yehf W R T(i,p)=true -> wcovers W R T i p.
Proof.
cbn[Yehf];rewrite !andb_true_iff;intros((A & B) & C).
apply YfuN in A as(D & P & ED & EP & le). split.
- exists D,P;repeat(split; [assumption|]). intros G EG.
rewrite EP,EG in B;exact(YgDy _ _ B).
- intros x y F -> EF;rewrite EF in C;cbn[YfBX]in C.
apply YfuN in C as(K & F' & EK & [= <-] & le');exists K;auto.
Qed.
Theorem YhZl {a} (W:kinds a)R d ds : YbVO W R d ds=true ->
forall i p,lookup i(fromAList ds)=Some p -> wcovers W R(Yah7 d)i p.
Proof.
intros H i p E;rewrite sptree.lookup_fromAList in E;apply ALOOKUP_In in E.
apply YhZk. exact(proj1(List.forallb_forall _ _)H _ E).
Qed.
 



 



 
Section Tests.
Let W : kinds 64 := mk_kinds(fun i=>match i with asm.Skip=>3 | _=>10 end)%N 5 7(fun _=>11%N)2 4 6 20 9.
Let f0 : prog 64 := Seq(stackLang.LocValue 1 2 3) (Return 0).
Let f1 : prog 64 := Seq Tick(Call(Some(Skip,(0,(1,1)))) (inl 0)None)%N.
Let f2 : prog 64 := Seq f1(RawCall 0)%N.
Let f3 : prog 64 := Call None(inr 5)%N None.
Let f4 : prog 64 := Seq(stackLang.Inst(asm.Const 1(n2w 0)))
(Seq(Loop(If asm.Equal 1(asm.Reg 2) (stackLang.Break 0)Tick)) (Return 0)).
Let ds := [(0,f0);(1,Seq f1(Return 0));(2,f2);(3,f3);(4,f4)]%N.
Let ret z := body(Some z)None None.
Let tab z0 r0 z1 z2 z3 z4 A := mk_data[(0%N,ret z0,r0);(1%N,ret z1,None);(2%N,ret z2,None);
(3%N,ret z3,None);(4%N,ret z4,None)]A.
Let ok z0 r0 z1 z2 z3 z4 A := YbVO W 20(tab z0 r0 z1 z2 z3 z4 A)ds.


 






 
Example rounds : let T := Yah7(mk_data[]None)in let p : prog 64 := Loop(stackLang.Continue 0)in
wcost W 1 T p=None /\ wcost W 2 T p=Some nothing.
Proof. vm_compute;split;reflexivity. Qed.
End Tests.
End Qck1.

Module QcK3.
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
Import ZArith.
Import QaCW QaDc Qa87 QbgJ.
Section WeightedLeaves.
Context {a : N} {c ffi_t : Type} (cost:work a->N) (R:Z).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.




Lemma weigh_Skip s : wcredited cost R(YadF 0) (Skip,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as <- <-.
exists 0%Z,0,t1. split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|]. cbn[wpost halt_view OPTION_MAP]. post_split;
try reflexivity;try apply isPREFIX_REFL; [apply YdKU|].
split; [|exact Hs]. cbn[flatten FST fst]. rewrite append_List. cbn. lia.
Qed.

Lemma weigh_Halt v s : wcredited cost R(mk_price None None None(Some(Z.of_N(cost(inr labLang.Halt)))) [] []) (stackLang.Halt v,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var v s)as[w|]eqn:Ev;injection He as <- <-; [|congruence].
fl_norm Hci. ci_split. cbn[call_args]in Hca. apply bool_decide_spec in Hca. subst v.
unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Reg.
exists(Z.of_N(cost(inr labLang.Halt))),(cost(inr labLang.Halt)).
destruct w as[w|n1 n2].
- eexists. split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|]. cbn[wpost halt_view]. split.
+ eapply YiZB; [eassumption|exact Reg].
+ sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
-  
exists(labSem.set_clock(labSem.clock t1+1)t1). split; [reflexivity|]. split; [unfold spent;cbn[snd clock empty_env];rewrite Z.sub_diag,Z.mul_0_r;lia|].
cbn[wpost halt_view]. split; [|sr_destruct Hs;lab_cbn;stk_fields;exact Hffi].
match goal with F:asm_fetch_aux _ _=Some(LabAsm labLang.Halt _ _ _) |- _=>rename F into Hf end.
exact(YiZC cost t1 _ _ _ _ _ Hf Reg).
Qed.

Lemma weigh_Inst i s : wcredited cost R(YadF(Z.of_N(cost(inl(Asmi(asm.Inst i)))))) (stackLang.Inst i,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(inst i s)as[s'|]eqn:Ei;injection He as <- <-; [|congruence].
fl_norm Hci. ci_split. pose proof(inst_correct i s s' t1(conj Ei Hs))as Hs'.
pose proof(sr_failed _ _ Hs')as Hf.
pose proof(asm_inst_consts i t1)as(Ip & Icd & Ick & Iffi & _ & _ & _ & _ & Iptr & Ilen & Iptr2 & Ilen2 & Ilink).
assert(same:clock s'=clock s).
{ pose proof(sr_clock _ _ Hs)as A. pose proof(sr_clock _ _ Hs')as B. congruence. }
eexists _,(cost(inl(Asmi(asm.Inst i)))),(inc_pc(asm_inst i t1)). split; [reflexivity|]. split; [cbn[snd];unfold spent;rewrite same,Z.sub_diag,Z.mul_0_r;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split.
- apply paid_step; [eapply YfaA; [eassumption|exact Hf]|cbn;rewrite Ick;lia].
- exact Ilen.
- exact Iptr.
- exact Ilen2.
- exact Iptr2.
- exact Ilink.
- cbn[inc_pc set_pc labSem.code]. rewrite Icd. apply isPREFIX_REFL.
- split.
+ cbn[inc_pc set_pc pc]. rewrite Ip. cbn. lia.
+ sr_destruct Hs'. sr_split;try assumption.
Qed.

Lemma weigh_Tick s : wcredited cost R(YadF(Z.of_N(cost(inl(Asmi(asm.Inst asm.Skip))))-R)) (Tick,s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc. pose proof(sr_failed _ _ Hs)as Hf.
destruct(clock s =? 0)eqn:Ec;injection He as <- <-; [congruence|].
apply N.eqb_neq in Ec.
eexists _,(cost(inl(Asmi(asm.Inst asm.Skip)))),(inc_pc(labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent;cbn[snd dec_clock set_clock clock];replace(Z.of_N(clock s)-Z.of_N(clock s-1))%Z with 1%Z by lia;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- exact(YbLJ cost t1 _(inc_pc t1) (Yha4 t1 _ _ ltac:(eassumption)Hf)eq_refl).
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1 + 1)),state_rel_dec_clock,Hs.
Qed.
End WeightedLeaves.
End QcK3.

Module QdFc.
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
Import QaCW QaDc Qa87 Qbd7 Qb7O QbgJ QcK3 Qbr3 QcBj.
Import ZArith.
Open Scope N_scope.

Section WeightedBlocks.
Context {a : N} {c ffi_t : Type} (cost:work a->N) (R:Z).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac weigh_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.



 
Lemma Yfiy(s:stackSem.state a c ffi_t) (t1:labSem.state a c ffi_t)r lines n0 cs bs L1 L2 x :
state_rel s t1 -> OPTION_MAP(fun w => result_view w n0 cs bs)r = SOME(Vloc L1 L2) -> halt_view r = NONE ->
(forall p,loc_to_pc L1 L2(labSem.code t1)=Some p -> one_step t1 x(upd_pc p t1)) ->
exists t2,wpost cost r s t1 t2(cost x)lines n0 cs bs.
Proof.
intros Hs Hv Hh Hstep. unfold wpost. rewrite Hh,Hv.
destruct(loc_to_pc L1 L2(labSem.code t1))as[p|]eqn:El.
- exists(upd_pc p t1). post_split;try reflexivity;try apply isPREFIX_REFL.
+ exact(paid_step cost _ _ _(Hstep p eq_refl) (N.le_add_r(labSem.clock t1)1)).
+ split; [intros n1 Hn1;exact(sr_code_loc _ _ _ Hs Hn1)|].
intros w Hw. cbn[upd_pc set_pc labSem.code pc]in Hw |- *. rewrite El in Hw. injection Hw as <-.
split; [reflexivity|apply state_rel_with_pc,Hs].
- exists t1. post_split;try reflexivity;try apply isPREFIX_REFL.
+ exact(Yj4Z cost _ _ _ _(N.le_0_l _) (YdKU cost t1)).
+ split; [intros n1 Hn1;exact(sr_code_loc _ _ _ Hs Hn1)|]. intros w Hw. rewrite El in Hw. discriminate.
Qed.

Ltac same_clock := unfold spent;cbn[snd clock set_var set_regs set_code_buffer set_ffi set_memory];rewrite ?Z.sub_diag, ?Z.mul_0_r;lia.

Lemma weigh_Return n0 s : wcredited cost R(YdIA(Z.of_N(cost(inl(Asmi(JumpReg n0)))))) (Return n0,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var n0 s)as[[w|l1 l2]|]eqn:Ev;injection He as <- <-;try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Er.
destruct(Yfiy s t1(Some(Result(Loc l1 l2))) (append(FST(flatten t(Return n0)n l cs bs)))n cs bs l1 l2 _ Hs eq_refl eq_refl
(fun p => YdaO t1 n0 _ _ l1 l2 p ltac:(eassumption)Er))as[t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Raise n0 s : wcredited cost R(YdIz(Z.of_N(cost(inl(Asmi(JumpReg n0)))))) (Raise n0,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var n0 s)as[[w|l1 l2]|]eqn:Ev;injection He as <- <-;try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof(sr_regs _ _ _ _ Hs Ev)as Er.
destruct(Yfiy s t1(Some(Exception(Loc l1 l2))) (append(FST(flatten t(Raise n0)n l cs bs)))n cs bs l1 l2 _ Hs eq_refl eq_refl
(fun p => YdaO t1 n0 _ _ l1 l2 p ltac:(eassumption)Er))as[t2 Hp].
eexists _,_,t2. split; [reflexivity|]. split; [|exact Hp]. same_clock.
Qed.
 
Lemma weigh_Break j k s : (forall lb,cost(inr(Jump lb))=j) -> wcredited cost R(YdIw k(Z.of_N j)) (stackLang.Break k,s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as <- <-.
fl_norm Hci. ci_split.
destruct(Yfiy s t1(Some(stackSem.Break k)) (append(FST(flatten t(stackLang.Break k)n l cs bs)))n cs bs n(find_lab k bs)_ Hs eq_refl eq_refl
(fun p => YbQR t1 n(find_lab k bs)_ _ _ p ltac:(eassumption)))as[t2 Hp].
rewrite all in Hp. exists(Z.of_N j),j,t2. split; [apply YdDF|]. split; [|exact Hp]. same_clock.
Qed.
Lemma weigh_Continue k s : wcredited cost R(YdIx k 0) (stackLang.Continue k,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. injection He as <- <-.
fl_norm Hci. exists 0%Z,0,t1. split; [apply YdDF|]. split; [same_clock|].
cbn[wpost halt_view OPTION_MAP result_view]. post_split;try reflexivity;try apply isPREFIX_REFL; [apply YdKU|].
split; [exact Hs|exact Hci].
Qed.
Lemma weigh_LocValue v r0 l1 l2 s : (forall r lb,cost(inr(labLang.LocValue r lb))=v) ->
wcredited cost R(YadF(Z.of_N v)) (stackLang.LocValue r0 l1 l2,s).
Proof.
intros all. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(classical_dec _)as[Hlc|];injection He as <- <-; [|congruence].
fl_norm Hci. ci_split. destruct(loc_check_IMP_loc_to_pc s t1 l1 l2(conj Hlc Hs))as[q Hv].
exists(Z.of_N v),v,(inc_pc(upd_reg r0(Loc l1 l2)t1)). split; [reflexivity|]. split; [same_clock|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
- rewrite <- (all r0(Lab l1 l2)). apply paid_step; [eapply YdZl;eassumption|cbn;lia].
- split; [cbn;lia|]. apply(state_rel_with_pc(pc t1 + 1)),set_var_upd_reg,Hs.
Qed.
Lemma weigh_CodeBufferWrite r1 r2 s : wcredited cost R(YadF(Z.of_N(cost(inl(Cbw r1 r2))))) (CodeBufferWrite r1 r2,s).
Proof.
weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
destruct(FLOOKUP(regs s)r1)as[[w1|]|]eqn:E1;try(injection He as <- <-;congruence).
destruct(FLOOKUP(regs s)r2)as[[w2|]|]eqn:E2;try(injection He as <- <-;congruence).
destruct(buffer_write(code_buffer s)w1(w2w w2))as[cb|]eqn:Eb;injection He as <- <-; [|congruence].
fl_norm Hci. ci_split.
pose proof(sr_regs _ _ _ _ Hs E1)as R1. pose proof(sr_regs _ _ _ _ Hs E2)as R2.
assert(Eb' : buffer_write(labSem.code_buffer t1)w1(w2w w2)=Some cb).
{ replace(labSem.code_buffer t1)with(code_buffer s)by(sr_destruct Hs;exact Hcb). exact Eb. }
eexists _,_,(inc_pc(labSem.set_code_buffer cb t1)). split; [reflexivity|]. split;cycle 1.
- cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+ apply paid_step; [exact(YhaW t1 r1 r2 _ _ w1 w2 cb ltac:(eassumption)R1 R2 Eb')|cbn;lia].
+ split; [cbn;lia|]. sr_destruct Hs. sr_split;try assumption;reflexivity.
- same_clock.
Qed.
 
Lemma weigh_ShMemOp op h r0 ad0 s : (0<=R)%Z -> (forall r ad,cost(inl(ShareMem op r ad))=h) ->
wcredited cost R(mk_price(Some(Z.of_N h-R)%Z)None None(Some(Z.of_N h)) [] []) (ShMemOp op r0 ad0,s).
Proof.
intros pos all. weigh_intro.
pose proof(evaluate_clock _ _ _ _ He)as less. destruct ad0 as[ad w]. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite word_exp_addr in He.
destruct(FLOOKUP(regs s)ad)as[[v|]|]eqn:Ead;try(injection He as <- <-;congruence).
fl_norm Hci. ci_split. pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s =? 0)eqn:Ec0; [injection He as <- <-;congruence|].
apply N.eqb_neq in Ec0. pose proof(shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr)as Hok.
unfold shm_ok in Hok. destruct r as[x|].
- destruct x;try contradiction. destruct Hok as[Hsh Hf].
eexists(Z.of_N h),h,_. split; [reflexivity|]. split; [unfold spent;cbn[snd];nia|]. cbn[wpost halt_view]. split.
+ rewrite <- (all r0(Addr ad w)). eapply YiZE; [eassumption|exact Hsh].
+ rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as(f & l' & t' & Hsh & Hsr & Hpc & Hcd & Hck & R1 & R2 & R3 & R4 & R5).
assert(Hc2 : labSem.clock t'=clock s2)by exact(sr_clock _ _ Hsr).
exists(Z.of_N h-R)%Z,h,(set_io_fp_regs(shift_seq 1(io_fp_regs t')) (set_io_regs(shift_seq 1(io_regs t'))t')).
split; [reflexivity|]. split; [unfold spent;cbn[snd];replace(Z.of_N(clock s)-Z.of_N(clock s2))%Z with 1%Z by lia;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try assumption.
+ rewrite <- (all r0(Addr ad w)). apply paid_step; [eapply Yha3; [eassumption|exact Hsh]|].
change(labSem.clock t1<=labSem.clock t'+1). lia.
+ cbn. rewrite Hcd. apply isPREFIX_REFL.
+ split; [|exact Hsr]. cbn[pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.
 
Lemma weigh_FFI lv idx ptr len ptr2 len2 ret s : (forall r lb,cost(inr(labLang.LocValue r lb))=lv) ->
let e := Z.of_N(lv+cost(inr(CallFFI idx)))in
wcredited cost R(mk_price(Some e)None None(Some e) [] []) (FFI idx ptr len ptr2 len2 ret,s).
Proof.
intros all e. weigh_intro. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
cbn[call_args]in Hca. repeat(apply Bool.andb_true_iff in Hca as[Hca ?]).
repeat match goal with H : bool_decide(_ = _) = true |- _ => apply bool_decide_spec in H;subst end.
pose proof Hs as Hs'. sr_destruct Hs'.
destruct(FLOOKUP(regs s) (len_reg t1))as[[w|]|]eqn:E1;try(injection He as <- <-;congruence).
destruct(FLOOKUP(regs s) (ptr_reg t1))as[[w2|]|]eqn:E2;try(injection He as <- <-;congruence).
destruct(FLOOKUP(regs s) (len2_reg t1))as[[w3|]|]eqn:E3;try(injection He as <- <-;congruence).
destruct(FLOOKUP(regs s) (ptr2_reg t1))as[[w4|]|]eqn:E4;try(injection He as <- <-;congruence).
destruct(read_bytearray w2(w2n w) (mem_load_byte_aux(memory s) (mdomain s) (be s)))as[bytes|]eqn:B1;
[|injection He as <- <-;congruence].
destruct(read_bytearray w4(w2n w3) (mem_load_byte_aux(memory s) (mdomain s) (be s)))as[bytes2|]eqn:B2;
[|injection He as <- <-;congruence].
fl_norm Hci. ci_split.
match goal with Hl : loc_to_pc n l(labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
set(ta := inc_pc(upd_reg(link_reg t1) (Loc n l)t1)).
assert(Rta : forall k,k <> link_reg t1 -> labSem.regs ta k = labSem.regs t1 k).
{ intros k Hk. subst ta. cbn[inc_pc set_pc upd_reg labSem.set_regs labSem.regs].
rewrite APPLY_UPDATE_THM. destruct(decide(link_reg t1 = k)); [congruence|reflexivity]. }
assert(Hlink : labSem.regs ta(link_reg t1) = Loc n l).
{ subst ta. cbn[inc_pc set_pc upd_reg labSem.set_regs labSem.regs]. rewrite APPLY_UPDATE_THM.
destruct(decide(link_reg t1 = link_reg t1)); [reflexivity|congruence]. }
assert(first : paid cost t1 ta lv).
{ rewrite <- (all(link_reg t1) (Lab n l)). apply paid_step; [eapply YdZl;eassumption|cbn;lia]. }
assert(Q1 : labSem.regs ta(len_reg ta)=Word w)by(change(len_reg ta)with(len_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E1)).
assert(Q2 : labSem.regs ta(ptr_reg ta)=Word w2)by(change(ptr_reg ta)with(ptr_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E2)).
assert(Q3 : labSem.regs ta(len2_reg ta)=Word w3)by(change(len2_reg ta)with(len2_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E3)).
assert(Q4 : labSem.regs ta(ptr2_reg ta)=Word w4)by(change(ptr2_reg ta)with(ptr2_reg t1);rewrite Rta by congruence;exact(sr_regs _ _ _ _ Hs E4)).
assert(M1 : read_bytearray w2(w2n w) (mem_load_byte_aux(mem ta) (mem_domain ta) (labSem.be ta))=Some bytes).
{ change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1). change(labSem.be ta)with(labSem.be t1).
rewrite Hmem,Hmd,Hbe. exact B1. }
assert(M2 : read_bytearray w4(w2n w3) (mem_load_byte_aux(mem ta) (mem_domain ta) (labSem.be ta))=Some bytes2).
{ change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1). change(labSem.be ta)with(labSem.be t1).
rewrite Hmem,Hmd,Hbe. exact B2. }
assert(ev : labSem.ffi ta=ffi s)by exact Hffi.
assert(Fc : asm_fetch ta=Some(LabAsm(CallFFI idx) (n2w 0) []0))by(subst ta;cbn;eassumption).
destruct(call_FFI(ffi s) (ExtCall idx)bytes bytes2)as[new_ffi new_bytes|outcome]eqn:Ecf;
injection He as <- <-;rewrite <- ev in Ecf.
- set(t2 := labSem.mk_state
(fun a0 => targetSem.get_reg_value(io_regs t1 0(ExtCall idx)a0) (labSem.regs ta a0)Word)
(fun n => io_fp_regs t1 0 n)
(write_bytearray w4 new_bytes(memory s) (mdomain s) (be s))
(mdomain s) (shared_mem_domain t1) (pc t1 + 1 + 1) (be s)new_ffi
(shift_seq 1(io_regs t1)) (cc_regs t1) (shift_seq 1(io_fp_regs t1)) (cc_fp_regs t1)
(labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
(labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
(link_reg t1)).
assert(same : YesY ta idx new_ffi new_bytes w4(pc t1+1+1) (labSem.clock t1)=t2).
{ unfold YesY. change(mem ta)with(mem t1). change(mem_domain ta)with(mem_domain t1).
change(labSem.be ta)with(labSem.be t1). rewrite Hmem,Hmd,Hbe. reflexivity. }
exists e,(lv+cost(inr(CallFFI idx))),t2. split; [reflexivity|]. split; [subst e;same_clock|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+ apply(paid_trans cost _ _ _ _ _ first). rewrite <- same.
apply paid_step; [|change(labSem.clock t1<=labSem.clock t1+1);lia].
exact(YhaV ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll new_ffi new_bytes _ Ecf).
+ split; [cbn;lia|].
subst t2. unfold state_rel. lab_cbn. stk_fields.
refine(conj _(conj _(conj eq_refl(conj eq_refl(conj Hsmd(conj eq_refl(conj eq_refl(conj Hclk
(conj Hcode(conj Hdom(conj Hsok(conj Hfail(conj Hl1(conj Hl2(conj Hl3(conj Hl4(conj Hlsr
(conj _(conj Hcc(conj Hal(conj Hsal(conj Hcb(conj Hcomp(conj Hco(conj Hcos(conj Hus
(conj Hust(conj Hua Hgd)))))))))))))))))))))))))))).
* intros k v Hk. rewrite FLOOKUP_DRESTRICT in Hk. destruct(classical_dec _)as[Hin|]; [|discriminate].
rewrite(Hio k(ExtCall idx)0 Hin). cbn[targetSem.get_reg_value].
rewrite Rta by(intros ->;exact(Hlsr Hin)). exact(Hregs k v Hk).
* intros k v Hk. discriminate Hk.
* intros k i n0 Hk. unfold shift_seq. exact(Hio k i(n0 + 1)Hk).
- eexists e,(lv+cost(inr(CallFFI idx))),_. split; [reflexivity|]. split; [subst e;same_clock|]. cbn[wpost halt_view]. split.
+ eapply(YcSi cost); [exact first|].
exact(YiZz cost ta idx _ _ _ w w2 w3 w4 n l bytes bytes2 _ Fc Q1 Q2 Q3 Q4 Hlink M1 M2 Hll outcome Ecf).
+ exact Hffi.
Qed.
End WeightedBlocks.

Theorem YlLl {a c ffi_t} (W:kinds a)R T p P(s:stackSem.state a c ffi_t) : (0<=R)%Z -> leaf p=true ->
wcost W R T p=Some P -> wcredited(YoC W)R P(p,s).
Proof.
intros pos L E. destruct p;cbn[leaf]in L;try discriminate L;cbn[wcost]in E;injection E as <-.
all: first[exact(weigh_Skip(YoC W)R s)|exact(weigh_Inst(YoC W)R _ s)|exact(weigh_Tick(YoC W)R s)
|exact(weigh_Halt(YoC W)R _ s)|exact(weigh_Return(YoC W)R _ s)|exact(weigh_Raise(YoC W)R _ s)
|exact(weigh_Continue(YoC W)R _ s)|exact(weigh_CodeBufferWrite(YoC W)R _ _ s)
|exact(weigh_Break(YoC W)R(k_jump W)_ s(fun _=>eq_refl))
|exact(weigh_LocValue(YoC W)R(k_loc W)_ _ _ s(fun _ _=>eq_refl))
|exact(weigh_ShMemOp(YoC W)R _(k_share W _)_ _ s pos(fun _ _=>eq_refl))
|exact(weigh_FFI(YoC W)R(k_loc W)_ _ _ _ _ _ s(fun _ _=>eq_refl))].
Qed.
End QdFc.

Module QdFd.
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
Import QaCW QaDc Qa87 Qbd7 Qb7O QbgJ QcK3 Qbr3.
Import ZArith.
Open Scope N_scope.

Section WeightedSequence.
Context {a : N} {c ffi_t : Type} (W:kinds a) (R:Z).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.

Theorem YlLo P Q c1 c2 s : wcredited(YoC W)R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) -> wcredited(YoC W)R Q(c2,u)) -> wcredited(YoC W)R(pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in *.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He.
destruct(evaluate(c1,s))as[res1 s1]eqn:E1.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[flatten]in Hci.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
assert(Hci1 : code_installed(pc t1) (append xs) (labSem.code t1) /\
code_installed(pc t1 + LENGTH(FILTER(negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH(FILTER(negb ∘ is_Label) (append(FST(if t then
(Append(Append xs(List[Label n 1 0]))ys, (nr1 || nr2,m2))
else(Append xs ys, (nr1 || nr2,m2)))))) =
LENGTH(FILTER(negb ∘ is_Label) (append xs)) + LENGTH(FILTER(negb ∘ is_Label) (append ys))).
{ destruct t;cbn[FST fst]in Hci |- *;rewrite ?append_Append, ?append_List in Hci |- *;
rewrite <- ?app_assoc in Hci |- *;cbn[app]in Hci |- *;
apply code_installed_append_imp in Hci as[Hx Hy]; (split; [exact Hx|]);
[cbn[code_installed is_Label]in Hy;destruct Hy as[_ Hy]|];
(split; [exact Hy|]);rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|];reflexivity. }
destruct Hci1 as(Hx & Hy & Hlen).
destruct res1 as[x|].
- injection He as <- <-.
destruct(first false(SOME x)s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)
as(b1 & ck & t2 & price1 & B & Hp).
destruct(YfBE P Q x b1 price1)as(d & price & le).
exists d,ck,t2. split; [exact price|]. split; [cbn[snd]in B;lia|]. cbn[fst snd]in Hp. rewrite F1 in Hp. eapply Ydfv; [discriminate|exact Hp].
- destruct(first false NONE s1 n l cs bs t1 E1 ltac:(discriminate)ltac:(discriminate)Hs Hca1 ltac:(cbn[fst snd];rewrite F1;exact Hx)Hev)
as(b1 & ck & t2 & price1 & B & Hp1).
cbn[fst snd]in Hp1. rewrite F1 in Hp1. cbn[FST fst]in Hp1. pose proof Hp1 as Hp1'.
cbn[wpost halt_view OPTION_MAP]in Hp1'.
destruct Hp1' as(_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
assert(Hci2 : code_installed(pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact(code_installed_isPREFIX _ _ _ _(conj Hy Hpre)). }
assert(Hev2 : EVERY(fun k => IS_SOME(loc_to_pc n k(labSem.code t2))) (cs ++ bs ++ [0])).
{ exact(every_is_some_loc_to_pc_prefix n _ _ _(conj Hev Hpre)). }
rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct(second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn[fst snd];rewrite F2;exact Hci2)Hev2)
as(b2 & ck' & t3 & price2 & B2 & Hp2).
cbn[fst snd]in Hp2. rewrite F2 in Hp2. cbn[FST fst]in Hp2.
destruct(YfBD P Q r b1 b2 price1 price2)as(d & price & le).
exists d, (ck + ck'),t3. split; [exact price|]. split; [cbn[snd]in B,B2;unfold spent in *;lia|]. eapply Yfko; [exact Hp1|exact Hp2|]. cbn[fst flatten]. rewrite F1,F2. exact Hlen.
Qed.
End WeightedSequence.
End QdFd.

Module QdFe.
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
Import QaCW QaDc Qa87 Qbd7 Qb7O QbgJ QcK3 Qbr3.
Import ZArith.
Open Scope N_scope.

Lemma YfBF {a} (W:kinds a) (x y:prog a)P Q(r:option(result a))b : (is_Skip x && is_Skip y)%bool=false ->
charge P r=Some b -> exists d,charge(YbsB W x y P Q)r=Some d /\ (Z.of_N(k_cmp W)+b<=d)%Z.
Proof. intros S E. unfold YbsB. rewrite S. apply Yeg7. rewrite charge_pshift,E. reflexivity. Qed.
Lemma YfBG {a} (W:kinds a) (x y:prog a)P Q(r:option(result a))b : (is_Skip x && is_Skip y)%bool=false ->
charge Q r=Some b -> exists d,charge(YbsB W x y P Q)r=Some d /\ (Z.of_N(k_cmp W)+b<=d)%Z /\
((is_Skip x || is_Skip y || noret x || noret y)%bool=false -> r=None -> (Z.of_N(k_cmp W)+Z.of_N(k_jump W)+b<=d)%Z).
Proof.
intros S E. unfold YbsB,ofw. rewrite S.
destruct(is_Skip x || is_Skip y || noret x || noret y)%bool.
- destruct(YcK4(pshift(Z.of_N(k_cmp W))P) (pshift(Z.of_N(k_cmp W))Q)r(Z.of_N(k_cmp W)+b))as(d & D & le);
[rewrite charge_pshift,E;reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct(YcK4(pshift(Z.of_N(k_cmp W))P) (pshift(Z.of_N(k_cmp W)) (YaPD(Z.of_N(k_jump W))Q))r
(Z.of_N(k_cmp W)+match r with None=>Z.of_N(k_jump W)+b | Some _=>b end))as(d & D & le);
[rewrite charge_pshift,(YfBC _ _ _ _ E);reflexivity|].
exists d. split; [exact D|]. split; [destruct r;lia|intros _ ->;lia].
Qed.

Section WeightedConditional.
Context {a : N} {c ffi_t : Type} (W:kinds a) (R:Z).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.

Lemma YdeF(t1:labSem.state a c ffi_t)cmp r1 ri L1 L2 w b l0 p :
asm_fetch t1 = SOME(LabAsm(JumpCmp cmp r1 ri(Lab L1 L2))w b l0) ->
wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) = SOME true ->
loc_to_pc L1 L2(labSem.code t1) = SOME p -> paid(YoC W)t1(upd_pc p t1) (k_cmp W).
Proof.
intros F C L. exact(paid_step(YoC W)_ _ _(YfaC _ _ _ _ _ _ _ _ _ _ F C L) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma YcFs(t1:labSem.state a c ffi_t)cmp r1 ri lb w b l0 :
asm_fetch t1 = SOME(LabAsm(JumpCmp cmp r1 ri lb)w b l0) ->
wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) = SOME false ->
paid(YoC W)t1(upd_pc(pc t1 + 1)t1) (k_cmp W).
Proof.
intros F C. exact(paid_step(YoC W)_ _ _(YfaB _ _ _ _ _ _ _ _ F C) (N.le_add_r(labSem.clock t1)1)).
Qed.
Lemma YlLG(t1:labSem.state a c ffi_t)L1 L2 w b l0 p :
asm_fetch t1 = SOME(LabAsm(Jump(Lab L1 L2))w b l0) -> loc_to_pc L1 L2(labSem.code t1) = SOME p ->
paid(YoC W)t1(upd_pc p t1) (k_jump W).
Proof.
intros F L. exact(paid_step(YoC W)_ _ _(YbQR _ _ _ _ _ _ _ F L) (N.le_add_r(labSem.clock t1)1)).
Qed.

Lemma YhoT P p s t1 n cs bs : wcredited(YoC W)R P(p,s) -> state_rel s t1 ->
EVERY(fun k => IS_SOME(loc_to_pc n k(labSem.code t1))) (cs ++ bs ++ [0]) ->
is_Skip p=true -> exists e,p_next P=Some e /\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct(H false None s n 0 cs bs t1(evaluate_Skip s)ltac:(discriminate)ltac:(discriminate)Hs eq_refl Logic.I Hev)
as(e & ck & t2 & E & le & _). exists e. split; [exact E|]. unfold spent in le. cbn[snd]in le. lia.
Qed.

Theorem YlLk P Q cmp r1 ri c1 c2 s : wcredited(YoC W)R P(c1,s) -> wcredited(YoC W)R Q(c2,s) ->
wcredited(YoC W)R(YbsB W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in *.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(get_var r1 s)as[x|]eqn:Ex; [|injection He as <- <-;congruence].
destruct(get_var_imm ri s)as[y|]eqn:Ey; [|injection He as <- <-;congruence].
destruct(wordSem.word_cmp cmp x y)as[b|]eqn:Eb; [|injection He as <- <-;congruence].
assert(Rx : read_reg r1 t1 = x)by(unfold get_var in Ex;exact(sr_regs _ _ _ _ Hs Ex)).
assert(Ry : reg_imm ri t1 = y)by exact(state_rel_get_var_imm _ _ _ _(conj Hs Ey)).
assert(Ecmp : wordSem.word_cmp cmp(read_reg r1 t1) (reg_imm ri t1) = SOME b)by(rewrite Rx,Ry;exact Eb).
assert(Encmp : wordSem.word_cmp(negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME(negb b))
by(rewrite word_cmp_negate,Ecmp;reflexivity).
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca1 Hca2].
cbn[fst flatten]in Hci |- *.
destruct(flatten false c1 n l cs bs)as[xs[nr1 m1]]eqn:F1.
destruct(flatten false c2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
pose proof(YdvP c1 false n l cs bs)as flag1. rewrite F1 in flag1. cbn[FST SND fst snd]in flag1.
pose proof(YdvP c2 false n m1 cs bs)as flag2. rewrite F2 in flag2. cbn[FST SND fst snd]in flag2.
pose proof(YhoT P c1 s t1 n cs bs first Hs Hev)as skip1.
pose proof(YhoT Q c2 s t1 n cs bs second Hs Hev)as skip2.
assert(IH1 : forall t1',state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed(pc t1') (append xs) (labSem.code t1') ->
EVERY(fun k => IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate(c1,s) = (r,s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge(YbsB W c1 c2 P Q)r=Some d) /\ (Z.of_N(k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z /\ wpost(YoC W)r s2 t1' t2 ck(append xs)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca1)
ltac:(cbn[fst];rewrite F1;exact Hc')Hv')as(e & ck & t2 & price & bound & Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F1 in Hp.
destruct(is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists(Z.of_N(k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct(YfBF W c1 c2 P Q r e both price)as(d & D & le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert(IH2 : forall t1',state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed(pc t1') (append ys) (labSem.code t1') ->
EVERY(fun k => IS_SOME(loc_to_pc n k(labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate(c2,s) = (r,s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge(YbsB W c1 c2 P Q)r=Some d) /\ (Z.of_N(k_cmp W)+Z.of_N ck<=d+R*spent s s2)%Z /\
((is_Skip c1 || is_Skip c2 || noret c1 || noret c2)%bool=false -> r=None -> (Z.of_N(k_cmp W)+Z.of_N(k_jump W)+Z.of_N ck<=d+R*spent s s2)%Z) /\ wpost(YoC W)r s2 t1' t2 ck(append ys)n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct(second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn[fst];rewrite L1,L2,L3,L4,L5;exact Hca2)
ltac:(cbn[fst];rewrite F2;exact Hc')Hv')as(e & ck & t2 & price & bound & Hp).
cbn[fst]in Hp. cbn[snd]in bound. rewrite F2 in Hp.
destruct(is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists(Z.of_N(k_cmp W)+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as[-> _];discriminate|]. auto. }
destruct(YfBG W c1 c2 P Q r e both price)as(d & D & le & more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y;specialize(more X Y);lia|]. auto. }
clear first second.
destruct(is_Skip c1)eqn:S1, (is_Skip c2)eqn:S2;cbn[andb FST fst]in Hci |- *.
-  
apply is_Skip_true in S1,S2;subst c1 c2.
destruct b;rewrite evaluate_Skip in He;injection He as <- <-.
all: destruct(skip1 eq_refl)as(e1 & X1 & Y1), (skip2 eq_refl)as(e2 & X2 & Y2).
all: exists(Z.max e1 e2),0,t1;split; [cbn;rewrite X1,X2;reflexivity|];split; [unfold spent;lia|];rewrite append_List;apply Ydfw;exact Hs.
-  
apply is_Skip_true in S1;subst c1.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn[app]in Hci |- *.
ci_split. destruct b.
+ rewrite evaluate_Skip in He;injection He as <- <-.
destruct(skip1 eq_refl)as(e & X & Y).
destruct(YfBF W(a:=a)Skip c2 P Q None e S2 X)as(d & D & le).
exists d, (k_cmp W + 0), (upd_pc(pc t1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1). split; [exact D|]. split; [unfold spent;lia|].
eapply YaSN.
* eapply YdeF; [eassumption|exact Ecmp|]. eassumption.
* apply Ydfw,state_rel_with_pc,Hs.
* len_tac.
+ destruct(IH2(upd_pc(pc t1 + 1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & more & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
* eapply YcFs; [eassumption|exact Ecmp].
* exact Hp.
* cbn[pc upd_pc set_pc]. len_tac.
-  
apply is_Skip_true in S2;subst c2.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn[app]in Hci |- *.
ci_split. destruct b.
+ destruct(IH1(upd_pc(pc t1 + 1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
* eapply YcFs; [eassumption|exact Encmp].
* exact Hp.
* cbn[pc upd_pc set_pc]. len_tac.
+ rewrite evaluate_Skip in He;injection He as <- <-.
destruct(skip2 eq_refl)as(e & X & Y).
destruct(YfBG W(a:=a)c1 Skip P Q None e ltac:(rewrite S1;reflexivity)X)as(d & D & le & _).
exists d, (k_cmp W + 0), (upd_pc(pc t1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1). split; [exact D|]. split; [unfold spent;lia|].
eapply YaSN.
* eapply YdeF; [eassumption|exact Encmp|]. eassumption.
* apply Ydfw,state_rel_with_pc,Hs.
* len_tac.
-  
pose proof(@no_ret_correct a c ffi_t false c1 n l cs bs)as NR1. rewrite F1 in NR1. cbn[FST SND fst snd]in NR1.
pose proof(@no_ret_correct a c ffi_t false c2 n m1 cs bs)as NR2. rewrite F2 in NR2. cbn[FST SND fst snd]in NR2.
destruct nr1; [|destruct nr2];cbn[FST fst]in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *;rewrite <- ?app_assoc in Hci |- *;cbn[app]in Hci |- *;
ci_split.
+   destruct b.
* assert(Hrn : r <> NONE)by(intros ->;specialize(NR1 eq_refl s);rewrite He in NR1;discriminate).
destruct(IH1(upd_pc(pc t1 + 1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
-- eapply YcFs; [eassumption|exact Encmp].
-- apply(Ydfv _ _ _ _ _ _(append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
* destruct(IH2(upd_pc(pc t1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs)))t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & more & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
-- eapply YdeF; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+   destruct b.
* destruct(IH1(upd_pc(pc t1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append ys)))t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
-- eapply YdeF; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* assert(Hrn : r <> NONE)by(intros ->;specialize(NR2 eq_refl s);rewrite He in NR2;discriminate).
destruct(IH2(upd_pc(pc t1 + 1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & more & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
-- eapply YcFs; [eassumption|exact Ecmp].
-- apply(Ydfv _ _ _ _ _ _(append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
-- cbn[pc upd_pc set_pc]. len_tac.
+   destruct b.
* destruct(IH1(upd_pc(pc t1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append ys)) + 1)t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & Hp).
exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
-- eapply YdeF; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* destruct(IH2(upd_pc(pc t1 + 1)t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at)Hev He)as(d & ck & t2 & price & bound & more & Hp).
destruct r as[r'|].
-- exists d, (k_cmp W + ck),t2. split; [apply price;first[reflexivity|assumption|rewrite ?S1,?S2;reflexivity]|]. split; [lia|]. eapply YaSN.
++ eapply YcFs; [eassumption|exact Ecmp].
++ apply(Ydfv _ _ _ _ _ _(append ys) (append ys ++ LabAsm(Jump(Lab n(m2 + 1))) (n2w 0) []0 ::
Label n m2 0 :: append xs ++ [Label n(m2 + 1)0])); [discriminate|exact Hp].
++ cbn[pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn[wpost halt_view OPTION_MAP]in Hp'.
destruct Hp' as(_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
cbn[pc upd_pc set_pc]in Hpc. cbn[labSem.code upd_pc set_pc]in Hpre.
match goal with
| Hj : asm_fetch_aux _ _ = SOME(LabAsm(Jump(Lab n(m2 + 1)))_ _ _),
Hl : loc_to_pc n(m2 + 1)_ = SOME ?E |- _ =>
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre))as Hj';
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hl Hpre))as Hl';
exists d, (k_cmp W + (ck + (k_jump W + 0))), (upd_pc E t2)
end.
split; [apply price;reflexivity|]. split; [specialize(more ltac:(rewrite <- flag1, <- flag2;reflexivity)eq_refl);lia|].
set(JT := LabAsm(Jump(Lab n(m2 + 1))) (n2w 0) []0 :: Label n m2 0 ::
append xs ++ [Label n(m2 + 1)0]).
eapply(YaSN _ _ _ _ _ _ _ _(append ys ++ JT)).
++ eapply YcFs; [eassumption|exact Ecmp].
++ eapply(Yfko _ _ _ _ _ _ _ _ _(append ys)JT(append ys ++ JT)); [exact Hp| |].
** eapply(YaSN _ _ _ _ _ _ _ _[]JT).
--- eapply YlLG; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply Ydfw,state_rel_with_pc,Hs2.
--- rewrite Hpc. subst JT. len_tac.
** rewrite LENGTH_FILTER_app. reflexivity.
++ subst JT. cbn[pc upd_pc set_pc]. len_tac.
Qed.


End WeightedConditional.
End QdFe.

Module QdFf.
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
Import QaCW QaDc.
Import ZArith.

Import Qa87 Qbd7 QbgJ Qbr3.
Section WeightedLoop.
Context {a : N} {c ffi_t : Type} (W : kinds a).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.

 
Lemma Yceg r r' (s2:stackSem.state a c ffi_t)t1 t2 w(L L':list(line a))n cs bs cs' bs' :
r<>None -> r'<>None -> halt_view r=halt_view r' ->
OPTION_MAP(fun x=>result_view x n cs bs)r'=OPTION_MAP(fun x=>result_view x n cs' bs')r ->
wpost(YoC W)r s2 t1 t2 w L n cs' bs' -> wpost(YoC W)r' s2 t1 t2 w L' n cs bs.
Proof.
intros A B C D H. unfold wpost in *. rewrite <- C,D. destruct(halt_view r); [exact H|].
destruct r as[x|]; [|congruence]. exact H.
Qed.

 
Lemma YjzB R B P(res:option(result a))d : Yb3e W R B=Some P ->
cont_loop res=true -> charge B res=Some d -> (d+Z.of_N(k_jump W)<=R)%Z.
Proof.
unfold Yb3e,ofw. intros rule more E. apply cont_loop_IMP in more.
destruct(p_next B)as[x|]eqn:X, (level(p_continue B)0)as[y|]eqn:Y;cbn[zmax]in rule;
match type of rule with
| (if(?q<=?R)%Z then _ else _)=_ => destruct(Z.leb_spec q R); [clear rule|discriminate rule]
| _ => idtac end;
destruct more as[->| ->];cbn[charge]in E;rewrite ?X, ?Y in E;try discriminate E;
injection E as <-;lia.
Qed.

 
Lemma YjzA R B P(res:option(result a)) : Yb3e W R B=Some P ->
cont_loop res=false -> charge P(exit_loop res)=charge B res.
Proof.
intros rule stop.
assert(E:P=mk_price(level(p_break B)0) (p_return B) (p_raise B) (p_halt B)
(List.tl(p_break B)) (List.tl(p_continue B)))
by(unfold Yb3e in rule;cbv zeta in rule;
match type of rule with(if ?q then _ else _)=_ => destruct q end;congruence).
subst P. clear rule. destruct res as[x|]; [|discriminate stop].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in stop|-*;try reflexivity.
- destruct(N.eqb_spec k 0)as[->|nz]; [reflexivity|]. exact(QcBk.level_tl _ _ nz).
- apply N.eqb_neq in stop. exact(QcBk.level_tl _ _ stop).
Qed.

 
Theorem YlLm R B P c1 s :
Yb3e W R B=Some P -> wcredited(YoC W)R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 ->
wcredited(YoC W)R P(Loop c1,dec_clock u)) -> wcredited(YoC W)R P(Loop c1,s).
Proof.
intros rule body_price IH. rename B into inner. fc_intro.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct(evaluate(c1,s))as[res s1]eqn:E1.
cbn[call_args]in Hca.
cbn[flatten]in Hci |- *.
destruct(flatten false c1 n(l + 2) (l :: cs) ((l + 1) :: bs))as[xs[nr1 m1]]eqn:F1.
cbn[FST fst]in Hci |- *. rewrite ?append_Append, ?append_List in Hci |- *.
rewrite <- ?app_assoc in Hci |- *. cbn[app]in Hci |- *.
assert(Hci_all : True -> code_installed(pc t1) (Label n l 0 :: append xs ++
[LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l + 1)0]) (labSem.code t1))by(intros _;exact Hci).
ci_split.
match goal with
| H1 : loc_to_pc n l _ = SOME ?P1,H2 : loc_to_pc n(l + 1)_ = SOME ?P2 |- _ =>
rename H1 into Ll;rename H2 into Ll1
end.
assert(Hev1 : EVERY(fun k => IS_SOME(loc_to_pc n k(labSem.code t1))) ((l :: cs) ++ ((l + 1) :: bs) ++ [0])).
{ unfold is_true in *. rewrite EVERY_Forall in Hev |- *. cbn[app]. constructor; [rewrite Ll;reflexivity|].
apply Forall_app in Hev as[Hc Hbs]. apply Forall_app;split; [exact Hc|].
constructor; [rewrite Ll1;reflexivity|exact Hbs]. }
destruct(body_price false res s1 n(l + 2) (l :: cs) ((l + 1) :: bs)t1 E1
ltac:(intros ->;destruct(cont_loop(SOME Error))eqn:X; [discriminate X|];
injection He as <- <-;exact(Hr eq_refl))
ltac:(intros ->;cbn[cont_loop exit_loop]in He;injection He as <- <-;exact(Ht eq_refl))
Hs Hca ltac:(cbn[fst];rewrite F1;ci_at)Hev1)as(d & ck & t2 & price_ok & bound & Hp). cbn[snd]in bound.

cbn[fst]in Hp. rewrite F1 in Hp. cbn[FST fst]in Hp.
match goal with
| H : asm_fetch_aux _ _ = SOME(LabAsm(Jump(Lab n l))_ _ _) |- _ => rename H into Hjmp
end.
destruct(cont_loop res)eqn:Ecl.
-  
assert(J : paid(YoC W)t1 t2 ck /\
len_reg t2 = len_reg t1 /\ ptr_reg t2 = ptr_reg t1 /\ len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\ link_reg t2 = link_reg t1 /\
isPREFIX(labSem.code t1) (labSem.code t2) /\ state_rel s1 t2 /\
asm_fetch_aux(pc t2) (labSem.code t2) = SOME(LabAsm(Jump(Lab n l)) (n2w 0) []0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as[->| ->].
- cbn[wpost halt_view OPTION_MAP]in Hp. destruct Hp as(A & B & C & D & E & F & G & Hpc & Hs1).
repeat(split; [assumption|]).
rewrite Hpc. exact(afa_isPREFIX _ _ _ _(conj Hjmp G)).
- cbn[wpost halt_view OPTION_MAP result_view]in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as(A & B & C & D & E & F & G & Hs1 & Hj). cbn[code_installed is_Label]in Hj.
repeat(split; [assumption|]). exact(proj1 Hj). }
destruct J as(Hev2 & R1 & R2 & R3 & R4 & R5 & Hpre & Hs1 & Hj).
pose proof(sr_clock _ _ Hs1)as Hc2.
destruct(clock s1 =? 0)eqn:Ec0.
+ injection He as <- <-. exfalso;exact(Ht eq_refl).
+ apply N.eqb_neq in Ec0.
specialize(IH res s1 eq_refl Ecl Ec0).
pose proof(YjzB _ _ _ _ _ rule Ecl price_ok)as cheap.
set(t1' := upd_pc(pc t1) (labSem.dec_clock t2)).
assert(Hs1' : state_rel(dec_clock s1)t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hs1).
assert(Ll' : loc_to_pc n l(labSem.code t2) = SOME(pc t1))by exact(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll Hpre)).
destruct(IH false r s2 n l cs bs t1' He Hr Ht Hs1'
ltac:(cbn[fst call_args];subst t1';cbn[upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg];rewrite R1,R2,R3,R4,R5;exact Hca)
ltac:(cbn[fst flatten];rewrite F1;cbn[FST fst];rewrite ?append_Append, ?append_List;
rewrite <- ?app_assoc;cbn[app];subst t1';cbn[pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
exact(code_installed_isPREFIX _ _ _ _(conj(Hci_all Logic.I)Hpre)))
ltac:(subst t1';exact(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev Hpre))))
as(e & ck3 & t3 & paid3 & bound3 & Hp3).
cbn[fst flatten]in Hp3. rewrite F1 in Hp3. cbn[FST fst]in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite <- ?app_assoc in Hp3. cbn[app]in Hp3.
exists e, (ck + k_jump W + ck3),t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0;cbn[fst snd]in bound3;unfold spent in *;
change(clock(dec_clock s1))with(clock s1-1)in bound3;
rewrite N2Z.inj_sub in bound3 by lia;rewrite !N2Z.inj_add;change(Z.of_N 1)with 1%Z in bound3;lia|].
apply(Ycef _ _ _ _ t1' _ _ _ _(Label n l 0 :: append xs ++
[LabAsm(Jump(Lab n l)) (n2w 0) []0;Label n(l + 1)0])_ _ _); [| exact Hp3 | | | | | | |].
* apply(paid_trans _ _ t2 _ _ _ Hev2).
exact(YbLJ(YoC W)t2(inr(Jump(Lab n l))) (upd_pc(pc t1)t2) (YbQR t2 n l(n2w 0) []0 _ Hj Ll')eq_refl).
* exact R1.
* exact R2.
* exact R3.
* exact R4.
* exact R5.
* exact Hpre.
* reflexivity.
-  
injection He as <- <-.
pose proof(eq_trans(YjzA _ _ _ _ rule Ecl)price_ok)as due.
destruct res as[x|]; [|discriminate Ecl].
destruct x as[w|w|k|k|w| |f|];cbn[exit_loop cont_loop]in Ecl,due |- *.
+ exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ destruct(k =? 0)eqn:Ek.
* apply N.eqb_eq in Ek;subst k. exists d,ck,t2. split; [exact due|]. split; [exact bound|].
cbn[wpost halt_view OPTION_MAP result_view]in Hp |- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as(A & B & C & D & E & F & G & _ & Hw).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Ll1 G))as Ll1'.
destruct(Hw _ Ll1')as[Hw1 Hw2].
post_split;try assumption. split; [|exact Hw2]. rewrite <- Hw1. len_tac.
* exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with((k - 1) + 1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ apply N.eqb_neq in Ecl.
exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn[OPTION_MAP result_view]. f_equal. f_equal.
replace k with((k - 1) + 1)at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d,ck,t2. split; [exact due|]. split; [exact bound|]. apply(fun H1 H2 H3 H4 => Yceg _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exfalso;exact(Hr eq_refl).
Qed.

 


End WeightedLoop.
End QdFf.

Module QdFg.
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
Import QaCW QaDc Qa87 Qbd7 QbgJ Qbr3.
Import ZArith.
Open Scope N_scope.

 
Lemma YjAv {b a} (W:kinds b)R F(r:option(result a)) : bad_fun_return r=false ->
charge(YdFs W R F)r=charge(Ybem R(k_cmp W)F)r.
Proof.
assert(none : forall x,zmax None x=x)by(intros[x|];reflexivity).
destruct r as[[]|];intros E;try discriminate E;try reflexivity;apply none.
Qed.
Lemma YiBL {a} R j F(r:option(result a))b : bad_fun_return r=false ->
charge F r=Some b -> charge(Ybem R j F)r=Some(Z.of_N j-R+b)%Z.
Proof. destruct r as[[]|];cbn;try discriminate;intros _ ->;reflexivity. Qed.

Section WeightedTailCalls.
Context {a : N} {c ffi_t : Type} (W:kinds a) (R:Z).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.



Lemma Yfit j F s res s' t1 t1' (L L':list(line a))n cs bs n' cs' bs' :
bad_fun_return res=false -> clock s<>0 -> paid(YoC W)t1 t1' j ->
len_reg t1'=len_reg t1 -> ptr_reg t1'=ptr_reg t1 -> len2_reg t1'=len2_reg t1 ->
ptr2_reg t1'=ptr2_reg t1 -> link_reg t1'=link_reg t1 ->
isPREFIX(labSem.code t1) (labSem.code t1') ->
(exists b X t2,charge F res=Some b /\ (Z.of_N X<=b+R*spent(dec_clock s)s')%Z /\
wpost(YoC W)res s' t1' t2 X L' n' cs' bs') ->
exists b X t2,charge(Ybem R j F)res=Some b /\ (Z.of_N X<=b+R*spent s s')%Z /\
wpost(YoC W)res s' t1 t2 X L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre(b & X & t2 & Ch & bound & Hp).
exists(Z.of_N j-R+b)%Z,(j+X),t2. split; [exact(YiBL _ _ _ _ _ Hb Ch)|]. split.
{ replace(spent s s')with(1+spent(dec_clock s)s')%Z
by(unfold spent;change(clock(dec_clock s))with(clock s-1);lia).
rewrite Z.mul_add_distr_l. lia. }
destruct res as[x|]; [|discriminate Hb].
assert(Hv : forall nn cc bb,result_view x nn cc bb = result_view x n' cs' bs')
by(destruct x;try discriminate Hb;reflexivity).
unfold wpost in *. destruct(halt_view(SOME x))as[res|].
- destruct Hp as[H Hffi]. split; [exact(YcSi _ _ _ _ _ _ _ Hstep H)|exact Hffi].
- cbn[OPTION_MAP]in *. rewrite Hv. destruct Hp as(P & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
post_split;try congruence;try exact Hm.
+ exact(paid_trans _ _ _ _ _ _ Hstep P).
+ exact(isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.
Lemma call_paid s t1 dest prog0 : state_rel s t1 -> find_code dest(regs s) (code s)=Some prog0 ->
asm_fetch_aux(pc t1) (labSem.code t1)=Some(compile_jump dest) ->
exists loc pc0,lookup loc(code s)=Some prog0 /\ loc_to_pc loc 0(labSem.code t1)=Some pc0 /\
paid(YoC W)t1(upd_pc pc0(labSem.dec_clock t1)) (YaOZ W dest).
Proof.
intros Hs Hf Hfe. destruct dest as[d|r];cbn[find_code compile_jump]in Hf,Hfe.
- destruct(sr_code _ _ _ _ Hs Hf)as(_ & pc0 & _ & Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YbLJ _ t1 _(upd_pc pc0 t1) (YbQR t1 d 0 _ _ _ pc0 Hfe Hl)eq_refl).
- destruct(FLOOKUP(regs s)r)as[[w|loc k]|]eqn:Er;try discriminate Hf.
destruct(k =? 0)eqn:Ek; [|discriminate Hf]. apply N.eqb_eq in Ek;subst k.
destruct(sr_code _ _ _ _ Hs Hf)as(_ & pc0 & _ & Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YbLJ _ t1 _(upd_pc pc0 t1) (YdaO t1 r _ _ loc 0 pc0 Hfe(sr_regs _ _ _ _ Hs Er)Hl)eq_refl).
Qed.

Theorem weigh_Call_none dest F s :
(forall p,find_code dest(regs s) (code s)=Some p -> clock s<>0 -> wcredited(YoC W)R F(p,dec_clock s)) ->
wcredited(YoC W)R(Ybem R(YaOZ W dest)F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in *. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as <- <-;congruence].
replace(negb(bool_decide(@NONE(prog a * (N * N)) = NONE)))with false in He
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s =? 0)eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
destruct(call_paid s t1 dest prog0 Hs Ef ltac:(eassumption))
as(loc & pc0 & El & Hl & Hstep).
destruct(sr_code _ _ _ _ Hs El)as(Hca0 & pc0' & Hcp0 & Hl0). rewrite Hl in Hl0. injection Hl0 as <-.

set(t1' := upd_pc pc0(labSem.dec_clock t1)).
apply(Yfit(YaOZ W dest)F s _ _ t1 t1' _(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))_ _ _ loc[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+ exact Hstep.
+ specialize(IH _ eq_refl Ec0). exact(IH true res s' loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl;reflexivity)).
Qed.

Theorem weigh_RawCall i F s :
(forall x y,lookup i(code s)=Some(Seq x y) -> clock s<>0 -> wcredited(YoC W)R F(y,dec_clock s)) ->
wcredited(YoC W)R(Ybem R(k_jump W)F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in *. rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as <- <-;congruence].
destruct prog0 as[| | | | | | p1 body | | | | | | | | | | | | | | | | | | | | | | | | | | | ];
cbn[dest_Seq]in He;try(injection He as <- <-;congruence).
pose proof(sr_clock _ _ Hs)as Hc.
fl_norm Hci. ci_split.
destruct(clock s =? 0)eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0 & pc0 & Hcp0 & Hl0).
cbn[call_args]in Hca0. apply Bool.andb_true_iff in Hca0 as[_ Hcab].
cbn[flatten]in Hcp0.
destruct(flatten false p1 i(stack_alloc.next_lab(Seq p1 body)2) [] [])as[xs[nr1 m1]]eqn:F1.
destruct(flatten false body i m1[] [])as[ys[nr2 m2]]eqn:F2.
cbn[FST fst]in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite <- ?app_assoc in Hcp0. cbn[app]in Hcp0.
apply code_installed_append_imp in Hcp0 as[_ Hcp0]. cbn[code_installed is_Label]in Hcp0.
destruct Hcp0 as[Hl1 Hcy].

set(P1 := pc0 + LENGTH(FILTER(negb ∘ is_Label) (append xs))).
set(t1' := upd_pc P1(labSem.dec_clock t1)).
apply(Yfit(k_jump W)F s _ _ t1 t1' _(append ys)_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
+ exact(YbLJ _ t1 _(upd_pc P1 t1) (YbQR t1 i 1 _ _ _ P1 ltac:(eassumption)Hl1)eq_refl).
+ specialize(IH _ _ eq_refl Ec0). destruct(IH false res s' i m1[] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hcab
ltac:(cbn[fst];rewrite F2;exact Hcy)
ltac:(subst t1';cbn;rewrite Hl0;reflexivity))as(b & X & t2 & Ch & bound & Hp).
cbn[fst]in Hp. rewrite F2 in Hp. exists b,X,t2;auto.
Qed.

Theorem weigh_JumpLower r1 r2 i F s :
(forall p,lookup i(code s)=Some p -> clock s<>0 -> wcredited(YoC W)R F(p,dec_clock s)) ->
wcredited(YoC W)R(YdFs W R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev;cbn[fst snd]in *. rewrite evaluate_eqn in He. cbn[evaluate_body]in He. unfold get_var in He.
destruct(FLOOKUP(regs s)r1)as[[x|]|]eqn:E1;try(injection He as <- <-;congruence).
destruct(FLOOKUP(regs s)r2)as[[y|]|]eqn:E2;try(injection He as <- <-;congruence).
pose proof(sr_regs _ _ _ _ Hs E1)as R1. pose proof(sr_regs _ _ _ _ Hs E2)as R2.
fl_norm Hci. ci_split.
destruct(asm.word_cmp Lower x y)eqn:Elw.
- cbn[find_code]in He. destruct(lookup i(code s))as[prog0|]eqn:El; [|injection He as <- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s =? 0)eqn:Ec0.
+ injection He as <- <-. congruence.
+ apply N.eqb_neq in Ec0.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ep.
destruct(bad_fun_return res)eqn:Eb;injection He as <- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca0 & pc0 & Hcp0 & Hl0).

set(t1' := upd_pc pc0(labSem.dec_clock t1)).
rewrite(YjAv W R F res Eb).
apply(Yfit(k_cmp W)F s _ _ t1 t1' _(append(FST(flatten true prog0 i(stack_alloc.next_lab prog0 2) [] [])))_ _ _ i[] []Eb Ec0);try reflexivity;try apply isPREFIX_REFL.
* refine(YbLJ _ t1 _(upd_pc pc0 t1) (YfaC t1 Lower r1(Reg r2)i 0 _ _ _ pc0 ltac:(eassumption)_ Hl0)eq_refl).
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
* specialize(IH _ eq_refl Ec0). exact(IH true res s' i(stack_alloc.next_lab prog0 2) [] []t1' Ep Hr Hto
ltac:(subst t1';apply state_rel_with_pc,state_rel_dec_clock,Hs)Hca0 Hcp0
ltac:(subst t1';cbn;rewrite Hl0;reflexivity)).
- injection He as <- <-.
exists(Z.of_N(k_cmp W)),(k_cmp W),(inc_pc t1). split; [reflexivity|]. split; [unfold spent;lia|].
cbn[wpost halt_view OPTION_MAP]. post_split;try reflexivity;try apply isPREFIX_REFL.
+ refine(paid_step _ t1 _(inc_pc t1) (YfaB t1 Lower r1(Reg r2)_ _ _ _ ltac:(eassumption)_)_); [|cbn;lia].
cbn[reg_imm]. rewrite R1,R2,word_cmp_Word,Elw. reflexivity.
+ split; [cbn;lia|]. apply(state_rel_with_pc(pc t1 + 1)),Hs.
Qed.
End WeightedTailCalls.
End QdFg.

Module QdFh.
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
Import ZArith.
Import QaCW QaDc Qa87 Qbd7 QcSx QbgJ Qbr3.
Open Scope N_scope.

 
Lemma YhTR {a} (W:kinds a)R dest F Q(r:option(result a))b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge(Yaz8 W R dest F Q None)r=Some e /\ (ofw(k_loc W+YaOZ W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yaz8. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite charge_pmax,charge_pshift,EQ. apply zmax_right. reflexivity.
Qed.
 
Definition YbSO {a} (W:kinds a) (r:option(result a)) : Z := match r with None=>ofw(k_jump W) | Some _=>0 end.
Lemma YhTS {a} (W:kinds a)R dest F Q K(r:option(result a))b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge(Yaz8 W R dest F Q(Some K))r=Some e /\ (ofw(k_loc W+YaOZ W dest)-R+b+d+YbSO W r<=e)%Z.
Proof.
intros EF EQ. unfold Yaz8. cbv zeta. rewrite EF. cbn[zshift option_map after].
assert(EN:charge(YaPD(ofw(k_jump W))Q)r=Some(YbSO W r+d)%Z).
{ destruct r as[x|]; [destruct x;cbn[charge YaPD YbSO p_return p_raise p_halt p_break p_continue]in *;rewrite ?Z.add_0_l;exact EQ|].
cbn[charge YaPD YbSO p_next]in *. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift,EN.
match goal with |- context[zmax ?u(zmax(zshift ?x(Some ?y)) ?v)] =>
destruct(zmax_left(zshift x(Some y))v _ eq_refl)as(e & -> & big);
destruct(zmax_right u(Some e)_ eq_refl)as(e' & E' & big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma YhTQ {a} (W:kinds a)R dest F Q K(r:option(result a))b d : p_raise F=Some b -> charge K r=Some d ->
exists e,charge(Yaz8 W R dest F Q(Some K))r=Some e /\ (ofw(k_loc W+YaOZ W dest)-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold Yaz8. cbv zeta. rewrite EF. cbn[zshift option_map after].
rewrite !charge_pmax, !charge_pshift,EQ.
match goal with |- context[zmax ?u(zmax ?v(zshift ?x(Some d)))] =>
destruct(zmax_right v(zshift x(Some d))_ eq_refl)as(e & -> & big);
destruct(zmax_right u(Some e)_ eq_refl)as(e' & E' & big')end.
exists e'. split; [exact E'|lia].
Qed.
Lemma YhTP {a} (W:kinds a)R dest F Q(w:word_loc a)b : p_raise F=Some b ->
exists e,charge(Yaz8 W R dest F Q None) (Some(Exception w))=Some e /\ (ofw(k_loc W+YaOZ W dest)-R+b<=e)%Z.
Proof. intros EF. unfold Yaz8. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn[charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma Yfzq {a} (W:kinds a)R dest F Q H(r:option(result a))b : halt_view r<>None -> charge F r=Some b -> r<>Some TimeOut ->
exists e,charge(Yaz8 W R dest F Q H)r=Some e /\ (ofw(k_loc W+YaOZ W dest)-R+b<=e)%Z.
Proof.
intros view EF T. unfold Yaz8. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as[[]|];try congruence;try(contradiction view;reflexivity);
cbn[charge p_halt]in EF|-*;rewrite EF;reflexivity.
Qed.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Variables(W:kinds a) (R:Z).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H;cbn[app]in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _(append _)_ |- _ => progress ci_norm_in H
| H : code_installed _(_ ++ _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H;destruct H as[H1 H2]
| H : code_installed _(_ :: _)_ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn[code_installed is_Label]in H;rewrite ?not_is_Label_compile_jump in H;cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as[H1 H2]end
| H : code_installed _[]_ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context[code_installed] => destruct H
| context[asm_fetch_aux] => destruct H
| context[loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn[labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert]in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as(Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel;lab_cbn;stk_fields;
repeat(match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev;cbn[fst snd]in *.

Ltac fl_norm H := cbn[flatten FST SND fst snd]in H;rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20(repeat(progress(rewrite ?LENGTH_FILTER_app;cbn[List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump));lia).

Ltac ci_at :=
cbn[pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by(cbn;lia);exact H end
end.

 
Lemma Yj2E s t1 dest regs0 prog0 :
state_rel s t1 -> (forall r,dest = inr r -> FLOOKUP regs0 r = FLOOKUP(regs s)r) ->
find_code dest regs0(code s) = SOME prog0 ->
asm_fetch_aux(pc t1) (labSem.code t1) = SOME(compile_jump dest) ->
exists loc pc0,lookup loc(code s) = SOME prog0 /\ loc_to_pc loc 0(labSem.code t1) = SOME pc0 /\
paid(YoC W)t1(upd_pc pc0(labSem.dec_clock t1)) (YaOZ W dest).
Proof.
intros Hs Hreg Hf Hfe. destruct dest as[d|r];cbn[find_code compile_jump]in Hf,Hfe.
- destruct(sr_code _ _ _ _ Hs Hf)as(_ & pc0 & _ & Hl).
exists d,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YbLJ(YoC W)t1 _ _(YbQR t1 d 0 _ _ _ pc0 Hfe Hl)eq_refl).
- rewrite(Hreg r eq_refl)in Hf.
destruct(FLOOKUP(regs s)r)as[[w|loc k]|]eqn:Er;try discriminate.
destruct(k =? 0)eqn:Ek; [|discriminate]. apply N.eqb_eq in Ek;subst k.
destruct(sr_code _ _ _ _ Hs Hf)as(_ & pc0 & _ & Hl).
exists loc,pc0. split; [exact Hf|]. split; [exact Hl|].
exact(YbLJ(YoC W)t1 _ _(YdaO t1 r _ _ loc 0 pc0 Hfe(sr_regs _ _ _ _ Hs Er)Hl)eq_refl).
Qed.
 
Lemma Yfkn cost res s' t1 t1' t2 V X(L L' : list(line a))n cs bs n' cs' bs' :
bad_fun_return res = false -> paid cost t1 t1' V ->
len_reg t1' = len_reg t1 -> ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 ->
ptr2_reg t1' = ptr2_reg t1 -> link_reg t1' = link_reg t1 -> isPREFIX(labSem.code t1) (labSem.code t1') ->
wpost cost res s' t1' t2 X L' n' cs' bs' -> wpost cost res s' t1 t2(V+X)L n cs bs.
Proof.
intros Hb Hstep E1 E2 E3 E4 E5 Hpre Hp. destruct res as[x|]; [|discriminate Hb].
assert(Hv : forall nn cc bb,result_view x nn cc bb = result_view x n' cs' bs')
by(destruct x;try discriminate Hb;reflexivity).
unfold wpost in *. destruct(halt_view(SOME x))as[res|].
- destruct Hp as[Hh Hffi]. split; [exact(YcSi _ _ _ _ _ _ _ Hstep Hh)|exact Hffi].
- cbn[OPTION_MAP]in *. rewrite Hv. destruct Hp as(P & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
post_split;try congruence;try exact Hm.
+ exact(paid_trans _ _ _ _ _ _ Hstep P).
+ exact(isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.

 
Theorem YlLn ret_handler lr l1 l2 dest handler F Q HK s :
(handler=None <-> HK=None) ->
(forall p,find_code dest(regs s \\ lr) (code s) = Some p -> clock s<>0 ->
wcredited(YoC W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p u,find_code dest(regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Result(Loc l1 l2)),u) -> wcredited(YoC W)R Q(ret_handler,u)) ->
(forall h k1 k2 K,handler = Some(h,(k1,k2)) -> HK=Some K ->
forall p u,find_code dest(regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s)) = (Some(Exception(Loc k1 k2)),u) -> wcredited(YoC W)R K(h,u)) ->
wcredited(YoC W)R(Yaz8 W R dest F Q HK) (Call(Some(ret_handler,(lr,(l1,l2))))dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev;cbn[fst snd]in *.
rewrite evaluate_eqn in He. cbn[evaluate_body]in He.
destruct(find_code dest(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as <- <-;congruence].
pose proof(sr_clock _ _ Hs)as Hc.
cbn[call_args]in Hca. apply Bool.andb_true_iff in Hca as[Hca Hcah].
apply Bool.andb_true_iff in Hca as[Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn[fst flatten]in Hci |- *.
destruct(flatten false ret_handler n l cs bs)as[xs[nr1 m1]]eqn:F1.
assert(Hci_pre : True -> code_installed(pc t1)
([LabAsm(labLang.LocValue(link_reg t1) (Lab l1 l2)) (n2w 0) []0;compile_jump dest;Label l1 l2 0]
++ append xs) (labSem.code t1)).
{ intros _. destruct handler as[[p2[k1 k2]]|].
- destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]. cbn[FST fst]in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as[Hci _].
exact Hci.
- cbn[FST fst]in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof(Hci_pre Logic.I)as Hcp. cbn[app]in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct(clock s =? 0)eqn:Ec0.
{ injection He as <- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set(s' := set_var(link_reg t1) (Loc l1 l2)s).
set(ta := inc_pc(upd_reg(link_reg t1) (Loc l1 l2)t1)).
assert(Hsa : state_rel s' ta)by(apply(state_rel_with_pc(pc t1 + 1)),set_var_upd_reg,Hs).
assert(Ef' : find_code dest(regs s') (code s') = SOME prog0).
{ destruct dest as[d|rr]; [exact Ef|]. cbn[find_code]in Ef |- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct(decide(link_reg t1 = rr))as[E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn[regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct(decide(link_reg t1 = rr)); [contradiction|exact Ef]. }
match goal with Hl : loc_to_pc l1 l2(labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
destruct(Yj2E s' ta dest(regs s')prog0 Hsa(fun _ _ => eq_refl)Ef'
ltac:(subst ta;cbn[pc inc_pc set_pc upd_reg labSem.set_regs labSem.code];eassumption))
as(loc & pc0 & El & Hl0 & Hstep).
assert(Hl0t : loc_to_pc loc 0(labSem.code t1) = SOME pc0)by exact Hl0.
set(t1' := upd_pc pc0(labSem.dec_clock ta)).
set(V := k_loc W+YaOZ W dest).
assert(Hpre_sim : paid(YoC W)t1 t1' V).
{ apply(paid_trans _ _ ta); [|exact Hstep].
apply(paid_step(YoC W)t1(inr(labLang.LocValue(link_reg t1) (Lab l1 l2))));
[eapply YdZl;eassumption|subst ta;cbn;lia]. }
assert(Hs1' : state_rel(dec_clock s')t1')by(apply state_rel_with_pc,state_rel_dec_clock,Hsa).
destruct(sr_code _ _ _ _ Hsa El)as(Hca0 & pc0' & Hcp0 & Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as <-.
destruct(evaluate(prog0,dec_clock s'))as[res sP]eqn:Ep.
assert(total:forall z,spent s z=(1+spent(dec_clock s')sP+spent sP z)%Z)by(intros z;apply Yg89; [exact Ec0|reflexivity]).
assert(HPa : res <> SOME Error -> res <> SOME TimeOut -> exists b ck t2,charge F res=Some b /\ (Z.of_N ck<=b+R*spent(dec_clock s')sP)%Z /\ wpost(YoC W)res sP t1' t2 ck
(append(FST(flatten true prog0 loc(stack_alloc.next_lab prog0 2) [] [])))loc[] []).
{ intros Hre Hrt. specialize(callee _ eq_refl Ec0). fold s' in callee.
exact(callee true res sP loc(stack_alloc.next_lab prog0 2) [] []t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta;exact Hca0)ltac:(subst t1' ta;exact Hcp0)
ltac:(subst t1' ta;cbn;rewrite Hl0t;reflexivity)). }
assert(T : len_reg t1' = len_reg t1 /\ ptr_reg t1' = ptr_reg t1 /\ len2_reg t1' = len2_reg t1 /\
ptr2_reg t1' = ptr2_reg t1 /\ link_reg t1' = link_reg t1 /\ labSem.code t1' = labSem.code t1)
by(subst t1' ta;repeat split).
destruct T as(T1 & T2 & T3 & T4 & T5 & T6).
 
assert(Hhd : forall p2 k1 k2 ys nr2 m2,handler = SOME(p2, (k1,k2)) ->
flatten false p2 n m1 cs bs = (ys, (nr2,m2)) ->
asm_fetch_aux(pc t1 + 1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs))) (labSem.code t1) =
SOME(LabAsm(Jump(Lab n m2)) (n2w 0) []0) /\
loc_to_pc k1 k2(labSem.code t1) =
SOME(pc t1 + 1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs)) + 1) /\
code_installed(pc t1 + 1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs)) + 1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2(labSem.code t1) =
SOME(pc t1 + 1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs)) + 1 +
LENGTH(FILTER(negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 -> F2. clear -HciAll F2. rewrite F2 in HciAll. cbn[FST fst]in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite <- ?app_assoc in HciAll. cbn[app]in HciAll.
ci_split. repeat split;assumption. }
change(evaluate(prog0,dec_clock(set_var(link_reg t1) (Loc l1 l2)s)))with(evaluate(prog0,dec_clock s'))in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as[x|]; [|injection He as <- <-;congruence].
destruct x as[w|w|k|k|w| |f|].
-  
destruct(negb(bool_decide(w = Loc l1 l2)))eqn:Ew; [injection He as <- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP & ckP & tP & chargeP & bp & HpP). cbn[charge]in chargeP.
cbn[wpost halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hll HpreP))as HllP.
destruct(HwP _ HllP)as[HpcP HsP].
pose proof(paid_trans _ _ _ _ _ _ Hpre_sim HevP)as HsimP.
specialize(normal _ _ eq_refl Ec0 Ep).
destruct(normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcar)
ltac:(cbn[fst];rewrite F1;cbn[FST fst];rewrite <- HpcP;
exact(code_installed_isPREFIX _ _ _ _(conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bR & ckR & tR & chargeR & boundR & HpR).
cbn[fst]in HpR. rewrite F1 in HpR. cbn[FST fst]in HpR.
cbn[snd]in boundR. rewrite total.
destruct handler as[[p2[k1 k2]]|].
+ destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
destruct(YhTS W R dest F Q K r bP bR chargeP chargeR)as(e & chargeE & big).
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj & Hlk & Hcy & Hlm).
cbn[FST fst]. rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn[app].
set(TAIL := LabAsm(Jump(Lab n m2)) (n2w 0) []0 :: Label k1 k2 0 :: append ys ++ [Label n m2 0]).
destruct r as[r'|].
* exists e, ((V + ckP) + ckR),tR. split; [exact chargeE|]. split; [cbn[YbSO]in *;unfold ofw in *;fold V in big;lia|].
apply(Ycef _ _ _ t1 tP _(V + ckP)_ _(append xs ++ TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- apply(Ydfv _ _ _ _ _ _(append xs)); [discriminate|exact HpR].
-- rewrite <- HpcP. subst TAIL. len_tac.
* pose proof HpR as HpR'. cbn[wpost halt_view OPTION_MAP]in HpR'.
destruct HpR' as(_ & _ & _ & _ & _ & _ & HpreR & HpcR & HsR).
pose proof(isPREFIX_trans' _ _ _ HpreP HpreR)as Hpre1R.
pose proof(afa_isPREFIX _ _ _ _(conj Hj Hpre1R))as Hj'.
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlm Hpre1R))as Hlm'.
exists e, ((V + ckP) + (ckR + (k_jump W + 0))),
(upd_pc(pc t1 + 1 + 1 + LENGTH(FILTER(negb ∘ is_Label) (append xs)) + 1 +
LENGTH(FILTER(negb ∘ is_Label) (append ys)))tR). split; [exact chargeE|]. split; [cbn[YbSO]in *;unfold ofw in *;fold V in big;lia|].
apply(Ycef _ _ _ t1 tP _(V + ckP)_ _(append xs ++ TAIL)_ _ _ HsimP);try congruence;try exact HpreP.
-- eapply(Yfko _ _ _ _ _ _ _ _ _(append xs)TAIL(append xs ++ TAIL)); [exact HpR| |].
++ eapply(YaSN _ _ _ _ _(k_jump W)_ _[]TAIL).
** apply(paid_step(YoC W)tR(inr(Jump(Lab n m2)))); [|cbn;lia]. eapply YbQR; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
** apply Ydfw,state_rel_with_pc,HsR.
** rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++ rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite <- HpcP. len_tac.
+ destruct HK as[K|]; [discriminate(proj1 same eq_refl)|].
destruct(YhTR W R dest F Q r bP bR chargeP chargeR)as(e & chargeE & big).
exists e, ((V + ckP) + ckR),tR. split; [exact chargeE|]. split; [cbn[YbSO]in *;unfold ofw in *;fold V in big;lia|]. cbn[FST fst]. rewrite ?append_Append, ?append_List. cbn[app].
apply(Ycef _ _ _ t1 tP _(V + ckP)_ _(append xs)_ _ _ HsimP HpR);try congruence;try exact HpreP.
* rewrite <- HpcP. len_tac.
-  
destruct handler as[[p2[k1 k2]]|].
+ destruct(negb(bool_decide(w = Loc k1 k2)))eqn:Ew; [injection He as <- <-;congruence|].
apply Bool.negb_false_iff,bool_decide_spec in Ew. subst w.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP & ckP & tP & chargeP & bp & HpP). cbn[charge]in chargeP.
cbn[wpost halt_view OPTION_MAP result_view]in HpP.
destruct HpP as(HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct(flatten false p2 n m1 cs bs)as[ys[nr2 m2]]eqn:F2.
destruct(Hhd p2 k1 k2 ys nr2 m2 eq_refl F2)as(Hj & Hlk & Hcy & Hlm).
pose proof(loc_to_pc_isPREFIX _ _ _ _ _(conj Hlk HpreP))as HlkP.
destruct(HwP _ HlkP)as[HpcP HsP].
pose proof(paid_trans _ _ _ _ _ _ Hpre_sim HevP)as HsimP.
cbn[call_args]in Hcah.
destruct HK as[K|]; [|discriminate(proj2 same eq_refl)].
specialize(exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct(exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn[fst];rewrite P1,P2,P3,P4,P5;exact Hcah)
ltac:(cbn[fst];rewrite F2;cbn[FST fst];rewrite <- HpcP;
exact(code_installed_isPREFIX _ _ _ _(conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _(conj Hev HpreP)))as(bH & ckH & tH & chargeH & boundH & HpH).
cbn[fst]in HpH. rewrite F2 in HpH. cbn[FST fst]in HpH.
cbn[snd]in boundH. rewrite total.
destruct(YhTQ W R dest F Q K r bP bH chargeP chargeH)as(e & chargeE & big).
exists e, ((V + ckP) + ckH),tH. split; [exact chargeE|]. split; [cbn[YbSO]in *;unfold ofw in *;fold V in big;lia|]. cbn[FST fst].
rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn[app].
apply(Ycef _ _ _ t1 tP _(V + ckP)_ _(append ys)_ _ _ HsimP HpH);try congruence;try exact HpreP.
* rewrite <- HpcP. len_tac.
+ injection He as <- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP & ckP & tP & chargeP & bp & HpP).
destruct HK as[K|]; [discriminate(proj1 same eq_refl)|]. destruct(YhTP W R dest F Q w bP chargeP)as(e & chargeE & big).
pose proof(Yfkn(YoC W) (Some(Exception w))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest None)n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in *;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as <- <-;congruence.
- injection He as <- <-;congruence.
- injection He as <- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP & ckP & tP & chargeP & bp & HpP).
destruct(Yfzq W R dest F Q HK(Some(stackSem.Halt w))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e & chargeE & big).
pose proof(Yfkn(YoC W) (Some(stackSem.Halt w))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in *;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as <- <-;congruence.
- injection He as <- <-.
destruct(HPa ltac:(discriminate)ltac:(discriminate))as(bP & ckP & tP & chargeP & bp & HpP).
destruct(Yfzq W R dest F Q HK(Some(FinalFFI f))bP ltac:(discriminate)chargeP ltac:(discriminate))as(e & chargeE & big).
pose proof(Yfkn(YoC W) (Some(FinalFFI f))sP t1 t1' tP V ckP(append(FST(flatten t(Call(Some(ret_handler, (link_reg t1, (l1,l2))))dest handler)n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6;apply isPREFIX_REFL)HpP)as post.
exists e,(V+ckP),tP. split; [exact chargeE|]. split; [rewrite total;unfold spent,ofw in *;fold V in big;lia|].
cbn[fst flatten]in post. rewrite F1 in post. exact post.
- injection He as <- <-;congruence.
Qed.

 
Theorem YlLj q lr l1 l2 dest h F Q HK s :
(forall p,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
wcredited(YoC W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) -> wcredited(YoC W)R Q(q,u)) ->
match h,HK with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) -> wcredited(YoC W)R K(k,u)
| _,_=>False end ->
wcredited(YoC W)R(Yaz8 W R dest F Q HK) (Call(Some(q,(lr,(l1,l2))))dest h,s).
Proof.
intros callee normal exceptional. apply YlLn.
- destruct h as[(k & k1 & k2)|],HK as[K|];try contradiction exceptional;split;congruence.
- exact callee.
- intros p u E C0 V. exact(normal p _ u E C0 V).
- intros k k1 k2 K -> -> p u E C0 V. exact(exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End QdFh.

Module QdFi.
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
Import ZArith.
Import QaCW QaDc QaMA QaNe QaOp QaOq.
Import Qa87 Qbd7 QcBl QbgJ Qbr3.
Import QcBj QdFc QdFd QdFe QdFf QdFg QdFh.

Section WeightedState.
Context {a : N} {c ffi_t : Type}.
Implicit Types(s : stackSem.state a c ffi_t).
Variables(W:kinds a) (R:Z) (T:table).

 
Lemma Yd4W p s r u : evaluate(p,s)=(r,u) -> YaEV W R T s -> YaEV W R T u.
Proof.
intros E[C O]. destruct(evaluate_code_bitmaps p s r u E)as(k & Eo & Ec & _).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab & M & L)]; [exact(C n q L)|].
apply in_map_iff in M as(x & <- & M);apply In_GENLIST_iff in M as(i & bound & ->).
cbn in L;rewrite O in L;discriminate.
- intro i;rewrite Eo;unfold shift_seq;apply O.
Qed.
 
Lemma YhsF s i p F : YaEV W R T s -> lookup i(code s)=Some p -> whole T i=Some F ->
exists C,wcost W R T p=Some C /\ ple C F.
Proof.
intros[K _]L found. destruct(K i p L)as[(C & P & E & W1 & le & _)_].
rewrite found in W1;injection W1 as <-. exists C;auto.
Qed.
Lemma YlJc s i p F : YaEV W R T s -> lookup i(code s)=Some p -> any T=Some F ->
exists C,wcost W R T p=Some C /\ ple C F.
Proof.
intros[K _]L found. destruct(K i p L)as[(C & P & E & W1 & le & up)_].
exists C;split;[exact E|exact(ple_trans _ _ _ le(up F found))].
Qed.
Lemma YlSp s i x y F : YaEV W R T s -> lookup i(code s)=Some(Seq x y) -> raw T i=Some F ->
exists C,wcost W R T y=Some C /\ ple C F.
Proof. intros[K _]L found. exact(proj2(K i _ L)x y F eq_refl found). Qed.
Lemma YhsE s(regs:fmap N(word_loc a)) (dest:(N+N)%type)p F : YaEV W R T s ->
find_code dest regs(code s)=Some p -> target T dest=Some F -> exists C,wcost W R T p=Some C /\ ple C F.
Proof.
intros K. destruct dest as[i|reg];cbn[find_code target]; [apply YhsF;exact K|].
destruct(FLOOKUP regs reg)as[[|loc k]|];try discriminate.
destruct(k=?0); [apply YlJc;exact K|discriminate].
Qed.
End WeightedState.

Section WeightedInduction.
Context {a : N} {c ffi_t : Type}.
Implicit Types(s : stackSem.state a c ffi_t).
Variables(W:kinds a) (R:Z) (T:table).
Hypothesis pos : (0<=R)%Z.

Definition compound(p:prog a) : bool := match p with
| Seq _ _ | If _ _ _ _ _ | Loop _ | Call _ _ _ | RawCall _ | JumpLower _ _ _=>true | _=>false end.

Hypothesis leaf : forall p s P,compound p=false -> wcost W R T p=Some P -> wcredited(YoC W)R P(p,s).
Hypothesis seq : forall c1 c2 P Q s,wcredited(YoC W)R P(c1,s) ->
(forall u,evaluate(c1,s)=(None,u) -> wcredited(YoC W)R Q(c2,u)) -> wcredited(YoC W)R(pthen P Q) (Seq c1 c2,s).
Hypothesis cond : forall cmp r1 ri c1 c2 P Q s,wcredited(YoC W)R P(c1,s) -> wcredited(YoC W)R Q(c2,s) ->
wcredited(YoC W)R(YbsB W c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop : forall c1 B P s,Yb3e W R B=Some P -> wcredited(YoC W)R B(c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 -> wcredited(YoC W)R P(Loop c1,dec_clock u)) ->
wcredited(YoC W)R P(Loop c1,s).
Hypothesis tail : forall dest F s,
(forall p,find_code dest(regs s) (code s)=Some p -> clock s<>0 -> wcredited(YoC W)R F(p,dec_clock s)) ->
wcredited(YoC W)R(Ybem R(YaOZ W dest)F) (Call None dest None,s).
Hypothesis rawc : forall dest F s,
(forall x y,lookup dest(code s)=Some(Seq x y) -> clock s<>0 -> wcredited(YoC W)R F(y,dec_clock s)) ->
wcredited(YoC W)R(Ybem R(k_jump W)F) (RawCall dest,s).
Hypothesis lower : forall r1 r2 dest F s,
(forall p,lookup dest(code s)=Some p -> clock s<>0 -> wcredited(YoC W)R F(p,dec_clock s)) ->
wcredited(YoC W)R(YdFs W R F) (JumpLower r1 r2 dest,s).
Hypothesis call : forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
wcredited(YoC W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))) ->
(forall p res u,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) -> wcredited(YoC W)R Q(q,u)) ->
match h,H with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) -> wcredited(YoC W)R K(k,u)
| _,_=>False end ->
wcredited(YoC W)R(Yaz8 W R dest F Q H) (Call(Some(q,(lr,(l1,l2))))dest h,s).

Theorem YlLi : forall(x:prog a*stackSem.state a c ffi_t)C,
wcost W R T(fst x)=Some C -> YaEV W R T(snd x) -> wcredited(YoC W)R C x.
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros C E K;cbn[fst snd]in *.
assert(short : forall(q:prog a) (u:stackSem.state a c ffi_t)D,clock u <= clock s -> (psize q < psize p)%nat ->
wcost W R T q=Some D -> YaEV W R T u -> wcredited(YoC W)R D(q,u)).
{ intros q u D le S. apply(IH(q,u)). destruct(N.eq_dec(clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert(early : forall(q:prog a) (u:stackSem.state a c ffi_t)D F,clock u < clock s ->
wcost W R T q=Some D -> ple D F -> YaEV W R T u -> wcredited(YoC W)R F(q,u)).
{ intros q u D F lt D' le U. apply(YhoL(YoC W)R D F); [exact le|]. apply(IH(q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p;try(apply leaf; [reflexivity|exact E]).
all: cbn[wcost]in E.
- match type of E with context[target T ?d]=>set(dest:=d)in * end.
destruct o as[[q[lr[l1 l2]]]|].
+ apply bind_some in E as(F & EF & E). apply bind_some in E as(Q & EQ & E).
assert(after_call : forall(p:prog a)res(u:stackSem.state a c ffi_t) (q':prog a)D,wcost W R T q'=Some D -> clock s<>0 ->
evaluate(p,dec_clock(set_var lr(Loc l1 l2)s))=(res,u) -> wcredited(YoC W)R D(q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply Yd4W;[exact Ev|exact K]].
pose proof(evaluate_clock _ _ _ _ Ev)as le;cbn[set_var set_regs dec_clock set_clock clock]in le;lia. }
assert(body : forall p,find_code dest(regs s \\ lr) (code s)=Some p -> clock s<>0 ->
wcredited(YoC W)R F(p,dec_clock(set_var lr(Loc l1 l2)s))).
{ intros p L nz. destruct(YhsE _ _ _ _ _ _ _ _ K L EF)as(D & ED & le).
eapply early; [cbn[set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as[[h[k1 k2]]|].
* apply bind_some in E as(H & EH & E). injection E as <-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
* injection E as <-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+ destruct o0; [discriminate E|]. apply bind_some in E as(F & EF & E). injection E as <-. apply tail.
intros p L nz. destruct(YhsE _ _ _ _ _ _ _ _ K L EF)as(D & ED & le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(P & EP & E). apply bind_some in E as(Q & EQ & E). injection E as <-. apply seq.
+ eapply short; [lia|cbn;lia|exact EP|exact K].
+ intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply Yd4W;eassumption].
- apply bind_some in E as(P & EP & E). apply bind_some in E as(Q & EQ & E). injection E as <-. apply cond;
eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as(B & EB & E). apply(loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof(evaluate_clock _ _ _ _ Ev);cbn[dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change(YaEV W R T u);eapply Yd4W;eassumption.
- apply bind_some in E as(F & EF & E). injection E as <-. apply lower.
intros p L nz. destruct(YhsF _ _ _ _ _ _ _ K L EF)as(D & ED & le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as(F & EF & E). injection E as <-. apply rawc.
intros x y L nz. destruct(YlSp _ _ _ _ _ _ _ _ K L EF)as(D & ED & le).
eapply early;[cbn[dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End WeightedInduction.

 
Theorem YlLh {a c ffi_t} (W:kinds a)R T : (0<=R)%Z -> forall(x:prog a*stackSem.state a c ffi_t)C,
wcost W R T(fst x)=Some C -> YaEV W R T(snd x) -> wcredited(YoC W)R C x.
Proof.
intro pos. apply YlLi.
- intros p s P N E. apply(YlLl W R T); [exact pos| |exact E].
destruct p;try reflexivity;try discriminate N;discriminate E.
- intros;apply YlLo;assumption.
- intros;apply YlLk;assumption.
- intros c1 B P s;apply YlLm.
- intros;apply weigh_Call_none;assumption.
- intros;apply weigh_RawCall;assumption.
- intros;apply weigh_JumpLower;assumption.
- intros;apply YlLj;assumption.
Qed.
End QdFi.

Module Qcv7.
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
Import QaCW QaDc Qa87 Qbd7 QbgJ Qbr3 QbVU QcSy Qck1 QdFi.
Import ZArith FMapPositive.
Open Scope N_scope.

 
Definition YcdK(R:N) (d:table_data) (start B:N) : bool :=
let top := (Z.of_N B+Z.of_N R)%Z in
match whole(Yah7 d)start with
| None=>false
| Some P=>(match p_halt P with None=>true | Some h=>(h<=?top)%Z end &&
match p_return P with None=>true | Some b=>
List.forallb(fun x:row=>match p_halt(snd(fst x))with
None=>true | Some h=>(b+h<=?top)%Z end) (rows d)end)%bool end.

Section WeightedEntry.
Context {a : N} {c ffi_t : Type} (W:kinds a).
Implicit Types(s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Variable(R:N) (d:table_data).
Lemma wsound p s C : YaEV W(Z.of_N R) (Yah7 d)s ->
wcost W(Z.of_N R) (Yah7 d)p=Some C -> wcredited(YoC W) (Z.of_N R)C(p,s).
Proof. intros K E. exact(YlLh W(Z.of_N R) (Yah7 d) (N2Z.is_nonneg R) (p,s)C E K). Qed.

Lemma YhoV i p s : YaEV W(Z.of_N R) (Yah7 d)s -> lookup i(code s)=Some p ->
exists P,whole(Yah7 d)i=Some P /\ wcredited(YoC W) (Z.of_N R)P(p,dec_clock s) /\
wcredited(YoC W) (Z.of_N R)P(p,s).
Proof.
intros H L. destruct(proj1 H _ _ L)as[(C & P & E & V & le & _)_]. exists P. split;[exact V|].
split; (eapply YhoL;[exact le|]);apply wsound; [exact H|exact E|exact H|exact E].
Qed.

Theorem YlLJ B start s1 r s2 t1 out :
YaEV W(Z.of_N R) (Yah7 d)s1 -> YcdK R d start B=true ->
evaluate(Call None(inl start)None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc start 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state a c ffi_t,subspt(code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ YHc(YoC W) (labSem.set_clock ticks t1) <= R*(clock s1-clock s2)+B.
Proof.
intros table side He Hs Hpc finish. assert(Hr:r<>Some Error)by(intros ->;destruct finish as[F|(n & F & _)];discriminate).
pose proof He as He0.
rewrite evaluate_eqn in He. cbn[evaluate_body find_code]in He.
destruct(lookup start(code s1))as[prog|]eqn:El; [|injection He as <- <-;congruence].
replace(negb(bool_decide(@NONE(stackLang.prog a * (N * N)) = NONE)))with false in He
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
pose proof(sr_clock _ _ Hs)as Hc.
destruct(clock s1 =? 0)eqn:Ec0.
{ injection He as <- <-;destruct finish as[F|(n & F & _)];discriminate. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog,dec_clock s1))as[res' s']eqn:Ep.
destruct(bad_fun_return res')eqn:Eb;injection He as <- <-; [congruence|].
destruct(sr_code _ _ _ _ Hs El)as(Hca & pc0 & Hci & Hl0). rewrite Hpc in Hl0. injection Hl0 as <-.
set(t1' := labSem.set_clock(labSem.clock t1 - 1)t1).
assert(Hs1 : state_rel(dec_clock s1)t1')by exact(state_rel_dec_clock _ _ Hs).
assert(Hev1 : EVERY(fun k => IS_SOME(loc_to_pc start k(labSem.code t1'))) ([] ++ [] ++ [0]))
by(cbn[EVERY app];change(labSem.code t1')with(labSem.code t1);rewrite Hpc;reflexivity).
assert(Hto : res'<>Some TimeOut)by(intros ->;destruct finish as[F|(n & F & _)];discriminate).
destruct(YhoV _ _ _ table El)as(P & HP & price & _).
destruct(price true res' s' start(stack_alloc.next_lab prog 2) [] []t1' Ep Hr Hto Hs1 Hca Hci Hev1)
as(b & X & t2 & Ch & bound & Hp). cbn[fst snd]in bound,Hp.
unfold YcdK in side. rewrite HP in side. apply Bool.andb_true_iff in side as[halt_ok return_ok].
assert(Ht1' : forall K,labSem.set_clock(labSem.clock t1' + K)t1' = labSem.set_clock(labSem.clock t1 - 1 + K)t1)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Ep)as C. change(clock s'<=clock s1-1)in C.
unfold spent in bound. change(clock(dec_clock s1))with(clock s1-1)in bound.
destruct finish as[halt|(n & -> & -> & Hh)].
{ unfold wpost in Hp;rewrite halt in Hp. destruct Hp as[(ck & exec & weigh)trace].
exists(labSem.clock t1-1+ck),t2. rewrite <-Ht1'. split; [exact exec|]. split; [exact trace|].
assert(top : (b<=Z.of_N B+Z.of_N R)%Z).
{ destruct res' as[[]|];cbn[halt_view]in halt;try discriminate halt;cbn[charge]in Ch;
rewrite Ch in halt_ok;apply Z.leb_le;exact halt_ok. }
clear - bound weigh top C Ec0. nia. }
destruct Hp as(Hev & _ & _ & _ & _ & _ & Hpre & HA & HB).
destruct(evaluate_mono _ _ _ _ He0)as[_ Hsub].
assert(Hck : clock(set_clock(clock s' + 1)s') <> 0)by(cbn;lia).
destruct(Hh(set_clock(clock s' + 1)s') (conj Hsub Hck))as(tt & Ett & Hfft & Ctt).
rewrite evaluate_eqn in Ett. cbn[evaluate_body find_code]in Ett.
cbn[code set_clock]in Ett.
destruct(lookup n(code s'))as[prog'|]eqn:El'; [|discriminate Ett].
replace(negb(bool_decide(@NONE(stackLang.prog a * (N * N)) = NONE)))with false in Ett
by(symmetry;apply Bool.negb_false_iff,bool_decide_spec;reflexivity).
cbn[clock set_clock]in Ett.
replace(clock s' + 1 =? 0)with false in Ett by(symmetry;apply N.eqb_neq;lia).
rewrite fix_clock_evaluate in Ett.
change(dec_clock(set_clock(clock s' + 1)s'))with(set_clock(clock s' + 1 - 1)s')in Ett.
replace(clock s' + 1 - 1)with(clock s')in Ett by lia. rewrite sset_clock_same in Ett.
destruct(evaluate(prog',s'))as[r'' s'']eqn:Ep'.
destruct(bad_fun_return r'')eqn:Eb'; [discriminate Ett|]. injection Ett as -> ->.
assert(Hsome : IS_SOME(lookup n(code s')))by(rewrite El';reflexivity).
pose proof(HA n Hsome)as Hsome2.
destruct(loc_to_pc n 0(labSem.code t2))as[w2|]eqn:Ew2; [|discriminate Hsome2].
destruct(HB w2 eq_refl)as[-> Hs2].
destruct(sr_code _ _ _ _ Hs2 El')as(Hca' & pc0' & Hci' & Hl0'). rewrite Ew2 in Hl0'. injection Hl0' as <-.
assert(Hne0 : SOME(Halt(Word(n2w 0 : word a))) <> SOME Error)by discriminate.
assert(Hev2 : EVERY(fun k => IS_SOME(loc_to_pc n k(labSem.code t2))) ([] ++ [] ++ [0]))
by(cbn[EVERY app];rewrite Ew2;reflexivity).
assert(tab' : YaEV W(Z.of_N R) (Yah7 d)s')by(eapply Yd4W;[exact Ep|exact table]).
destruct(YhoV _ _ _ tab' El')as(Q & HQ & _ & price').
destruct(price' true _ tt n(stack_alloc.next_lab prog' 2) [] []t2 Ep' Hne0 ltac:(discriminate)Hs2 Hca' Hci' Hev2)
as(h & Y & t3 & Dh & bound' & Hp'). cbn[fst snd]in bound',Hp'. cbn[charge]in Ch,Dh.
rewrite Ch in return_ok. destruct(YlLU _ _ _ HQ)as[G M].
pose proof(proj1(List.forallb_forall _ _)return_ok _ M)as top. cbn[fst snd]in top.
rewrite Dh in top. apply Z.leb_le in top. unfold spent in bound'.
change(clock tt=clock s'+1-1)in Ctt.
assert(same:clock tt=clock s')by lia. rewrite same,Z.sub_diag,Z.mul_0_r,Z.add_0_r in bound'.
cbn[wpost halt_view halt_word_view]in Hp'. destruct Hp' as[stop Hf'].
destruct(YcSi _ _ _ _ _ _ _ Hev stop)as(ck & exec & weigh).
replace(bool_decide((n2w 0:word a)=n2w 0))with true in exec by(symmetry;apply bool_decide_spec;reflexivity).
exists(labSem.clock t1-1+ck),t3. rewrite <-Ht1'. split; [exact exec|]. split; [rewrite Hf';exact Hfft|].
clear - bound bound' weigh top C Ec0. nia.
Qed.
 
Theorem YhoU ds B start s1 r s2 t1 out :
YbVO W(Z.of_N R)d ds=true -> YcdK R d start B=true ->
code s1=fromAList ds -> (forall i,FST(SND(compile_oracle s1 i))=[]) ->
evaluate(Call None(inl start)None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc start 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state a c ffi_t,subspt(code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ YHc(YoC W) (labSem.set_clock ticks t1) <= R*(clock s1-clock s2)+B.
Proof.
intros checked side code_ok empty. apply YlLJ; [split; [|exact empty]|exact side].
rewrite code_ok. exact(YhZl _ _ _ _ checked).
Qed.
End WeightedEntry.

 
End Qcv7.

Module QdFj.
Import Base.
Import alist sptree.
Import ZArith.
Import Qa87 Qbd7 QbVU Qbr3 Qck1 Qcv7 Qb4t.

Open Scope Z_scope.

 
Definition guest_wdata : table_data := mk_data[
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

Theorem guest_wtable_checked : YbVO Ybsc(Z.of_N 1888)guest_wdata StackNames.renamed=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem guest_wentry_checked : YcdK 1888 guest_wdata 0 0=true.
Proof. vm_compute;reflexivity. Qed.
End QdFj.

Module QdFk.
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


Import QbVU QbgJ Qbr3 Qb4t Qck1 Qcv7 QdFj.
Import ZArith.
Open Scope N_scope.
Local Opaque StackNames.renamed.

 
Definition weighted_entry_rate(c F:Type) (cost:work 64->N) (R B:N) : Prop :=
forall(s1:stackSem.state 64 c F)r s2 t1 out,
code s1=fromAList StackNames.renamed ->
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
YbVO W(Z.of_N R)d StackNames.renamed=true -> YcdK R d 0 B=true ->
weighted_entry_rate c F(YoC W)R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact(YhoU W R d StackNames.renamed B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.

 
Theorem guest_weighted_entry_tight {c F} : weighted_entry_rate c F(YoC Ybsc)1888 0.
Proof. exact(guest_weighted_entry_table Ybsc 1888 guest_wdata 0 guest_wtable_checked guest_wentry_checked). Qed.

Theorem stack_to_lab_at_weight {c F} cost R B(s:stackSem.state 64 c F) (t:labSem.state 64 c F)limit out :
weighted_entry_rate c F cost R B ->
code s=fromAList StackNames.renamed -> (forall i,FST(SND(compile_oracle s i))=[]) ->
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
End QdFk.

Module QcbX.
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

Import QbTQ QbgJ Qbr3 Qb4t Qb4u Qc59 QdFb QdFk.

 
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

Theorem guest_native_rate : native_rate 1888 0.
Proof. exact(weighted_native_rate(YoC Ybsc)1888 0 Yf43 guest_weighted_entry_tight). Qed.

 
Definition weighted_score limit := 23077+(1888*limit+0).
Theorem weighted_run_certificate limit : renamed_run_budget limit ->
Certificate(YT6 baselineSubmission(weighted_score limit)) (finite(weighted_score limit)).
Proof. exact(certificate_at_native_rate 1888 0 limit guest_native_rate). Qed.
End QcbX.

Module Qck2.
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

Import QcbW QcbX.

 
Definition Yd41 n := YeKN Yd5Y 1888 0 n.


Theorem Yguo n : word_inputs n ->
Certificate(YT6 baselineSubmission(Yd41 n)) (finite(Yd41 n)).
Proof. exact(YjSe Yd5Y 1888 0 n word_renamed_runs guest_native_rate). Qed.
End Qck2.

Module Qbuy.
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
exists fuel r u,fuel<=39*SUC cap /\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yam8 input mem fuel target_mem)=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Ycko input mem out events cap M price src)as(q & v & E & O & _).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdE7.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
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
exists k r u,k<=39*SUC cap /\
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
exists k r u,k<=39*SUC cap /\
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

Theorem clock_word_inputs C : covered_clock C -> word_inputs(39*SUC C).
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

Definition clock_quote C := Yd41(39*SUC C).


Theorem clock_certificate C : covered_clock C ->
Certificate(YT6 baselineSubmission(clock_quote C)) (finite(clock_quote C)).
Proof. intro cost. exact(Yguo _(clock_word_inputs C cost)). Qed.
End Qbuy.

Module QdFl.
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
exists fuel r u,fuel<=104*SUC cap /\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yam8 input mem fuel target_mem)=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Ycko input mem out events cap M price src)as(q & v & E & O & _).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdE8.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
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
exists k r u,k<=104*SUC cap /\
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
exists k r u,k<=104*SUC cap /\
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
End QdFl.

Module QcK4.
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



Import QcbW QcbX Qck2 Qbr2 QdFl.

 
Definition covered_clock C : Prop := forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> Yadb input out C.

Theorem clock_word_inputs C : covered_clock C -> word_inputs(104*SUC C).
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

Definition clock_quote C := Yd41(104*SUC C).


Theorem clock_certificate C : covered_clock C ->
Certificate(YT6 baselineSubmission(clock_quote C)) (finite(clock_quote C)).
Proof. intro cost. exact(Yguo _(clock_word_inputs C cost)). Qed.

 
End QcK4.

Module QbgK.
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
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Fixpoint flows(b:Z) (allow:funname->Z) (p:prog 64):Z*Z:=
let own:=Z.of_N(YI p)in
match p with
|Seq x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in
(own+Z.min g(a+h),own+a+c)
|If _ x y=>let planx:=flows b allow x in let g:=fst planx in let a:=snd planx in let plany:=flows b allow y in let h:=fst plany in let c:=snd plany in
(own+Z.min 0(Z.min g h),own+Z.min a c)
|Dec _ _ _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0 g,own+a)
|While _ q=>let g:=own+Z.min 0(fst(flows b allow q)-b)in(g,g)
|Call k f _=>let g:=own+Z.min 0(allow f-b+match k with Some(_,Some(_,(_,h)))=>Z.min 0(fst(flows b allow h))|_=>0 end)in(g,g)
|DecCall _ _ f _ q=>let planq:=flows b allow q in let g:=fst planq in let a:=snd planq in(own+Z.min 0(allow f-b+Z.min 0 g),own+allow f-b+a)
|Tick=>(own-b,own-b)
|_=>(own,own)end.
Definition surplus b allow p:=fst(flows b allow p).
Definition reserve_get(table:fmap funname Z)f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Fixpoint safe b allow(p:prog 64):bool:=match p with
|Tick|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x && safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(YI p)+snd(flows b allow q))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p && (allow f<=?surplus b allow p).

Local Open Scope N_scope.
Import QOO.
Local Opaque evaluate.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;
try solve[exact(YaSI _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as -> _;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Open Scope Z_scope.
 
Definition rates:list Z:=[6;3;2;2;3;2;2;3;2;2;3;2;2;2;2;22;50;22;13;7;4;3;6;7;2;2;5;5;5;3;3;2;4;6;3;11;13;5;5;25;7;3;7;3;3;26;22;22;22;4;4;4;
4;4;17;4;2;2;7;44;5;2;4;13;3;3;8;13;13;13;13;2;6;2;6;5;5;5;5;5;15;7; -1;0;6;27;2;3;27;0;5;2;2;3;14;5;3;5;2; -2;3;2;3;0;
5;14;2;2;5;5;5;5;4;13;2;5; -1; -1;2;7;3;3;5;2;2;5;5;5;5;5;5;8;5;5;5;2;2;3;2;7;5;5;6;7;2;8;3;4;7;8;8;6;7;4;8;4;5;5;5;
5;3;3;5;2;2;2; -3;3;5; -2;1; -2; -2; -2; -5;6;4; -2;1;3;2; -1;2; -3;5;5;3;4;5;4;5; -2; -1;3; -2; -2; -2; -2; -2; -2; -2; -2;2;14;4;4;14;14;
1; -6; -1; -6;5;2;1;5;1;3;5;8;3;0;2;5;4;3;1;2;1; -1; -1; -1; -1;6;6;6;2;2; -2;1;2;2; -1; -4;8; -2; -5;5;5;2;2;5;2; -2;4;5;5;5; -3;
5;2;5;5;5;5;5; -5;6;2;14;4;4;14;14;14;14; -2; -2; -2;5;2;5;5;5;5;10;5;5;8;5;7; -6; -1;5;2;0;4; -1;2;0;6;2;1;8; -2; -2; -2; -2; -2;
-2; -2;8;5; -3; -3;2; -4;2;5;3;0;0;1;1;2;5;2; -1;2; -1;8; -3; -6; -9;5; -12;1; -12;8;2;8;2;1;1;0;4;0;2;4; -1;8;2;2;4;2;5;3;3; -1;8;
0; -1; -4; -4; -4; -1;5;10;8; -1; -1;5; -6;1;5; -2; -2; -2; -2; -2; -1;4; -1;2;2;5;1;1;2; -1;5;4;2;4;5;2;11;4;4;1;4;3;5;8;5;5;5;5;5;5;
5;7;5; -2;2;0;5;0;2;7;11; -1; -1; -5;11;5;11;4;8;1;5;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;6;1;1;3;3;3;
1;1;1;3;1;1;4;3;5;3;5;11;3;3;3;6;1;0;0;1;2;1;2;3;0;3;3;3;1;3;1;5;3;7;3; -1;0;1;3;1;0;3;8;3;1;3;1;3;3;3;3;3;3;3; -3;
2;1;1;2;3;5; -4; -1;5;5;5; -7;2;2;2;8;2;2;2;14;2;6;5; -2;14;3;10;0;5; -3; -3;5;2;2;2;2;1;1;1;1;1;5;5;5;5;2;4;5;6;2;6;2;2;
2;3;2; -2;2;3;7;5;5;4;8;4;5;5;3;5;2;2;5;5;2;3;2;5;7;7;4;5;3;2; -2; -2;5;2;2;2;2;2;2;3;3;3;4;6;2;4;2;2;1;1;2;2;2; -8;2;
-8; -6;3;3;5; -4; -3; -11;4;4;5;5;17;35;7;4;4;2;2;2;0;2;0;6;6;51;8;2; -1;8;2;2;347;5;0;3;2;1;10;3;3;3;3;3;2;3;3;3;3;3; -2;
-4;2;2;1;3;3;3;2; -2; -3; -2;2;1; -4; -2; -3;1; -2;2; -4; -5; -31;10;5;2;4;3;5; -4;1; -6; -2; -3; -4;3;2;2;5; -2; -1; -3; -4; -4; -2; -8; -4; -2;
-2; -3; -3;2; -3;5;9; -2; -3; -2; -2; -4; -2; -9;3;6;3; -9;2; -8; -6; -9; -11; -42; -6; -13; -5;5;5;5;5;5;5;5; -5;5;5;5;0;5;5;3;5;5;3;5;5; -3;
1;5;5;5;2;50; -1;1; -2;4; -5;2;4;0; -6;5;8;8;6;5; -1; -12; -14;5; -3;1; -3;1; -11;5;5;2;2;2;2;2;2;2;2; -14].
Definition guest_allow := reserve_get(FUPDATE_LIST FEMPTY
(List.combine(List.map fst(functions guestAst))rates)).
Definition valid:=safe 5 guest_allow.
Example guest_rate:List.forallb(ok 5 guest_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example main_credit:guest_allow(strlit "main")= -14.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_allow.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt :
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true /\ allow name<=surplus b allow p.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];split;[exact A|apply Z.leb_le,B].
Qed.
Lemma rate_lookup name args p rt : FLOOKUP Yi name=Some(args,(p,rt)) ->
valid p=true /\ guest_allow name<=surplus 5 guest_allow p.
Proof. exact(checked_lookup(functions guestAst)5 guest_allow name args p rt guest_rate). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt :
code s=Yi -> lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true /\ guest_allow name<=surplus 5 guest_allow p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP Yi name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque Yi guest_allow YI evaluate.
End QbgK.

Module QcK5.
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
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Import QbgK.
Local Opaque Yi guest_allow YI evaluate.
Section Simulation.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
let balance:=(Z.of_N k+5*Z.of_N(clock(snd out))-5*Z.of_N(clock st))%Z in
(fst(flows 5 guest_allow p)<=balance)%Z /\
(fst out=None -> (snd(flows 5 guest_allow p)<=balance)%Z).
Definition priced_run(f:@subrun F)p := forall st k,valid p=true -> code st=Yi ->
f p st=Some k -> paid p st k(evaluate(p,st)).
Ltac cash:=
unfold paid in *;cbn[fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in *;
repeat match goal with H:_ /\ _|-_=>destruct H end;
split;[|let D:=fresh in intro D;try discriminate D];
repeat match goal with H:?r=None -> _ |- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;lia.
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run(work_layer YI lower)p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof(YCX q 0 eq_refl st)end;
cbn[work_layer]in W;injection W as <-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
cbn[work_layer]in W.
- destruct(eval st e)as[v|]; [destruct(bool_decide _)|];try(try injection W as <-;cash).
destruct(work_layer YI lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(IHp(set_locals(locals st |+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as <-.
cash.
- destruct(work_layer YI lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in *.
+ injection W as <-;cash.
+ destruct(work_layer YI lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as <-;cash.
- destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as <-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer YI lower q t)eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as <-;cash.
- apply Z.leb_le in V1. unfold Yal in W. destruct(eval st e)as[[[w]|fs|name fs]|];try(try injection W as <-;cash).
destruct(negb(bool_decide _)); [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer YI lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct r as[[]|];try solve[exfalso;apply No;reflexivity];cbn[YmW]in W;
try solve[injection W as <-;cash].
all: destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as <-;cash.
- rename V into V2. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as <-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in *.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;
try solve[injection W as <-;cash].
all: repeat match goal with
| |- context[if ?test then _ else _] => destruct test
| dest : option(varkind * _) |- _ => destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] => destruct(FLOOKUP m v)
end;try match goal with |- context[set_kvar ?vk _ _ _] => destruct vk end;
try solve[injection W as <-;cash].
all: match goal with |- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as <-;cash.
- rename V into V2. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as <-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in *.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as <-;cash].
destruct(andb _ _); [|injection W as <-;cash].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as <-;cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k :
valid p=true -> code s=Yi -> source_work YI p s=Some k ->
paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbV YI d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QcK5.

Module QbPw.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb7Y Qcft Qtt QaH Qay QG Qaj QN Q0M Qcfw QnM.
Open Scope N_scope.
Import ZArith.
Import Qbr2 QjV QmQ QcK4 QbgK QcK5.
Local Opaque guest_allow evaluate.
Lemma YiCb:fst(flows 5 guest_allow entry_call)=(-18)%Z.
Proof. unfold entry_call;cbn[flows fst];rewrite main_credit;reflexivity. Qed.
Definition YbDX(budget:N):=(budget+18)/5.
Theorem YiNH input out budget:
Ybf8 input out budget -> Yadb input out(YbDX budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaQ YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
assert(M:panSem.code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(priced_work_clock entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold paid in Paid;destruct Paid as[P _];rewrite YiCb in P.
cbn[snd clock set_clock]in P;unfold YbDX;lia.
Qed.
End QbPw.

Module Qck3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A Qaz.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qbb.
Import QKh.
Import Qii Qmy Qa9.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.

Import QbX Qb5 Qbn Qcb Qeu Qng QQ0 Qan Qg6 Qb7.

Import QcC QPk QgA.
Lemma Yfn4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
YGb s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds)Ptr Gap BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(YaO s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(Gap hp old fresh Block Tx Group q I b len Seg)as Outside.
unfold YS,Yc5 in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma YfnZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
YGb s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->
(exists hp stop,Yo s hp /\Yo t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group Gap BoLo ArrLo(hp & stop & H & P & Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(Yfn4 s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H Gap BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Yfn4 s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Gap BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qck3.

Module Qbuz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Definition region_key(env:bool):=if env then strlit "te" else strlit "m".
Definition YeYs(env:bool):=if env then transaction_environment else fresh_message.
Definition region_store env(p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=region_key env) && (w2n off<=?192)
|_=>false end.
Definition YgQg env:=binding_before_sites(YuD(region_key env))(region_store env)YsE.
Definition YeYE env:=match YgQg env with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example region_bindings:forall env,YgQg env=Some(DecCall(region_key env)One(Ycla(YeYs env))[](YeYE env)) /\
keeps_local(region_key env)(YeYE env)&&nobind(region_key env)(YeYE env)=true.
Proof. destruct env;split;reflexivity. Qed.
Local Lemma YkCl env p:region_store env p=true ->exists off e,
p=Store(Op asm.Add[Var Local(region_key env);Const off])e /\w2n off<=192.
Proof.
destruct p;try discriminate;unfold region_store;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K & N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto.
Qed.
Theorem Ycjb {F}(rows v:state 64 F)top frame env p:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsE v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->region_store env p=true ->
Yadq YsE v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
destruct(region_bindings env)as(Cut & Keep).
destruct(Ybn1 _ _ _ _ v u p Cut Visit Mark)as(mid & Before & Rest).
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _(YEt _ _ _ _ _ Before)))as At.
destruct(YkCl env p Mark)as(off & value & -> & Small).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as To.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & _ & Look & _).
destruct(ProofBatch0081.QSW.factory_entries(YeYs env))as(Selected & ps & Fn).
assert(Eq:pc=YbdU(YeYs env))by(eapply(Yai mid _ _ _ _ _ _ _ _ C Fn);exact Look);subst pc.
destruct(Yo8 ProofBatch0081.QSW.YduM YiN rows _ _(w2n top)
ProofBatch0081.QSW.factory_floor_check(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)
ltac:(exists top;split;[exact H|lia])To Selected)as(hp & Heap & Old & Limit).
assert(Return:val=ValWord hp).
{ destruct env.
- destruct(new_environment_heap_prefix(set_locals ls(dec_clock mid))last val C Run)as(ptr & P & -> & _);unfold Yo in Heap,P;congruence.
- destruct(Ya6y(set_locals ls(dec_clock mid))last val C Run)as(ptr & P & -> & _);unfold Yo in Heap,P;congruence. }
subst val.
pose proof(YiQ _ _ _ _ _ Keep Tail)as Slot.
assert(A:eval u(Op asm.Add[Var Local(region_key env);Const off])=Some(ValWord(hp+off)%w)).
{ apply Ybc;unfold Ya;rewrite Slot;apply YaS. }
assert(Low:w2n top<=w2n(hp+off)%w).
{ rewrite <-(n2w_w2n off),Yq by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;cbn[ValWord]in E.
destruct(eval u value);[|injection E as _ <-;reflexivity];destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- exact(Ysh u z _ _ _(w2n top)(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ Visit)))A Low E a ltac:(lia)).
Qed.
End Qbuz.

Module QbnR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import Qaac Q56 QtI QOe QZW QaZ Qbz.
Local Lemma lreach_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End QbnR.

Module QaTV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qbuz QbnR Q56.
Definition YbBw(p:prog 64):=match p with
|Store(Var Local k)_ |Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "al_addrs")
|_=>false end.
Definition Yh2c p:=YaPq p || (YbEG p ||
(region_store true p || (region_store false p || YbBw p))).
End QaTV.

Module Qc6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QaTV QbL.
Definition access_cut:=binding_before_sites(YuD(strlit "al_addrs"))YbBw YsE.
Definition access_tail:=match access_cut with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example YbS4:exists args,access_cut=Some(DecCall(strlit "al_addrs")One(strlit "alloc")args access_tail) /\
keeps_local(strlit "al_addrs")access_tail && nobind(strlit "al_addrs")access_tail=true.
Proof. eexists;split;reflexivity. Qed.
Local Example access_observer:forallb(YaE(YuD(strlit "al_addrs"))Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YflC {F}(rows v u:state 64 F)top p:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsE v ->
lreach YsE v p u ->YbBw p=true ->
exists hp,Ya u(strlit "al_addrs")hp /\w2n top<=w2n hp<=w2n Yy.
Proof.
intros M H Cap Path Visit Mark.
destruct YbS4 as(args & Cut & Keep).
destruct(Ybn1 _ _ _ _ v u p Cut Visit Mark)as(mid & Before & Rest).
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _(YEt _ _ _ _ _ Before)))as At.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yo8(YuD(strlit "al_addrs"))YiN rows mid _(w2n top)
access_observer(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)
ltac:(exists top;split;[exact H|lia])At eq_refl)as(hp & Heap & Old & Limit).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)].
{ subst p;discriminate Mark. }
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(size & _ & Arg & ->).
destruct(YdK(set_locals ls(dec_clock mid))last size val C Arg Run)as(ptr & Ptr & _ & _ & -> & _).
change(Yo mid ptr)in Ptr;unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
exists hp;split;[unfold Ya;rewrite(YiQ _ _ _ _ _ Keep Tail);apply YaS|lia].
Qed.
Import Qbdh.
Theorem YiL3 {F}(rows v:state 64 F)top frame rhs:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsE v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
Yadq YsE v(fun st=>holds frame(memory st))(Store(Var Local(strlit "al_addrs"))rhs).
Proof.
intros M H Cap Path Cells u z r Visit E Good Held.
destruct(YflC rows v u top _ M H Cap Path Visit eq_refl)as(hp & Base & Low & High).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
exact(proj2(proj2(YaWZ u z(Var Local(strlit "al_addrs"))rhs hp a r
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ Visit)))
Base ltac:(lia)E))).
Qed.
End Qc6b.

Module QbgL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import Qc6b QaTV QcE5 Q4g QZW QbNV Qbdh Qnf QaU Qbz Qiz.
Local Example tail_after_access:collect_sites YbBw YA2=[].
Proof. reflexivity. Qed.
Local Example address_stores:collect_sites YbBw YsE=[YbeM;Yadv].
Proof. reflexivity. Qed.
Local Lemma Yiax {F}(en u:state 64 F)array(a:word 64):
mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach Y7a en Yadv u ->
exists dst,eval u Y5T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite address_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(Yc7Q en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YBS _ D)as(_ & Limit);pose proof(YP _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(YeF0 _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact A]].
+ exists 0;split;[apply YaS|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ YbBw Tail eq_refl)as InTail.
rewrite tail_after_access in InTail;contradiction.
Qed.
Theorem Yd61 {F}(rows v:state 64 F)top frame p:
mapped rows ->Yo rows top ->w2n top<=w2n Yy ->reached YiN rows YsE v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->YbBw p=true ->
Yadq YsE v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ _ Visit Mark)as Both;rewrite address_stores in Both.
destruct Both as[<-|[<-|[]]].
- exact(YiL3 rows v top frame _ M H Cap Path Cells u z r Visit E Good Held).
- destruct(YflC rows v u top _ M H Cap Path Visit Mark)as(hp & Base & Low & High).
destruct Qc6b.YbS4 as(args & Cut & Keep).
destruct(Ybn1 _ _ _ _ v u _ Cut Visit Mark)as(mid & Before & Rest).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
set(en:=set_var(strlit "al_addrs")val(set_locals(locals mid)last))in *.
assert(A:Ya en(strlit "al_addrs")hp)by(unfold Ya in *;rewrite <-(YiQ _ _ _ _ _ Keep Tail);exact Base).
assert(Mm:mapped mid)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Path(Yac _ _ _ _(YEt _ _ _ _ _ Before))))).
assert(Me:mapped en)by(exact(YP _ _ _ _ Run Mm)).
change(lreach Y7a en Yadv u)in Tail.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(Yiax en u hp a Me A ltac:(lia)Tail)as(dst & V & Bound).
exact(proj2(proj2(YaWZ u z Y5T _ dst a r
(path_mapped _ _ _ _ Me(Yac _ _ _ _ Tail))V ltac:(lia)E))).
Qed.
End QbgL.

Module QbpY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QbgL QaTV Qa0U QbL Qag Qcv.
Definition Yg8A:=match Yh guestFn_udiv_small5 with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YfRp {F}(s t:state 64 F)x ret:code s=Yi ->Ya s(strlit "x")x ->
evaluate(Yh guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros C X E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yfgn en z v x(n2w 5)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yf6 no_reads YgZ Yg8A eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(f_equal(@fst _ _) (eq_trans R D)).
Qed.
End QbpY.

Module Qawu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QbgL QaTV QbpY QYt Qbk Qsf QsU QDT QiM Qdg Qab Qdq Qiw.
Local Example transaction_output_observer:
forallb(cut_entry Yid YuM Yvo)(functions guestAst)=true /\
Ye0 Yid YuM Yvo QG.entry_call=true /\
Ye0 Yid YuM Yvo Yar=false /\
forallb(YaE YuM Qct.writer_family)(functions guestAst)=true /\
excludes_site YuM Qct.writer_family YtI=true /\
forallb(YaE YuM YMV)(functions guestAst)=true /\excludes_site YuM YMV YpV=true /\
YuM Yaq=false /\YuM(Seq YpV YrY)=false /\YuM Yar=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qawu.

Module Qbj2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QaAm QcN Qa0U QbL QaU.

Import Qsf QbgL QbpY Qaxu QaTV Qawu QaDk QDT QiM Qdq QAm QRv Q3a Qtm Qbdg Qee Qmq.




Definition creation_args:list(exp 64):=[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(increment(strlit "sa")(n2w 0));Const(n2w 1)];Var Local(strlit "ct")].
End Qbj2.

Module Qbbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QaHS Q8d Qav4 Qbdh QaU.
Inductive account_edit:=credit_balance|replace_balance|bump_nonce|clear_account.
Definition Yizk k:=match k with credit_balance=>guestFn_create_ether|replace_balance=>guestFn_set_account_balance|
bump_nonce=>guestFn_increment_nonce|clear_account=>guestFn_clear_account_preserving_balance end.
Definition Yizj k:=Yh(Yizk k).
Definition Yh8S(p:prog 64):=match p with Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=strlit "a") &&(w2n off<=?48)|_=>false end.
Definition Yh86(p:prog 64):=match p with
|Seq(Call _ f _)_=>bool_decide(f=strlit "acct_copy")|_=>false end.
Definition YfG5 k:=binding_before_sites Yh86 Yh8S(Yizj k).
Definition Yejx k:=match YfG5 k with Some(Seq _ b)=>b|_=>Skip end.
Local Example edits_checked:forall k,YfG5 k=Some(Seq YW4(Yejx k)) /\
keeps_local(strlit "a")(Yejx k)&&nobind(strlit "a")(Yejx k)=true.
Proof. destruct k;split;reflexivity. Qed.






Definition edit_name k:=match k with credit_balance=>strlit "create_ether"|replace_balance=>strlit "set_account_balance"|
bump_nonce=>strlit "increment_nonce"|clear_account=>strlit "clear_account_preserving_balance" end.
Definition Yizi f:=existsb(fun k=>bool_decide(f=k))(map strlit["destroy_storage";"get_account";"modify_state_commit"]).
Definition edit_calls f:=Yizi f ||bool_decide(f=strlit "acct_copy") ||returning_memory_reader 4 f.
End Qbbc.

Module QbHm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QaHS Q8d Qav4 Qbdh QaU.
Import Qbj2 Qbbc QUU QTd QaTV.
Import QsU QiM Qdq Qawu Qsf QDT.
Import Qdl QCG Qby Qiw.
Local Abbreviation Yrq:=(Yh guestFn_get_code).
Definition Yh5L f:=bool_decide(f=strlit "htab_set").






Local Abbreviation txcheck:=(Yh guestFn_check_transaction).
Definition lookup_table_frames {F} root(start:state 64 F)frame:=
YlA root start(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "get_account")) /\
(forall site u args body ls rt,lreach root start site u ->YJ site(strlit "get_code")args ->
QJ.entry_call u(strlit "get_code")args body ls rt ->
YlA body(set_locals ls(dec_clock u))(fun st=>holds frame(memory st))Yh5L).
End QbHm.

Module QbpZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QaHS Q8d Qav4 Qbdh QaU.
Import Qbj2 Qbbc QUU QTd QaTV.
Import QsU QiM Qdq Qawu Qsf QDT.
Import Qdl Qby Qiw.
Import QbHm QCG Qqz QaDk Qs1 QbK.
Local Abbreviation acct:=(Yh guestFn_get_account).
Import QanT.
Definition Ybpq f:=bool_decide(f=strlit "modify_state_commit")||bool_decide(f=strlit "destroy_storage").
Definition commit_body p:=p=Yh guestFn_destroy_storage \/p=Yh guestFn_modify_state_commit.
End QbpZ.

Module Qbxm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QaTV QbL.
Import QaU QbD Qee Qw3 Qff Qa0 QTQ QaDk Qbk.
Definition Yit8(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")|_=>false end.


Definition Yi0n:=binding_before_sites(YuD(strlit "txh"))Yit8 YsE.
Definition hash_tail:=match Yi0n with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qbxm.
