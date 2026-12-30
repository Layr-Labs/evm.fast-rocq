From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0171 ProofBatch0172Heap ProofBatch0172EndRate ProofBatch0172Rate10.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.

Module DirectAttempt.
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
Import Qb7F.
Import Qb7G.
Import Qb0 QzL Qoy QdC QcB Qau QhM Qb2 QiJ Qh4 HeapPath.
Import QdYO QcSo ListNotations.
Definition root:=QG.entry_call.
Definition hash_cut (n:N)(p:prog 64):option N:=match p with
| DecCall _ _ f _ _=>if bool_decide(f=strlit "is_valid_versioned_hashes") then Some n else None
| _=>None end.
Definition attempt:=Yh guestFn_run_attempt.
Definition after_hash:=match marked_regions(hash_cut 0)attempt with
| [(DecCall _ _ _ _ q,_)]=>q|_=>panLang.Skip end.
Definition site:=DecCall(strlit "vvh") One(strlit "is_valid_versioned_hashes")
 [Var Local(strlit "si")] after_hash.
Definition exec:prog 64:=panLang.Call(Some(None,None))(strlit "execute_block")
 [Var Local(strlit "si");Var Local(strlit "hdr")].
Definition post:prog 64:=Seq panLang.Skip(panLang.Return(panLang.Const(n2w 0))).
Definition read_price(o:option N):=match o with Some n=>n|None=>0 end.
Definition post_flat:=Eval vm_compute in read_price(YdL fast_static post).
Lemma checked_post:YdL fast_static post=Some post_flat.
Proof. vm_cast_no_check(eq_refl(Some post_flat)). Qed.
Lemma block_stop:tail_at 17%nat Yjd=YaW.
Proof. vm_cast_no_check(eq_refl YaW). Qed.
Lemma attempt_stop:tail_at 20%nat after_hash=Seq exec post.
Proof. vm_cast_no_check(eq_refl(Seq exec post)). Qed.
Lemma sites_ready:covered_starts(fun _ _ s0 k=>forall u,reached root(set_clock k s0)YRp u ->
has_heap u /\ room u<=251658241).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & Facts).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Qau.Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u At;exact(QdV5.hashes_heap _ u M B U P At).
Qed.
Section Run.
Variable start:state 64 HostMemory.HostMemory.
Lemma loops p:reached_loops root start(YaWW YI)p.
Proof.
pose proof(@YVN HostMemory.HostMemory p)as checked.
revert p checked;fix IH 1;intros p;destruct p;cbn[reached_loops loop_obligations];
try solve[trivial|apply IH|intros[A B];split;apply IH;assumption].
- intros checked j Q;apply Yfu,checked,Q.
- destruct o as[[dst[[tag[var h]]|]]|];try trivial;apply IH.
Qed.
End Run.
End DirectAttempt.
