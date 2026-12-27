From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0013 ProofBatch0012 ProofBatch0043 ProofBatch0014 ProofBatch0004 ProofBatch0005 ProofBatch0037 ProofBatch0011 ProofBatch0009 ProofBatch0015 ProofBatch0039 ProofBatch0038 ProofBatch0036 ProofBatch0047 ProofBatch0054 ProofBatch0046 ProofBatch0022 ProofBatch0026 ProofBatch0053 ProofBatch0030 ProofBatch0067 ProofBatch0071 ProofBatch0051 ProofBatch0024 ProofBatch0018 ProofBatch0020 ProofBatch0042 ProofBatch0035 ProofBatch0082 ProofBatch0074 ProofBatch0003 ProofBatch0007 ProofBatch0023 ProofBatch0001 ProofBatch0044 ProofBatch0021 ProofBatch0040 ProofBatch0041 ProofBatch0019 ProofBatch0087 ProofBatch0147 ProofBatch0150 ProofBatch0068 ProofBatch0119 ProofBatch0154 ProofBatch0153 ProofBatch0151 ProofBatch0008 ProofBatch0155 ProofBatch0016 ProofBatch0159 ProofBatch0081 ProofBatch0029 ProofBatch0073 ProofBatch0028 ProofBatch0095 ProofBatch0100 ProofBatch0106 ProofBatch0101 ProofBatch0078 ProofBatch0079 ProofBatch0080 ProofBatch0055 ProofBatch0057 ProofBatch0027 ProofBatch0076 ProofBatch0099 ProofBatch0033 ProofBatch0124 ProofBatch0088 ProofBatch0075 ProofBatch0089 ProofBatch0077 ProofBatch0118 ProofBatch0069 ProofBatch0058 ProofBatch0096 ProofBatch0084 ProofBatch0107 ProofBatch0062 ProofBatch0045 ProofBatch0123 ProofBatch0049 ProofBatch0034 ProofBatch0050 ProofBatch0052 ProofBatch0056 ProofBatch0091 ProofBatch0066 ProofBatch0061 ProofBatch0120 ProofBatch0146 ProofBatch0094 ProofBatch0105 ProofBatch0098 ProofBatch0097 ProofBatch0129 ProofBatch0072 ProofBatch0102 ProofBatch0128 ProofBatch0059 ProofBatch0131 ProofBatch0138 ProofBatch0063 ProofBatch0083 ProofBatch0060 ProofBatch0126 ProofBatch0010 ProofBatch0149 ProofBatch0130 ProofBatch0127 ProofBatch0135 ProofBatch0145 ProofBatch0144 ProofBatch0092 ProofBatch0085 ProofBatch0086 ProofBatch0113 ProofBatch0122 ProofBatch0121 ProofBatch0110 ProofBatch0090 ProofBatch0141 ProofBatch0116 ProofBatch0064 ProofBatch0137 ProofBatch0125 ProofBatch0065 ProofBatch0117 ProofBatch0132 ProofBatch0142 ProofBatch0148 ProofBatch0152 ProofBatch0158 ProofBatch0017 ProofBatch0156 ProofBatch0157 ProofBatch0109 ProofBatch0103 ProofBatch0025 ProofBatch0093 ProofBatch0134 ProofBatch0070 ProofBatch0114 ProofBatch0133 ProofBatch0104 ProofBatch0112 ProofBatch0136 ProofBatch0139 ProofBatch0140 ProofBatch0111 ProofBatch0031 ProofBatch0032.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require Lia List Relations ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common wordLang.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.

Module QcHH.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import QaTl QcHG QbgL QbqM Qv3 QxJ QBc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition journal_fee fee:=31+N.max 60728 fee.
End QcHH.

Module Qcrs.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import QaTl QcHG QbgL QbqM Qv3 QxJ QBc.
Import QcHH.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition journal_quote fee n:=restore_pass+7+journal_fee fee*n+12*2952790017.
End Qcrs.

Module QaFj.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.
Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Import QaW QeU QbqM QFa QBc QiL Qa7R.
Import Qc4S Qcrs QcHH QIs Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.




Definition undo_price:=journal_quote 60723 524288.


Eval vm_compute in undo_price.
End QaFj.

Module QdIS.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import QaGu QaUA Qi3 Qdb QaM QaI Q4f Qab QaC Qag QaG Qam Qaq Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import QzM Qdv QlX.
Import Qa4u QHO QaK Qac.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqo Qbbj Qfu QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QaVZ QCc Qak0 QZK QEE Qagn QN QT QJ QbX QU QQ QY QeD Qqp QcG QadR QaF QaO Qai Qa41 Qaf Qaa Q2s Qbn Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z Qnu QaV Qay Qao Qa9 Qbf QdL.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
Local Definition round_names:list funname:=Eval vm_compute in grow_preparation 30 (source_callees frame_iteration).
Local Definition in_round (f:funname):bool:=existsb(fun g=>bool_decide(f=g))round_names.
Local Definition restore_body_mark (p:prog 64):=match p with
|Seq(While(Cmp _ (Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition above_restore (f:funname):bool:=in_round f &&negb(bool_decide(f=strlit "state_restore")).
Example round_restore_routes:
forallb(through_entry[strlit "finish_child";strlit "frame_epilogue"]restore_body_mark above_restore)(functions guestAst)=true /\
excludes_site restore_body_mark above_restore frame_iteration=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem round_restore_route {F}(s en:state 64 F):code s=guest_table ->reached frame_iteration s(function_body guestFn_state_restore)en ->
exists b u,(b=Qc1.finish_body \/ b=function_body guestFn_frame_epilogue) /\ reached frame_iteration s b u /\reached b u(function_body guestFn_state_restore)en.
Proof.
intros C At;destruct round_restore_routes as(R1 & R2).
destruct(through_calls _ _ _ R1 frame_iteration s _ en C R2 At eq_refl)as(f & c & x & args & b & ls & rt & Nm & Ac & Here & Enter & In).
exists b,(set_locals ls(dec_clock x));split.
- unfold named in Nm;cbn[existsb]in Nm;rewrite Bool.orb_false_r in Nm;apply Bool.orb_true_iff in Nm.
pose proof Enter as(vs & _ & Look & _).
destruct Nm as[H|H];apply bool_decide_spec in H;subst f.
+ left;assert(Fn:FLOOKUP guest_table(strlit "finish_child")=Some([],(Qc1.finish_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
+ right;assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],((function_body guestFn_frame_epilogue),One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Ac)Fn Look)as ->;reflexivity.
- split;[|exact In];eapply reached_child;[exact Ac|].
destruct c;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Enter.
Qed.
End QdIS.

Module QdIT.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam1 QoG Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QFa QiL QaB QaZ Qac.

Import QBc QgT QaF QaO Qv3 QxJ QeU.
Lemma binding_cost {F} name sh e p (s t:state 64 F) k:
evaluate(Dec name sh e p,s)=(None,t) ->source_work statement_steps (Dec name sh e p) s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(p,set_var name v s)=(None,u) /\ t=leave_local s u name /\ source_work statement_steps p(set_var name v s)=Some j /\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (eval s e) as [v|];[|discriminate E];destruct (bool_decide _);[|discriminate E].
set (entry:=set_locals _ s) in *;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps p entry) as (j & J);rewrite J in W.
destruct (evaluate(p,entry)) as [r u] eqn:R;injection E as -> <-;injection W as <-.
exists v,u,j;auto 8.
Qed.
Theorem selected_record_cost {F}(s t:state 64 F)log n k:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
source_work statement_steps journal_body s=Some k ->
let i:=(n-n2w 1)%w in let slot:=journal_slot log i in
exists en fin j,source_work statement_steps undo_dispatch en=Some j /\ k=19+j /\ w2n i+1=w2n n /\has_word en(strlit "r")slot /\
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell s slot 8)) /\
memory en=memory s /\code en=code s /\state_frame en=state_frame(set_global journal_key(ValWord i)s) /\globals en=globals s |+(journal_key,ValWord i) /\
reached journal_body s undo_dispatch en /\evaluate(undo_dispatch,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros J N Pos Run Work;cbn zeta;rewrite undo_iteration_shape in Run,Work.
destruct(seq_done _ _ _ _ Run)as(mid & Dec & Tail).
rewrite source_work_unfold in Work;cbn[work_layer]in Work;rewrite Dec,<-source_work_unfold in Work.
destruct(source_work_total statement_steps undo_record mid)as(j0 & J0);rewrite J0 in Work;injection Work as <-.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
set(i:=(n-n2w 1)%w)in *;set(u:=set_global journal_key(ValWord i)s)in *.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(binding_cost _ _ _ _ _ _ _ Tail J0)as(r & after & j1 & Er & Tr & -> & J1 & ->);rewrite(journal_slot_eval u log i Ju Nu)in Er;injection Er as <-.
set(slot:=journal_slot log i)in *;set(a:=set_var(strlit "r")(ValWord slot)u)in *.
destruct(binding_cost _ _ _ _ _ _ _ Tr J1)as(tab & endtab & j2 & Et & Tt & -> & J2 & ->).
assert(R:has_word a(strlit "r")slot)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as <-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in *.
destruct(binding_cost _ _ _ _ _ _ _ Tt J2)as(key & fin & j & Ek & Tk & -> & J3 & ->).
assert(Rb:has_word b(strlit "r")slot)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(undo_field_read b slot 8 key Rb Ek)in Tk,J3.
exists (set_var(strlit "key")(Val(gas_cell b slot 8))b),fin,j.
split;[exact J3|split;[change(1+(4+(6+(3+(5+j))))=19+j);lia|]].
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold gas_cell;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite undo_iteration_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(journal_slot_eval u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite <-(undo_field_read b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End QdIT.

Module QdIU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaT Qaj QY Qmy Qi3 Qau QhG Qa1 Qdj QaI QaC QQ Qm5.
Import Q3l Qd0 QaM QaZ QcR.
Import QaZg QaB Qg4 Qdg QGf QwN.
Import Parameters.
Import Qcz Qa2A QaZ4 Qlp Qar QcO QxJ Qv3 QgT QaF QaO QJ.
Import QaW QeU QbqM QFa QBc QiL Qa7R.
Import QIs Qc4S QXr.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem site_set {F}(s t:state 64 F) hp row k rate:
set_ready s hp row ->12<=rate ->
evaluate(undo_set,s)=(None,t) ->
source_work statement_steps undo_set s=Some k ->
k+rate*room t<=60728+rate*room s.
Proof.
intros Ready0 Rate Run Work;pose proof Ready0 as(M & Ts & Ptr & L & R).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")undo_args(function_body guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(returned_discard_has_clock _ _ _ _ Run))]. }

destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & T & K & V).
set(en:=set_locals ls(dec_clock s)) in *.
destruct(source_work_total statement_steps (function_body guestFn_htab_set)en)as(j & J).
assert(Ready:set_ready en hp row).
{ split;[exact M|split;[|exact(conj Ptr(conj L(reusable_ready_frame s en hp row eq_refl R)))]].
unfold undo_args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite Ts in Args.
destruct(eval s(Var Local(strlit "key")))in Args;[|discriminate Args].
destruct(eval s(undo_field 24))in Args;[|discriminate Args].
injection Args as Eq _ _;rewrite Eq;exact T. }
pose proof(set_ready_credit en z hp row (Word val) rv j rate Ready V Rate Exec J)as Cost.
pose proof(set_bound _ (proj1(proj2(proj2(proj2(proj2(proj2 Ready)))))))as Flat.
unfold undo_set in Work;rewrite source_work_unfold in Work;cbn [work_layer]in Work;unfold call_work in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite (proj2(N.eqb_neq _ _)(returned_discard_has_clock _ _ _ _ Run)),Exec,J in Work;injection Work as <-.
change(7+(j+0)+rate*room z<=60728+rate*room en);lia.
Qed.

Lemma site_del {F}(s:state 64 F)hp row:set_ready s hp row ->
Qf4.work_at s undo_delete 60723.
Proof.
intros(M & Ts & Ptr & L & R).
apply(discard_call_work s(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]60720).
intros vs b ls rt Args Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ts in Args.
destruct(FLOOKUP(locals s)(strlit "key"))in Args;[|discriminate Args];injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
apply undo_delete_price with (hp:=hp)(r:=row);split;[exact M|split;[reflexivity|split;[exact Ptr|split;[exact L|eapply reusable_ready_frame;[|exact R];reflexivity]]]].
Qed.
Lemma site_credit {F}(s t:state 64 F) hp row k rate:
set_ready s hp row ->12<=rate ->
evaluate(undo_dispatch,s)=(None,t) ->source_work statement_steps undo_dispatch s=Some k ->
k+rate*room t<=8+60728+rate*room s.
Proof.
intros Ready Rate E W;pose proof(proj1 Ready)as M;unfold undo_dispatch in E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
rewrite source_work_unfold in W;cbn [work_layer]in W.
destruct(eval s undo_guard)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _);rewrite <-source_work_unfold in W.
- destruct(source_work_total statement_steps undo_set s)as(j & J);rewrite J in W;injection W as <-.
pose proof(site_set s t hp row j rate Ready Rate E J).
change(7+j+rate*room t<=8+60728+rate*room s);lia.
- destruct(source_work_total statement_steps undo_delete s)as(j & J);rewrite J in W;injection W as <-.
pose proof(site_del s hp row Ready _ _ _ E ltac:(discriminate) J).
assert(Same:room t=room s).
{ unfold room,heap_credit;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 10) undo_delete ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);reflexivity. }
rewrite Same;change(7+j+rate*room s<=8+60728+rate*room s);lia.
Qed.
End QdIU.

Module QdIV.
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
Import Qaw QiF QaeJ QmN QaGb QP8 Qas QY QU QvM Qq6 Qos QiL Qdh QQ QagC Qac Qb1T QwX QbGD QbK9 QaGc QBU QaQ QN Qar Qad Qdp.
Import QT Qup Qht Qh4 QiX Qam QaW Qg2.
Import Qdc QbVy QcwM QaE.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QdIT QdIU Qv3 QxJ QeU Qlp QaO QaF.
Theorem live_journal_iteration {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv k:
let builder:=BuilderKeyBuffer buf in
mapped w ->
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->source_work statement_steps journal_body(dec_clock w)=Some k ->
k+12*room u<=60755+12*room w.
Proof.
intros builder Mw LiveW Guard Nz B Work.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(selected_record_cost(dec_clock w)u log count k Jl Count ltac:(lia) B Work)as(en & fin & j & J & -> & _ & _ & T & K & _ & _ & FrEn & Gl & _ & Run & FrU).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
pose proof Lay as(H & Al & Lim & _).
assert(Floor:pointer_floor(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(table_address q));unfold sourceBase in Low;lia. }
pose proof(selected_undo_target w bs pl rows n bo arr tx log buf buf buf msg fence first 0 (n2w 0) (n2w 0) address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.

destruct Target as(h0 & row & P & Addr & Row & _).
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(h0=h)by(unfold heap_ptr_at in He,P;rewrite He in P;now injection P);subst h0.
assert(Ready:set_ready en h row)by(exact(conj Men(conj (eq_trans T(f_equal (fun a=>Some(ValWord a))(eq_sym Addr)))(conj P(conj Lim(proj1 Row)))))).
pose proof(site_credit en fin h row j 12 Ready (N.le_refl _) Run J)as Paid.
assert(Same:room en=room w)by(unfold room,heap_credit;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(End:room u=room fin)by(unfold room;rewrite(f_equal(@globals _ _)FrU:globals u=globals fin);reflexivity).
rewrite End,<-Same;lia.
Qed.
End QdIV.

Module QdIW.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import QbB QJ QxJ Qv3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Theorem paid_entry_exit {F} C root (start:state 64 F) g body (inv:state 64 F ->N ->Prop) price terminal:returns_paid C root start body terminal ->
(forall s n v r t k,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->reached root start body (dec_clock s) ->mapped s ->has_heap s ->
evaluate(body,dec_clock s)=(r,t) ->(r=None \/ r=Some panSem.Continue) ->
source_work statement_steps body (dec_clock s)=Some k -> k+C*room t<=price+C*room s) ->
(forall s n v r u,reached root start (While g body) s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n /\inv u m|_=>0<n end) ->
forall n s,reached root start (While g body) s ->mapped s ->has_heap s ->inv s n ->
paid_at C s (While g body) (terminal+statement_steps(While g body)+(statement_steps(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
pose proof(evaluate_eqn (While g body) s)as E0;rewrite E in E0;cbn [evaluate_body] in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E0 as -> ->;split;[cbn [owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn [negb andb] in E0,W;[injection W as <-;injection E0 as -> ->;split;[cbn [owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn [negb andb] in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as -> _;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia) B nt)as next.
destruct(source_work_total statement_steps body(dec_clock s))as[j J].
destruct(Pay (dec_clock s) (reached_child _ _ _ _ _ _ Re (while_body_run g body s v G Nz K)) M H _ _ _ B nt J)as(X & Y);change(room(dec_clock s))with(room s)in X.
rewrite <-source_work_unfold,J in W.
destruct res as[res|];[destruct res|];cbn [repeats_loop] in W;cbn [owed resumes] in X;
try solve[injection W as <-;injection E0 as -> ->;split;[cbn [owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j I G Nz (reached_child _ _ _ _ _ _ Re (while_body_run g body s v G Nz K)) M H B ltac:(auto) J)as Stay;

destruct next as(m & smaller & next);
destruct(source_work_total statement_steps(While g body)u)as[h Hw];
destruct(IH _ smaller u (reached_child _ _ _ _ _ _ Re (while_next_run g body s v _ u G Nz K B ltac:(auto))) (mapped_preserved _ _ _ _ B M) (Y eq_refl) next _ _ _ (eq_sym E0) good Hw)as(X2 & Y2);
rewrite Hw in W;injection W as <-;split;[nia|exact Y2].
Qed.
End QdIW.

Module Qcrt.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import QaTl QcHG QbgL QbqM Qv3 QxJ QBc.
Import Qas QdIV Qcrs QcHH QaFj QdIW QkV Qq6 QeU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition journal_heads {F}(s:state 64 F):=forall x,witer journal_guard journal_body s x ->
exists bs pl rows n bo arr tx log buf address msg fence first prior,
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior.
Theorem live_loop {F} (s:state 64 F):
journal_heads s ->mapped s ->has_heap s ->
paid_at 12 s restore_loop (restore_pass+4+journal_fee 60723*journal_remaining s).
Proof.
intros P M Hp.
refine(paid_entry_exit 12 restore_loop s journal_guard journal_body (fun st n=>n=journal_remaining st /\ witer journal_guard journal_body s st)
60755 restore_pass _ _ _ (journal_remaining s) s (reached_root _ _) M Hp (conj eq_refl (wi0 _ _ _))).
- apply paid_flat;[vm_compute;reflexivity|].
intros x r t k _;exact(@normal_quote_sound F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x m v r t k (_ & Wi) G Nz R Map Heap E [->| ->] W.
+ destruct(P x Wi)as(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & prior & Lv).
exact(live_journal_iteration x t bs pl rows n bo arr tx log buf address msg fence first prior v k Map Lv G Nz E W).
+ exfalso;exact(falls_through_sound journal_body eq_refl (dec_clock x) t _ E).
- intros st n v res u _ Map (-> & Wi) Guard Nz Pos Run Nt.
assert(Positive:0<journal_remaining st).
{ destruct(journal_guard_live st v Guard Nz)as(snap & len & S & L & Less);unfold journal_remaining,has_word in *;rewrite S,L;cbn[ValWord];lia. }
destruct res as [res|];[destruct res|];try exact Positive.
+ exfalso;exact(falls_through_sound journal_body eq_refl (dec_clock st) u _ Run).
+ exists(journal_remaining u);split;[exact(journal_pass_decreases (dec_clock st) u v Map Guard Nz Run)|split;[reflexivity|eapply wi1;[exact Wi|exact Guard|exact Nz|lia|exact Run|auto]]].
Qed.
Theorem live_work {F}(s:state 64 F):
journal_heads s ->mapped s ->has_heap s ->
journal_remaining s<=524288 ->
Qf4.work_at s (function_body guestFn_state_restore) undo_price.
Proof.
intros P M Hp Bound r t k E Good W.
pose proof(live_loop s P M Hp)as B.
assert(H:room s<=2952790017)by(destruct Hp as(low & h & A & _ & Z);rewrite(room_at s h A Z);change(w2n heap_limit)with 2952790016;lia).
pose proof(N.mul_le_mono_l _ _ (journal_fee 60723) Bound)as L;unfold undo_price,journal_quote.
change(evaluate(Seq restore_loop(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work statement_steps(Seq restore_loop(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn[work_layer]in W;destruct(evaluate(restore_loop,s))as[[res|] u]eqn:Loop in E,W.
- injection E as <- <-;rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s)as(j & J);rewrite J in W;injection W as <-.
pose proof(proj1(B _ _ _ Loop Good J));change(1+j<=restore_pass+7+journal_fee 60723*524288+12*2952790017);lia.
- rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps restore_loop s)as(j & J);rewrite J in W;injection W as <-.
pose proof(proj1(B _ _ _ Loop ltac:(discriminate) J));change(1+(j+2)<=restore_pass+7+journal_fee 60723*524288+12*2952790017);lia.
Qed.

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
Import Qaw QiF Qas QT Qd9 QKI Qr0 QaFC QaE QcR QiL QQ QbLa QN QaJ Qdp.
Import QmN Qdc QaeJ Qac Qad QkV.
Open Scope N_scope.
Theorem payment_undo_work {F}(en:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
Qf4.work_at en (function_body guestFn_state_restore) undo_price.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv).
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }

refine(live_work en _ M _ (remaining_capacity en rn N Cap)).
- intros w Wi;exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,prior.
exact(restore_head_live_p en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv Wi).
- destruct Rt as(hp & old & fresh & warm & Ptr & _ & Lim & _).
exists 0,hp;exact(conj Ptr(conj (N.le_0_l _) Lim)).
Qed.
End Qcrt.

Module QcHI.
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
Import SourceSemantics Parameters.
Import asm.
Import Qaw QiF QaCg QaFJ Q7W Qacz QWi QabM QabN Q0B Q0Q Qdc QmN Qas QY QT QU QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QiL QQ Qbz QJ Qac Qag QaEE Q1r QaFS QaPe Q6P QYP QaP7 QaQ3 Qhl QkV QN QbD QhV Qdp.
Import Parameters.
Import SourceSemantics.
Import Qcrt QaFj Qa6n Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma live_entry_credit {F}(x y:state 64 F):
mapped x ->restore_site_live x ->state_frame y=state_frame x ->
work_at y (function_body guestFn_state_restore) undo_price.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Geo & Live) Eq.
refine(payment_undo_work y bs pl rows n bo arr tx log buf address msg fence first floor _
(caller_table_links_frame x y Eq Links) Geo
(rollback_live_frame x y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Eq Live)).
change(mapped(state_frame y));now rewrite Eq.
Qed.
Lemma parked_entry_credit (x y:T) frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first ->
state_frame y=state_frame x ->work_at y (function_body guestFn_state_restore) undo_price.
Proof.
intros M Links Geo ((address & Live) & _) Eq;refine(live_entry_credit x y M _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End QcHI.

Module QcHJ.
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
Import QI3 QKz Qa9 QxA QdR QzM Qdv QlX QjA QqX Qny QsD Qnu Qwe QY Qmy Qaq QaK Qan QdM QdU QQ Qcu QbL Qad QN QT QJ Ql7 QU Qab Qaa Qci QbE QgK.
Import QMC QaZ Qy7 QAb Qac.

Import QLp QTX QtN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QxK Qdg.
Definition undo_from {F}(e u:state 64 F):=
state_frame u=state_frame e \/exists en z exn,state_frame en=state_frame e /\
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")exn),z) /\state_frame u=state_frame z.
Lemma restore_lexical {F}(e u:state 64 F)q args:
code e=guest_table ->lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "state_restore")args ->
undo_from e u.
Proof.
intros C R Here.
pose proof(Qa9.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
clear P R.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(w & Test & Pa & Ra)];[notsite Here|].
destruct(negb _)in Pa,Ra.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
adv Pa Ra Here.
destruct(tif _ _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|(ww & T & Pb & Rb)];[notsite Here|].
destruct(negb _)in Pb,Rb.
2:{ destruct(lreach_first _ _ _ _ Rb)as[(_ & ->)|(? & ? & Bad & _)];[left;reflexivity|inversion Bad]. }
adv Pb Rb Here.
destruct(lreach_first _ _ _ _ Rb)as[(-> & _)|(p & x & Edge & Rx)];[notsite Here|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ Rx)as[(-> & _)|(p' & x' & Edge' & Rx')];[notsite Here|].
inversion Edge';subst.
- destruct(lreach_first _ _ _ _ Rx')as[(_ & ->)|(? & ? & Bad & _)];[|inversion Bad].
right.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _, Run:evaluate(_,_)=(Some(Exception _ _),_) |- _ =>
destruct En as(vals & _ & Look & _);cbn[code set_var set_locals]in Look;
rewrite C in Look;lookup_merge_table_body Look (function_body guestFn_create_finish);
do 3 eexists;split;[|split;[exact Run|reflexivity]];reflexivity end.
- exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx' Here)as I;vm_compute in I;exact I.
Qed.
End QcHJ.

Module QdIX.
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
Import SourceSemantics Parameters.
Import asm.
Import Qaw QiF QaCg QaFJ Q7W Qacz QWi QabM QabN Q0B Q0Q Qdc QmN Qas QY QT QU QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QiL QQ Qbz QJ Qac Qag QaEE Q1r QaFS QaPe Q6P QYP QaP7 QaQ3 Qhl QkV QN QbD QhV Qdp.
Import Parameters.
Import SourceSemantics.
Import Qcrt QaFj Qa6n Qf4.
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
Import QFS QbjP Qca0 QKA QWi QFm QpX Qdc QmN Qas QY QT QU QJs Q2N QxK QOa QKI QaFC QZ Qaq QaK Ql7 QaE QiL QQ Qac QkV QN Qad Qao Qau.
Import Qan QcHI QcHJ Qa9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma caught_any {F}(s en z h:state 64 F)child err:
mapped s ->active_child s child ->state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
state_frame h=state_frame z ->
recovery_change s h child.
Proof.
intros M A Pre Run End.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Pre;exact M).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);rewrite Pre;exact A).

destruct(caught_fee_frame en child z err Me Ae Run)as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals _ _)End)(eq_trans G(f_equal (@globals _ _)Pre)))
(conj(eq_trans(f_equal (@memaddrs _ _)End)(eq_trans D(f_equal (@memaddrs _ _)Pre)))
(conj(eq_trans(f_equal (@be _ _)End)(eq_trans B(f_equal (@be _ _)Pre)))_))).
intros a H;rewrite(f_equal (@memory _ _)End:memory h=memory z),<-(f_equal (@memory _ _)Pre:memory en=memory s).
apply W;intros i I;apply H;cbn in I|-*;tauto.
Qed.

Lemma caught_any_credit (s en z h y:T) child frames err bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
reserved_chain s bs tx msg fence first frames ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
state_frame h=state_frame z ->
parked_journal s frames bs pl rows n bo arr tx log buf msg fence first ->
state_frame y=state_frame h ->work_at y (function_body guestFn_state_restore) undo_price.
Proof.
intros M Fr Act Links Bounds Reserve Pre Run Caught Park Eq.
destruct Reserve as(owns & Rt & Seg);destruct Park as((address & Live) & Sep).
pose proof(caught_any s en z h child err M Act Pre Run Caught)as Fee.
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }

destruct(recovery_seed s h child bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first floor
Fr Fee Bounds Live)as(L & MoveSep).
refine(live_entry_credit h y Mh _ Eq).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj (Lh Links)(conj Bounds L)).
Qed.
Theorem finish_undo_site (s u y:T) q args child frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
reserved_chain s bs tx msg fence first frames ->
parked_journal s frames bs pl rows n bo arr tx log buf msg fence first ->
lreach (function_body guestFn_finish_child) s q u ->calls_here q(strlit "state_restore")args ->
state_frame y=state_frame u ->work_at y (function_body guestFn_state_restore) undo_price.
Proof.
intros M Fr Act Links Geo Seg Park Path Here Eq.
destruct(restore_lexical s u q args(proj1 M)Path Here)as[Direct|(en & z & exn & Pre & Run & Caught)].
- exact(parked_entry_credit s y frames bs pl rows n bo arr tx log buf msg fence first floor M Links Geo Park(eq_trans Eq Direct)).
- exact(caught_any_credit s en z u y child frames exn bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Links Geo Seg Pre Run Caught Park Eq).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiy Qb6 QT Qd6 QcB Qay QiC QbR QhL Qbc QiJ QcH QQ QcM Qat QgZ Qev Qaf QJ QN QjU QFL QG Qiu Qae.

Open Scope N_scope.

Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQl Qd9 Qav Qbl Qap Qak QQ Qai QcQ QJ QHq Qba1 Qa3x QrQ QN QG Qaz QdJ.
Import QRw QabY Q4m QaIb QaMO QdB QaQ Qam QU Qdc Qhu.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import panProps.

Import QbR7 QbMU QaAW.
Local Opaque evaluate guest_table guestAst.


Import HostMemory.
Import Qad4.
Import Lia.
Import Qa7J Q90 Q6P Qr0 Qcv QaIh Qaa.


Import Qa6n QaGr QaFf Qa7C Qaz8 QbX Qay QpF Qsq Qaq Qd9 Qan QJ Qac QQ.
Local Abbreviation RS:=(state 64 HostMemory.HostMemory).
Local Definition restore_body_mark (p:prog 64):=match p with
|Seq(While(Cmp _ (Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn (f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(declaration_origin restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(excluded_entry(disallowed_parent restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qb5 QMd Q0q QaFf.
Local Example restore_lexical_scope:
List.forallb(excluded_entry restore_mark (member_name finish_members))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_restores (s:T) child frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped s ->frame_record child ->active_child s child ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
reserved_chain s bs tx msg fence first frames ->
parked_journal s frames bs pl rows n bo arr tx log buf msg fence first ->
reached_budget (function_body guestFn_finish_child) s (function_body guestFn_state_restore) undo_price.
Proof.
intros M Fr Act Links Geo Seg Park x r t k Path Mx.
destruct(reached_incoming _ _ _ unique_restore_decl restore_parents (function_body guestFn_finish_child) s x _ (proj1 M)
ltac:(vm_compute;reflexivity) eq_refl Path eq_refl)
as(p & u & At & Edge & [Bad|(f & args & ls & rt & Fn & Here & Call & ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:restore_mark p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct finish_lexical_scope as(_ & C & B).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ restore_lexical_scope C B (proj1 M) At Mark)as Lex.
exact(finish_undo_site s u (set_locals ls(dec_clock u)) p args child frames bs pl rows n bo arr tx log buf msg fence first floor
M Fr Act Links Geo Seg Park Lex Here eq_refl r t k).
Qed.
End QdIX.

Module QcHK.
Import QiF Qaq.
Import Qaeh Qbz2 QaEE Q1r Q7Z QaBO QqY Qqs Qaql Qrx Quf QbM QbB QC4 Qm0 QpT Qa9 QjA QU QcY QaG QrZ Qcu Qas QgQ.
Import Qb3 Qpr QNw QmN Qbs3 Qacz Qg1.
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
Import Qdc QY Qd9 Qc1 QZ QaK QeD QQ QaS QdL Qab QeH QJ QaY Qac QaAW QYo QFn QaGn Qum QdB Qhh QiZ Qaa QN Qaz Qdp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import QbIP QbnO Qbqv Qdm QbD Qip QaBO.
Import QT QJ QdIX QaFj.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Theorem history_undo_budget start head lower:
mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached driver head Qc1.finish_body en ->creation_journal_names en log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)) ->
forall x a ep en z result child rec parent prev rest,
Qb3.driver_prefix head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
live_history L head x ->L x ->state_frame a=state_frame x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x ->
cleanup_chain x ->current_chain x child rec ((parent,prev)::rest) ->
evaluate(Qg1.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
reached driver head Qc1.finish_body en ->
evaluate(Qc1.finish_body,en)=(result,z) ->lower<=clock z ->
reached_budget (function_body guestFn_finish_child) en (function_body guestFn_state_restore) undo_price.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest
Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank & Keys) & Packet & _ & Journal).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(state_frame a));now rewrite Same).
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo (caller_table_links_frame x a Same(proj2(proj1 Lx)))
(storage_head_eq _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same (Storage child rec _ Current)) Epi)
as(EpLinks & Protected & _).
pose proof(caller_table_links_frame ep en Entry EpLinks)as Links.
pose proof(epilogue_trans x a en(epilogue_frame x a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as High.
destruct(selected_parent start x ep en Bank Test Entry High)
as(kid & slot & par & prev0 & kind & pm & tail & Parent).
pose proof Parent as(Chain & _ & _ & Fc & Low & Gap & Ahead & Fr & RoomP & Act & Cur & Link).
pose proof Current as(A & B & Spill);pose proof Chain as(C & D & Spill0).
rewrite C in A;injection A as <-;rewrite D in B;injection B as <-.
pose proof(chain_determined x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(history_parked start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor
Mx Bank Parent Packet (Journal Past Lx x eq_refl) Geo (Storage kid slot _ Chain) Same Epi Entry Output)as(Park & Ready).

destruct Ready as(_ & ev & r & p & pr & k & m & (Ev & R & _) & (P0 & P8 & _) & _ & _ & _ & _ & _ & _ & _ & Seg & _).
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-;rewrite Cur in R;injection R as <-.
rewrite(proj1 Link)in P0;injection P0 as <-;rewrite(proj1(proj2 Link))in P8;injection P8 as <-.
exact(finish_restores en kid ((parent,prev)::nil) bs pl rows n bo arr tx log buf msg fence first floor Me Fc Act Links Geo Seg Park).
Qed.
End Driver.
End QcHK.

Module QcHL.
Import QT QJ QaFj QcHK.
Import QiF Qaq.
Import Qaeh Qbz2 QaEE Q1r Q7Z QaBO QqY Qqs Qaql Qrx Quf QbM QbB QC4 Qm0 QpT Qa9 QjA QU QcY QaG QrZ Qcu Qas QgQ.
Import Qb3 Qpr QNw QmN Qbs3 Qacz Qg1.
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
Import Qdc QY Qd9 Qc1 QZ QaK QeD QQ QaS QdL Qab QeH QJ QaY Qac QaAW QYo QFn QaGn Qum QdB Qhh QiZ Qaa QN Qaz Qdp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import QbSM QbIP QbnO Qdm QbD Qip QaBO.
Import Qbqw QaT4 QaU2 QhQ QOf QaEA QZ7 QbM QbB Qqo QbN Qbf QwD Qbqv Qai QgQ Qb3 QDc QbJ QG QdE Qaab Q90 QRw QrQ.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition cleanup_inputs (start head:T) cut:=
exists bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns,
active_packet bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head /\
payment_meter_origin head (cut+1)(driver_tables bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Import Qa0 Qa4.
Definition undo_driver_heads (start:T) lower:=forall head x,
reached QG.entry_call start driver head ->Qb3.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x ->
cleanup_chain x /\
(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qc1.finish_body en ->
evaluate(Qc1.finish_body,en)=(r,z) ->lower<=clock z ->reached_budget Qc1.finish_body en (function_body guestFn_state_restore) undo_price).

Definition undo_driver_dispatch_at (x:T) lower:=(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qc1.finish_body en ->
evaluate(Qc1.finish_body,en)=(r,z) ->lower<=clock z ->reached_budget Qc1.finish_body en (function_body guestFn_state_restore) undo_price).

Theorem undo_driver_active_site input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->
forall head x,reached QG.entry_call start driver head ->Qb3.driver_prefix head x ->
enters_loop frame_guard x=true ->cut+1<=clock x ->cleanup_chain x ->
(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut) ->
undo_driver_dispatch_at x cut.
Proof.
intros D start Positive U0 P0 Seeds head x H Pre On Late Saved Data.
intros child rec parent prev rest Chain ep en r z Route Edge Run Time.
pose proof(route_reaches _ _ _ _ _ Route)as Path.
pose proof(reached_clock _ _ _ _ Path)as L.
pose proof(evaluate_clock _ _ _ _ Run)as R.
assert(Spent:clock en=clock ep-1)by(inversion Edge;reflexivity).
change(clock ep<=clock x-1)in L.
assert(Tick:cut+1+1<=clock x)by lia.
destruct(Data child rec parent prev rest Chain Tick)
as(bo & arr & pl & rows & n & bs & ws & msg & tx & log & buf & dir & floor & fence & first & packet & stop & owns & Pack & Fuel).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(active_storage_motion bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k head (cut+1)
D U P Seeds Pack Fuel)as(Keep & Heads & _).
destruct(Keep x Pre On Tick)as(Hist & Live).
destruct(Heads x Hist On Tick)as(Active & Storage).
pose proof Pack as((Site & Origin & M) & (_ & Nib & Sponge & Low & Floor & PL & Bound & Geo & Room) & _ & Cover & _).
assert(HeapWords:forall enS,reached driver head Qc1.finish_body enS ->creation_journal_names enS log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(history_setter_heap bs arr tx msg fence first)).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_heap input ctxt s0 k cut Qc1.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site HereS) Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(HighWords:forall enS,reached driver head Qc1.finish_body enS ->creation_journal_names enS log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
history_setter_cells).
{ intros enS HereS Names xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY (Rx & Lx).
refine(history_publication_high input ctxt s0 k cut Qc1.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names _ _ (reached_trans _ _ _ _ _ _ Site HereS) Room
xS yS hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
assert(Setter:forall enS,reached driver head Qc1.finish_body enS ->creation_journal_names enS log ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns enS cut
(fun u v=>history_setter_heap bs arr tx msg fence first u v /\history_setter_cells u v /\caller_table_links v)).
{ intros enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords enS HereS Names xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:under_output start Qc1.finish_body enS).
{ destruct Origin as(o & Reach & Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver HereS)). }
exact(proj2(payment_code_publications input ctxt s0 k cut Qc1.finish_body enS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
D U0 P0 Nib Sponge Low PL Floor Cover Bound Geo Names ltac:(split;reflexivity) LocalOrigin
(reached_trans _ _ _ _ _ _ Site HereS) Room xS yS hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(buffer_prefix_reached head x Pre)as Loop.
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(cleanup_route_test _ _ (proj1(path_mapped _ _ _ _ M Iter)) Route)as(a & f & _ & Same & Epi & Test & End).
assert(Eq:state_frame en=state_frame f)by(transitivity(state_frame(set_var(strlit "err2")(ValWord(n2w 0))ep));[inversion Edge;reflexivity|exact End]).
exact(history_undo_budget bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head cut M
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Bound Geo Setter x a f en z r child rec parent prev rest
Pre On Late Hist Live Same Active Storage Saved Chain Epi Test Eq
(reached_trans _ _ _ _ _ _ Iter(reached_child _ _ _ _ _ _ Path Edge)) Run Time).
Qed.

Theorem undo_driver_from_active input ctxt s0 k cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
0<cut ->unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->
(forall head x,reached QG.entry_call start driver head ->Qb3.driver_prefix head x ->
enters_loop frame_guard x=true ->cut+1<=clock x ->banked_buffer_head start x ->
cleanup_chain x /\(forall child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) ->
cut+1+1<=clock x ->cleanup_inputs start head cut)) ->
undo_driver_heads start cut.
Proof.
intros D start Positive U0 P0 Seeds Inputs head x H Pre On Late Bank.
destruct(Inputs head x H Pre On Late Bank)as(Saved & Data).
split;[exact Saved|].
exact(undo_driver_active_site input ctxt s0 k cut D Positive U0 P0 Seeds head x H Pre On Late Saved Data).
Qed.

Import QiF Qaq.
Import Qaeh Qbz2 QaEE Q1r Q7Z QaBO QqY Qqs Qaql Qrx Quf QbM QbB QC4 Qm0 QpT Qa9 QjA QU QcY QaG QrZ Qcu Qas QgQ.
Import Qb3 Qpr QNw QmN Qbs3 Qacz Qg1.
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
Import Qdc QY Qd9 Qc1 QZ QaK QeD QQ QaS QdL Qab QeH QJ QaY Qac QaAW QYo QFn QaGn Qum QdB Qhh QiZ Qaa QN Qaz Qdp Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import QbSM QbIP QbnO Qdm QbD Qip QaBO.
Import Qbqw QaT4 QaU2 QhQ QOf QaEA QZ7 QbM QbB Qqo QbN Qbf QwD Qbqv Qai QgQ Qb3 QDc QbJ QG QdE Qaab Q90 QRw QrQ.

Import QbEj QLM QPw QEE QaBU QavM QKo Qaoa Qaeg QA6 QeS Qqp QaP.

Import QbIQ Qapu Qbcj QoT.

Import QaIf.
Theorem undo_driver_from_saved input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
cleanup_saved_heads start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Later Layout Roll Saved.

apply(undo_driver_from_active input ctxt s0 k cut D ltac:(unfold cut;lia) U P Seeds).
intros head x At Pre On Time Bank.
split;[apply cleanup_saved_chain;exact(Saved head x At Pre On Time Bank)|].
exact(nested_cleanup_inputs input ctxt s0 k cut D U P Seeds Heads Later Roll head x At Pre On).
Qed.
End QcHL.

Module QdIY.
Import QT QJ QaFj QcHK.
Import QcHL.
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
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import Qa6k.
Open Scope N_scope.
Theorem undo_driver_from_dispatch input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_dispatch_step start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Disp.
apply(undo_driver_from_saved input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(saved_prefixes input ctxt s0 k cut D U P Seeds).
intros head x y At Pre On Run Ony Time Old.
destruct(continuing_live_bank input ctxt s0 k cut D U P Seeds Heads Meter Roll head x y At Pre On Run Ony Time)as(Open & Bank).
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D):mapped start)
(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Pre)))as Mx.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
destruct(frame_iteration_split (dec_clock x) y j (proj1 Mx) Run W)as[Step|(pc & u & b & n & Pc & Byte & Call & _ & End & _)].
- exact(saved_pop_active input ctxt s0 k cut head x y j D ltac:(unfold cut;lia) U P Seeds Heads Meter Roll At Pre On Run Ony Time Bank Step Old).
- exact(Disp head x y At Pre On Run Ony Time Old Open Bank pc u b Pc Byte Call End).
Qed.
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
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import lemmas.
Import Qa6k.
Import QN QbO QhP QQ QbL Qca Qlu QiH QfH Qc5 Qbf QaU Qac Qaox QaO QaF Qa4 Qa3z Qa2q Qag QbS Qee Qi0 QZ Qa6 QJ QG QaS Qb3 QgQ QaAZ Qak Qaa QeD Qab QbM QcW Qbz.
Import Qbbb QiE Qa7a QtG Qdy Qax Qae Qij Qdo Qav QaG QrZ.
Import QaZW Qaji QaBI Qa8Q Qa8R Qa5X Qa3d QtH QaUC QGa QLu QLm Qql QsJ QY Qdm QhB Qks QaGv Qfr QrG.
Import QaTf QdL QaP Qak0 QavM QMc QQx Qpr QqY QOf QaH Qas Qaq QdE.
Import QaOi QRY Q0h BBCopy QuL Q65.
Import QaK.
Import QbtI.
Open Scope N_scope.
Theorem undo_driver_after_reads input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_reads_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_from_dispatch input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
apply(saved_unbanked input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank pc u b site Pc Fetch Call End Mark Ext.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(reached_trans _ _ _ _ _ _ H(QeD.buffer_prefix_reached head x Pre))as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & W).
destruct(classic(cleanup_step(dec_clock x)y j))as[Step|Go].
{ exact(saved_pop_active input ctxt s0 k cut head x y j D ltac:(unfold cut;lia) U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(reached_iteration_dispatch _ _ (dec_clock x) y j pc(proj1 Mx)Iter Run W Go Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_clock_bound _ _ _ _(QeD.buffer_prefix_reached head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(open_receipt_heads_hold input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia) Open)as Live.
pose proof Bank as(ev & rec & tail & root & stack & Ex & Nest & Ch & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(C:current_chain x ev rec tail)by exact(conj Ev(conj Cur Ch)).
destruct(classic(plain_saved_byte b))as[Plain|Other].
- destruct(saved_plain_call input ctxt s0 k site u ev rec b D Mx Site Plain Fetch Fr Gap Ex Call)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
- destruct(N.eq_dec(w2n b)64)as[Hash|Other64].
2:{ pose proof(open_past_meter input ctxt s0 k (cut+1) D U1 P1 Seeds Heads Meter head H ltac:(lia) Open)as Past.
destruct(Past x Pre On ltac:(lia))as(base & n & (G0 & ev0 & rec0 & E & _ & Al & _) & Cap).
assert(Pay:payment_meter x).
{ split;[exists n;split;[exact G0|unfold spill_row_cap;lia]|].
intros child A;unfold active_child in A,E;rewrite E in A;injection A as <-;exact Al. }
destruct(runnable_or_cleanup _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(payment_ready_from_meter x site Pay eq_refl Ready)as(Copy & Store & _).
assert(Ts:cut<=clock site)by(change(cut<=clock x-1);lia).
exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64
(cut_dispatch_arenas start site cut M (declaration_base _ _ _ D) U P Site Ts) Copy Store). }
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & _ & _ & Journal).
destruct(Journal Pre Here site eq_refl)as((hp & old & fresh & warm & _ & _ & Max & B & T & F & Msg & EndHeap & Ptr & _) & _).
change(w2n heap_limit)with scratchStart in Max.
change(eval site frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hash in Fetch.
destruct(saved_hash_call input ctxt s0 k site u ev rec bs D Mx Site Fetch Fr Gap Ex Ptr ltac:(lia) Call)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import lemmas.
Import Qa6k.
Import QN QbO QhP QQ QbL Qca Qlu QiH QfH Qc5 Qbf QaU Qac Qaox QaO QaF Qa4 Qa3z Qa2q Qag QbS Qee Qi0 Qa6 QJ QG QaS Qb3 QgQ QaAZ Qak Qaa QeD Qab QbM QcW Qbz.
Import Qbbb QiE Qa7a QtG Qdy Qax Qae Qij Qdo Qav QaG QrZ.
Import QaZW Qaji QaBI Qa8Q Qa8R Qa5X Qa3d QtH QaUC QGa QLu QLm Qql QsJ Qdm QhB Qks QaGv Qfr QrG.
Import QaTf QdL QaP Qak0 QavM QMc QQx Qpr QqY QOf QaH Qas Qaq QdE.
Import QbtI QsK Qayv Qbj3 QMe Qro Qrn QHc QZ QaK QaOi QRY Q0h BBCopy QuL Q65 QY Qct QaWB QMB Qank Q5a.
Import QaXb.
Open Scope N_scope.
Theorem undo_driver_after_memory input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_memory_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_reads input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store.
destruct(saved_writer_or_memory site b Ext Other Other64 Copy Store)as[W|Test].
{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Ch & _ & _ & Buf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(C:current_chain x ev rec tail)by exact(conj Ev(conj Cur Ch)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
destruct(saved_memory_call input ctxt s0 k site u ev rec b D Mx Site Test Fetch Fr Gap Ex Buf Arena Call)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack C Nest eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import lemmas.
Import Qa6k.
Import QN QbO QhP QQ QbL Qca Qlu QiH QfH Qc5 Qbf QaU Qac Qaox QaO QaF Qa4 Qa3z Qa2q Qag QbS Qee Qi0 Qa6 QJ QG QaS Qb3 QgQ QaAZ Qak Qaa QeD Qab QbM QcW Qbz.
Import Qbbb QiE Qa7a QtG Qdy Qax Qae Qij Qdo Qav QaG QrZ.
Import QaZW Qaji QaBI Qa8Q Qa8R Qa5X Qa3d QtH QaUC QGa QLu QLm Qql QsJ Qdm QhB Qks QaGv Qfr QrG.
Import QaTf QdL QaP Qak0 QavM QMc QQx Qpr QqY QOf QaH Qas Qaq QdE.
Import QbtI QsK Qayv Qbj3 QMe Qro Qrn QHc QZ QaK QaOi QRY Q0h BBCopy QuL Q65 QY Qct QaWB QMB Qank Q5a.
Import QaXb Qar6 Qbce QiN Quc QdT Qdh QUe QkY Qbt.
Import Qce6.
Open Scope N_scope.
Theorem undo_driver_after_log input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_log_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_memory input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W.
destruct(classic(160<=w2n b<=164))as[Hit|OtherLog].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(C:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (( _ & Full) & _) & _).
destruct(Full ev rec tail C)as((l & X0) & _).
pose proof(xinv_data x site root stack ev rec tail l N eq_refl eq_refl X0)as X.
change(eval site frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch.
assert(Buf:placed_frame_buffer site ev)by exact Bf.
destruct(copy_cells site ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word site ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned site ev)as Al.
destruct(log_meter_dispatch start site u root stack ev rec tail l (w2n b) _ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(Bank & _).
apply(saved_words_transition x y site u ev rec tail root stack C N eq_refl End Bank).
intros i Choice;refine(log_slot_dispatch start site u root stack ev rec tail l (w2n b) _ _ _
M Site Hit Fetch Men N X Buf Arena H16 H64 Gas Al _ (proj2(short_saved_words ev rec i Fe Gap Choice)) Call).
unfold saved_slot;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]].
Qed.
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
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import lemmas.
Import Qa6k.
Import QhP QbL Qca Qlu QiH Qc5 Qbf Qaox Qa3z Qa2q QbS Qi0 Qa6 QaS Qb3 QgQ QaAZ Qaa QeD QbM Qbz.
Import Qbbb QiE Qa7a QtG Qdy Qax Qav QaG QrZ.
Import QaZW Qaji QaBI Qa8Q Qa8R Qa5X Qa3d QtH QaUC QGa QLu QLm Qql QsJ Qdm Qks QaGv Qfr QrG.
Import QaTf QdL QaP Qak0 QavM QMc QQx Qpr QqY QOf Qas QdE.
Import QbtI QsK Qayv Qbj3 QMe Qro Qrn QHc QaK QaOi QRY Q0h BBCopy QuL Q65 QaWB QMB Qank Q5a.
Import QaXb Qar6 Qbce Quc QdT Qdh QUe QkY Qbt.
Import Qce6 Qd9.
Import QOp QdU Qbp QaVx QJf QaOZ Qan4 QaEp QaRG QY QT QU Qee QfH QZ QKN Qa4 Qls Qavi Qa7 QO9 QaO Qac QVi Qmf QmR QEz Qa9 QaF Qqr Qaz Qbv Qjy.
Import Q7H Qb4m.
Import QlL Qamm Qbd4 QbWY QE3 QhB Qij Qdo QiN QBh Qvo QAe QaU Qaq Qct Qak Qts QSX QaE QlI QQ QcW QbO Qo6 Qab QJ Qg6 Qag Qafw Qb4R Qhl QiZ QaH QN Qam QG Qae.
Import QbwW.
Open Scope N_scope.
Theorem undo_driver_after_transient input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_transient_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_log input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog.
destruct(N.eq_dec(w2n b)93)as[Hit|Other93].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(C:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & L & _ & Past & Active & _).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & _ & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(Rt & _ & Before & After & _ & _ & _ & J & Cap).
change(eval site frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(saved_tstore_call input ctxt s0 k site u ev rec bs pl rows n bo arr tx log _ msg fence first
D Site Fetch Call Ex Fe Gap Rt Before After J Cap)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack C N eq_refl End Words Slots).
Qed.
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
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import lemmas.
Import Qa6k.
Import QN QbO QhP QQ QbL Qca Qlu QiH QfH Qc5 Qbf QaU Qac Qaox QaO QaF Qa4 Qa3z Qa2q Qag QbS Qee Qi0 Qa6 QJ QG QaS Qb3 QgQ QaAZ Qak Qaa QeD Qab QbM QcW Qbz.
Import Qbbb QiE Qa7a QtG Qdy Qax Qae Qij Qdo Qav QaG QrZ.
Import QaZW Qaji QaBI Qa8Q Qa8R Qa5X Qa3d QtH QaUC QGa QLu QLm Qql QsJ Qdm QhB Qks QaGv QrG.
Import QaTf QdL QaP Qak0 QMc QQx Qpr QqY QOf QaH Qas Qaq QdE.
Import QbtI QsK Qayv Qbj3 QMe Qro Qrn QHc QZ QaK QaOi QRY Q0h BBCopy QuL Q65 QY Qct QaWB QMB Qank Q5a.
Import QaXb Qar6 Qbce QiN Quc QdT Qdh QUe QkY Qbt.
Import QbwW QcFY QcFZ QaGY QPn Qjm QavM Qfr.
Import QbSQ.
Open Scope N_scope.
Theorem undo_driver_after_self input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_self_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_transient input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(QeD.buffer_prefix_reached head x Pre)))as Mx.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & Work).
destruct(saved_call_time (dec_clock x)y u pc j (proj1 Mx) Run Work Pc Call)as[Step|Ty].
{ exact(saved_pop_active input ctxt s0 k cut head x y j D ltac:(unfold cut;lia) U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
destruct(N.eq_dec(w2n b)71)as[Hit|Other71].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 ltac:(lia)). }
destruct Bank as(ev & rec & tail & root & stack & Ex & N & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(C:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_clock_bound _ _ _ _(QeD.buffer_prefix_reached head x Pre))as Bs.
change(clock x<=clock head)in Bs.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(open_saved_lookup input ctxt s0 k(cut+1)head D U1 P1 Seeds Heads H ltac:(lia) Open
(open_past_meter input ctxt s0 k(cut+1) D U1 P1 Seeds Heads Meter head H ltac:(lia) Open) x Pre On ltac:(lia) ev rec tail C)
as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & Ix & Target).
pose proof(lookup_indexes_frame x site _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(readable_target_frame bs tx msg fence first x site ev eq_refl Target)as T.
change(eval site frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite Hit in Fetch.
destruct(selfbalance_light input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia) Ex Bf Fe Gap Index T)as(Words & _).
apply(saved_words_transition x y site u ev rec tail root stack C N eq_refl End Words).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
exact(saved_self_cell input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first
D U P Site Fetch Call ltac:(lia) Ex Fe Gap Index T addr Clear (proj2(short_saved_words ev rec i Fe Gap Choice))
(saved_slot_apart site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN QJ QG QaU Qai Qap Qa7 QcW QqJ QjJ Qeg Qayv QfH QMy QlI QQ Qak Qab QEz Qafw QpU QaY Qaa Qag QaPO QbQy QV1 QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qak0 Qc5 Qaj Qac Qaox QiE QaTf Qax BBCopy QaK QuL QaXb QaAZ QhQ QLM QPw QEE QoT QbSQ Qdm Qum QiN Qts Qhl Qdc QiZ Qct QzT QbXs QZ Qaji Qij.
Import Qce7.
Open Scope N_scope.
Theorem undo_driver_after_accounts input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_account_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_self input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu.
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|NotAcc].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:state_frame site=state_frame x)by reflexivity.
pose proof L as((E & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:reserved_chain site bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(preserve_reservations_frame x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(relocated_segment (state_frame x)p ptr len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer site ev)by(change(placed_frame_buffer(state_frame site)ev);rewrite Eq;exact Bf).
pose proof(handles_from_core site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct(packet_account input ctxt s0 k site u (w2n b) cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Call ltac:(lia))as(Post & Obs & _).
apply(saved_words_transition x y site u ev rec tail root stack Chain Nest eq_refl End (conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(short_saved_words ev rec i Fe Gap Choice)as(Unt & Hand).
exact(saved_account_site input ctxt s0 k site u (w2n b) cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak addr
D Acc Site U P ltac:(lia) Floor Order Nest (executing_stack_floor site ev rec Ex)
(conj X(conj C(fun _ _=>eq_refl))) Handles (proj2 L) Clear Hand Unt (proj1 Clear)
(saved_slot_apart site ev rec addr _ Clear(conj Ex eq_refl)) Fetch Call).
Qed.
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
Import QN QJ QG QaU Qai Qap Qa7 QcW QqJ QjJ Qeg Qayv QfH QMy QlI QQ Qak Qab QEz Qafw QpU QaY Qaa Qag QaPO QbQy QV1 QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qak0 Qc5 Qaj Qac Qaox QiE QaTf Qax BBCopy QaK QuL QaXb QaAZ QhQ QLM QPw QEE QoT QbSQ Qdm Qum QiN Qts Qhl Qdc QiZ Qct QzT QbXs QZ Qaji Qij.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QpU QaXU QaZn Qamm QIH QhB Qij QiN Qap QaU QZ Qip QaK Qct Qak QlI QqJ QM0 QbDp QbDq Qeg QQ Qa7 QcW QbO QjJ Qo6 Qab Qai QJ Qac Qag Qb4S Qbnh QbMH Qhl QN QEz QG QgK.
Import Qce7 Qcoj QcF0 QaX3.
Import QbtJ.
Open Scope N_scope.
Theorem undo_driver_after_extcopy input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_ext_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_accounts input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc.
destruct(N.eq_dec(w2n b)60)as[Hit|Other60].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & _).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:state_frame site=state_frame x)by reflexivity.
pose proof L as((E & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof T as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:reserved_chain site bs tx msg fence first ((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & R & All).
exists owns;split;[exact(preserve_reservations_frame x site bs tx msg fence first Eq owns R)|].
intros p rx I ptr len Item;apply(All p rx I ptr len).
change(relocated_segment (state_frame x)p ptr len);rewrite <-Eq;exact Item. }
assert(Ba:placed_frame_buffer site ev)by(change(placed_frame_buffer(state_frame site)ev);rewrite Eq;exact Bf).
pose proof(handles_from_core site _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(packet_extcopy input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Call ltac:(lia))as(Post & Obs & _).
apply(saved_words_transition x y site u ev rec tail root stack Chain Nest eq_refl End (conj(proj1 Post)Obs)).
intros i Choice;set(addr:=(rec+n2w i)%w).
assert(Clear:saved_slot ev rec addr).
{ unfold saved_slot,addr;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
destruct(short_saved_words ev rec i Fe Gap Choice)as(Unt & Hand).
assert(Ne:forall j,j<=40 ->addr<>(ev+n2w j)%w).
{ intros j J EqA;apply(f_equal w2n)in EqA;pose proof(proj1(proj2 Fe))as Hi;change(w2n ev+280<=2965299200)in Hi.
destruct Clear as(_ & Top & _).
rewrite frame_slot_offset in EqA by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(saved_ext_site input ctxt s0 k site u cut root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first aa ak
D Copy Site U P Floor Order Nest X C Handles (proj2 L) Ba Fetch Call ltac:(lia) addr
(conj Clear(conj Unt(conj(proj1 Clear)(conj(Ne 32 ltac:(lia))(Ne 40 ltac:(lia)))))) Hand
(saved_slot_apart site ev rec addr _ Clear(conj Ex eq_refl))).
Qed.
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
Import QN QbO Qah QaU Qbb QiZ QPa QJ QT Qac Qa9 Qan Qpe Qbid QG Qdo Qaq Qeg Qai QA5 Qct BBCopy Qax QiE QY QQ Qak QE3 Qts Qab QaJq Qbv Qaz QSX Qdd QaO9 Qayv QZ Qaji Qij Qafw Qag Qvm Qaa QkY QQn QbmK QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qak0 Qc5 Qaj Qaox QaTf QaK QuL QaXb QaAZ QhQ QLM QPw QEE QoT QbtJ QcW Qdm Qum QiN Qqs QawT QalG.
Import QbwX.
Open Scope N_scope.
Theorem undo_driver_after_sload input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_load_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_extcopy input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60.
destruct(N.eq_dec(w2n b)84)as[Hit|Other84].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84). }
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & Storage).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:state_frame site=state_frame x)by reflexivity.
pose proof L as((E & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof(Storage x Hist On ltac:(lia) ev rec tail Chain)as Stored.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x site _ Eq Stored)as StorageSite.
destruct(receipt_load_from_owner input ctxt s0 k site ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site (proj2 L) (proj1 StorageSite))as(Head & _).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_load_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first aa ak
D Site Fetch Call Ex Fe Gap (proj2 L) U P ltac:(lia) Head Bf Copy Arena)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qbb QiZ QPa Qa9 Qan Qpe Qbid QG Qdo Qeg Qai QA5 Qct BBCopy Qak QE3 Qts Qab QaJq Qbv Qaz QSX Qdd QaO9 Qayv Qaji Qafw Qag Qvm Qaa QkY QQn QbmK QaS Qb3 QbB QaIf Qqp Qak0 Qaox QaTf QuL QaXb QaAZ QhQ QLM QPw QEE QoT QbtJ Qum QiN Qqs QawT QalG.
Import QbwX QZ9 Qol QiO QnI Qwi QaGv Qql QaZW.
Import QmQ QMy QBW Qdc Qapu Qa1X QfH QhB Qi0 QiE Qij Qip Qdm QaK QaG QcW QeH Qcu Qlj QqI Q2A Qsw Qks Ql3.
Import Qfr QJ QbM Qax Qby5 Qatj QgQ QaWB QMB QrG.
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
Import Qbf QmT.
Import QbIR.
Open Scope N_scope.
Theorem undo_driver_after_short input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
saved_long_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Rest.
apply(undo_driver_after_sload input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j & Work).
destruct(classic(cleanup_step(dec_clock x)y j))as[Step|Go].
{ exact(saved_pop_active input ctxt s0 k cut head x y j D ltac:(unfold cut;lia) U P Seeds Heads Meter Roll H Pre On Run Ony Time Bank Step Old). }
pose proof(long_output (dec_clock x)y u j pc (proj1 Ms) Run Work Go Pc Call)as Out.
destruct(classic(priced_stack_at site b))as[Price|No].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No
(payment_writer_short (dec_clock x)y j pc b Pc Fetch No W)). }
destruct Price as[Paid|Short].
{ destruct(payment_writer_exclusions _ W)as(J & Ji & _).
exfalso;exact(payment_unpriced_byte b Ext J Ji (fun E=>Other(or_intror(or_introl E))) Paid). }
destruct Bank as(ev & rec & tail & root & stack & Live0 & Nest & Spill & _).
pose proof(proj1 Live0)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(B:bank_words site u ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank site u ev rec b E Fetch Ms Fr Gap Live0 Call).
- change(active_child site ev)in Ev;unfold active_child in Active,Ev;rewrite Ev in Active;injection Active as <-.
exact(short_operand_dispatch_bank site u ev rec b Ms Fr Gap Live0 Test Fetch Call). }
apply(saved_words_transition x y site u ev rec tail root stack Chain Nest eq_refl End B).
intros i I;destruct(short_saved_words ev rec i Fr Gap I)as(A & C).
exact(proj2(short_keeps_headers site u ev rec b Short Fetch Ms Fr Gap(proj1 Live0)Call) _ A C).
Qed.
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
Import Qah Qbb QiZ QPa Qa9 Qan Qpe Qbid QG Qdo Qeg Qai QA5 Qct BBCopy Qak QE3 Qts Qab QaJq Qbv Qaz QSX Qdd QaO9 Qayv Qaji Qafw Qag Qvm Qaa QkY QQn QbmK QaS Qb3 QbB QaIf Qqp Qak0 Qaox QaTf QuL QaXb QaAZ QhQ QLM QPw QEE QoT QbtJ Qum QiN Qqs QawT QalG.
Import QbwX QZ9 Qol QiO QnI Qwi QaGv Qql QaZW.
Import QmQ QMy QBW Qdc Qapu Qa1X QfH QhB Qi0 QiE Qij Qip Qdm QaK QaG QcW QeH Qcu Qlj QqI Q2A Qsw Qks Ql3.
Import Qfr QJ QbM Qax Qby5 Qatj QgQ QaWB QMB QrG.
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
Import Qbf QmT.
Import QbIR QbSR Qzg QvG QbwW.
Import QvV QcF1.
Import QbYE.
Open Scope N_scope.
Theorem undo_driver_after_store input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
dispatch_ready 85 (store_memory cut) start cut ->saved_store_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Rest.
apply(undo_driver_after_short input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After.
destruct(N.eq_dec(w2n b)85)as[Hit|Other85].
2:{ exact(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85). }
destruct(payment_writer_exclusions _ W)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(Writes head x y j H Pre On Run Ony ltac:(lia) Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G)) NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & LL & _ & Past & Active & Storage).
destruct(Past x Pre On ltac:(lia))as(Hist & Here).
destruct(Active x Hist On ltac:(lia))as(_ & (Full & Floors & Own & _) & _ & Journal).
destruct(Journal Pre Here site eq_refl)as(_ & Floor & _ & _ & (e & rr & aa & ak & _ & _ & _ & L) & Core & _).
pose proof(proj1(packet_owner_reserved start x bs tx msg fence first Full Floors Own))as Res.
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
assert(Eq:state_frame site=state_frame x)by reflexivity.
pose proof L as((E & _ ) & T & _).
pose proof(proj1(proj1(proj1 X)))as A.
unfold active_child in E,A;rewrite A in E;injection E as <-.
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_store_dispatch input ctxt s0 k cut site u ev rec bs pl rows n bo arr tx log _ msg fence first tail l aa ak
D Site Fetch Call X Fe Gap (proj2 L) U P ltac:(lia) (Cells ev rec Ex Fe Gap) Bf)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
Theorem undo_driver_from_launches input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
dispatch_ready 85 (store_memory cut) start cut ->dispatch_ready 255 destruct_fields start cut ->saved_launch_left start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Rest.
apply(undo_driver_after_store input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Other85.
destruct(N.eq_dec(w2n b)255)as[Hit|Other255].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _).
clear -W OtherLog Other93 Other71 NotAcc Other60 Other84 Other85 Other255.
unfold saved_writers in W;cbn [List.In] in W|-*;intuition lia. }
destruct(payment_writer_exclusions _ W)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(Destroy head x y j H Pre On Run Ony ltac:(lia) Bank Work pc u b After Go N1 N2
(fun G=>Skip(proj1 G)) NK Pc Site Call Out Fetch Hit)as Cells.
destruct Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(saved_delete_dispatch input ctxt s0 k site u ev rec cut D U P Site Fetch Call ltac:(lia)
(Cells ev rec Ex Fe Gap) Bf Fe Gap)as(Words & Slots).
exact(saved_words_transition x y site u ev rec tail root stack Chain Nest eq_refl End Words Slots).
Qed.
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
Import Qah Qbb QPa Qa9 Qan Qpe Qbid Qdo Qeg QA5 Qct BBCopy QE3 Qts QaJq Qbv Qaz QSX Qdd QaO9 Qayv Qaji Qafw Qag Qvm QkY QQn QbmK Qak0 Qaox QaTf QuL QaXb QbtJ Qum QiN Qqs QawT QalG.
Import QbwX QZ9 Qol QiO QnI Qwi Qql QaZW.
Import QmQ QMy QBW Qdc Qapu Qa1X QfH QhB Qi0 QiE Qij Qip Qdm QaK QcW QeH Qcu Qlj QqI Q2A Qsw Qks Ql3.
Import Qfr Qax Qby5 Qatj QaWB QMB QrG.
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB Qdj QaC QaI Qba.
Import QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QG9 Qcs.
Import Qe6 QbQ.
Import QLk QaZ.
Import QmT.
Import QbIR QbSR Qzg QvG QbwW.
Import QbYE Qa7u QQJ QQ1 Qbcj QbSN QbD QaG QDD QcY Qqm QiZ QvV QaQ.
Import QN QG QJ QaS Qb3 QbB QbM Qbf QaIf Qqp QgQ Qc5 Qaj QaU Qac QaAZ Qai QhQ QLM QPw QEE QoT Qa7G Qab Qaa QeD QQ Qak QaO QaF QaGv.
Import lemmas.
Import Qa6k.
Import QN QbO QhP QQ QbL Qca Qlu QiH QfH Qc5 Qbf QaU Qac Qaox QaO QaF Qa4 Qa3z Qa2q Qag QbS Qee Qi0 QZ Qa6 QJ QG QaS Qb3 QgQ QaAZ Qak Qaa QeD Qab QbM QcW Qbz.
Import Qbbb QiE Qa7a QtG Qdy Qaq Qax Qae Qij Qdo Qav QaG QrZ.
Import QaZW Qaji QaBI Qa8Q Qa8R Qa5X Qa3d QtH QaUC QGa QLu QLm Qql QsJ QY Qdm QhB Qks QaGv Qfr QrG.
Import QaOs.
Open Scope N_scope.
Theorem undo_driver_from_publications input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let cut:=lower+1 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start(cut+1) ->inflight_heads start(cut+1) ->later_meter start(cut+1) ->
rollback_heads_from start cut ->rollback_heads_from start(cut+1) ->
dispatch_ready 85 (store_memory cut) start cut ->dispatch_ready 255 destruct_fields start cut ->launch_storage_ready start cut ->saved_publications start cut ->undo_driver_heads start cut.
Proof.
intros D start cut U P Seeds Heads Meter Layout Roll Writes Destroy Ready Rest.
apply(undo_driver_from_launches input ctxt s0 k lower D U P Seeds Heads Meter Layout Roll Writes Destroy).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind.
pose proof Bank as(ev & rec & tail & root & stack & Ex & Nest & Spill & _ & _ & Bf & _).
pose proof(proj1 Ex)as(Ev & Cur & _).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
pose proof Live as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & _).
destruct(Ready head bs pl rows n bo arr tx log buf msg fence first
(fun z=>exists owns,runtime_tables_owning z bs tx msg fence first owns /\receipt_root_query head msg owns)
H (fun _ A=>A))as(_ & _ & _ & Route & _).
pose proof(proj2(Route x y j Pre On Run Ony ltac:(lia) Bank Work pc u b Pc Site Fetch Call Go Out No W Kind Arena ev rec tail root stack Chain Ex Nest Bf))as Result.
exact(published_transition start cut x y site u ev rec tail root stack Chain Nest eq_refl End Result
(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result)).
Qed.
End QdIY.

Module QcHM.
Import QT QJ QaFj QcHK.

Import QbSU.
Import Qaoq.
Import QFI Qas7 Qbk8 QLM.
Import Qb5W.
Import Qbbc QaBM Qa2r.
Import QaR5.
Import QbEl Qasd QbYG QA6 QbeA QbYF QaJB.

Import QbSW.
Import QbYI Qb5X.
Import QaNC QaJ9 QVk.
Import Qanw QF7 QatW.
Import QQJ Qol QPc QNt.
Import Qagn QNu.
Import QbYJ Qs7.
Import QbSY QbSO QaBU QbDr QEE Qage.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QoZ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QnY QzU QkC QoT QkF Qb1 Qxq QzB Qoo QJC QAK QA5 QvK QaP QeD QJF QSA QgS QvV Qdk QIf Q1s QZX QbSV Qbbe QBK QVk QZY QawV QLM Qmd QaG2 Qaj6 Q35 QbNs Q1D QUh Qav4 QbEm Q5X Qajo QoB Qai Qow Qjz QjI QhK Qt6 QJ QhQ QAz QlN QdE QeS Qaa QN QRM QAQ QV4 QMt Qun QB8 QG Qqp QvG Qy3 QOU QoZ Qzg QqT QtL Q1O QbSY Qnb QMr Qkv.
Import QEA QAJ QkY Qv4 QxB QSK QrB QdL.
Import QasO.
Import QPw QYT.
Import Qb51 Qcfc Qcp3.
Import QbtL Qcp4 Qcp6 Qcp7 Qcp8 Qcp9 Qa9p Qcqa Qcff.
Import QUg QPc QaOs.
Import QCc QcHL QdIY.
Open Scope N_scope.
Lemma undo_driver_at_later_cut input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
later_history start(lower+1) ->rollback_heads_above start lower ->
payment_light_sites start(lower+1) ->selected_transfer_targets start(lower+1) ->
all_creation103 start(lower+1) ->memory_outside_range start(lower+1) ->lower+1<=clock start ->undo_driver_heads start (lower+1).
Proof.
intros D start U P Hist (Warm & Roll & _) Light Paid Cr Memory.
intro In.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
destruct(proj2 Hist (lower+1) ltac:(lia) Up Pp)as(((_ & _ & Meter) & Sites) & _ & NextRoll & _).
destruct(Sites In)as((Seeds & _) & _ & _ & Heads & _).
pose proof Light as(_ & _ & Destroy & _ & _ & Writes & Core).
pose proof(payment_launches input ctxt s0 k (lower+1) D U P Warm Core Paid Cr)as Launch.
pose proof(payment_dispatch4 input ctxt s0 k (lower+1) D U P Warm Light Paid Cr Memory)as Dispatch.
exact(undo_driver_from_publications input ctxt s0 k lower D U P Seeds Heads Meter Roll NextRoll Writes Destroy
(launch_storage_ready_at input ctxt s0 k (lower+1) D U P Warm Paid Cr Launch Dispatch)
(publications_all input ctxt s0 k (lower+1) D U P Seeds Heads Meter)).
Qed.

Lemma meter_history_undo_driver input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
meter_steps start ->meter_history start ->
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->lower+1<=clock start ->undo_driver_heads start (lower+1).
Proof.
intros D start Steps (T & Full).
pose proof(fun cut U P=>conj(proj1(proj1(Full cut U P)))(proj2(Full cut U P)))as Joint.
intros U P.
destruct(Steps lower U P)as((Core & Se & _) & Sender & Create & Self & Transient & Storage & _ & Logs & Destruct & Writes).
pose proof(later_history_of start(lower+1)(conj T Full))as HistL.
specialize(Core HistL);specialize(Sender HistL);specialize(Create HistL);specialize(Self HistL);specialize(Transient HistL);specialize(Storage HistL);specialize(Logs HistL);specialize(Destruct HistL);specialize(Writes HistL).
pose proof(conj Logs(conj Destruct Writes))as Other.
pose proof(proj1(proj1(Joint lower U P)))as StepsAt.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
assert(Paid:selected_transfer_targets start(lower+1)).
{ exact(sender_rows_warm input ctxt s0 k lower D U P (proj1(proj2(Full lower U P))) Core Sender). }
exact(undo_driver_at_later_cut input ctxt s0 k lower D U P HistL (proj2(Full lower U P))
(conj Self(conj Logs(conj Destruct(conj Transient(conj Storage(conj Writes Core)))))) Paid Create (proj1(proj2(proj1(Joint lower U P))))).
Qed.



Import Qaoq.
Import Qas7.
Import Qasd.

Import QLM Qs7 Qnb.
Import Qagn QNu Qanw QF7 QatW.
Import QEE Qage.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq QzB Qoo QgS Qmd QoB Qai Qow Qjz QjI QhK Qt6 QJ QhQ QAz QlN QeS QMt QB8 Qy3 Qzg QqT QtL QYT.
Import QvV QMr QJF QAQ QvG QA5 QAK QzU.
Import QasO.
Import QaP QPw QCc QZi Qnb Qaa QN.
Import Qaxk Qayn Qax6 Qax5.
Import Qbiw Qbld QaVZ QbeB Qble QbcJ.
Import Qaeg QA6 Qbbf QbeC Qa9r Qa9t Qaox QasA QaIh QaU3 Qary Qa6m Q1D Qaib QbB Qbf QbM QaS Qb3.
Import QbgC.
Import Qa3C.
Import Qa9p Qol Qun.
Import QMi.
Import Qb6j.
Import QcqU.
Import QrX Qsc.
Import QFz Qvz Qany.
Import Qav QdE Qfb Qdk.
Theorem covered_undo_driver_heads:covered_starts(fun _ _ s0 k=>1<=k -> undo_driver_heads (set_clock k s0) 1).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
destruct(sites_closed input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)
as(Sites & Steps & Later & Arrays & Merge).
assert(Metered:QCc.meter_steps(set_clock k s0)).
{ intros lower U P;destruct(Steps lower U P)as(Core & Sender & Create & Self & Transient & Storage & Paid & Other).
refine((conj Core(conj Sender(conj Create(conj Self(conj Transient(conj Storage(conj _ Other)))))))).
intros Seeds Prior Meter Tr Au;destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
apply(count_returns_from_payment input ctxt s0 k (lower+1+1) D U1 P1).
refine(metered_payment_by_cut input ctxt s0 k D _ lower U P Seeds Prior Meter Tr Au).
intros cut Uc Pc;destruct(Steps cut Uc Pc)as(_ & _ & _ & _ & _ & _ & Pay & _).
exact Pay.
}
pose proof(derive_meter_history input ctxt s0 k D Metered)as History.

destruct(covered_facts input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good)as(M & Sites0 & _).
pose proof(declaration_base _ _ _ D)as Bs.
destruct(checked_pair_order (set_clock k s0) M Bs(live_saved_pairs_sound _ (proj1 M) Sites0))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
exact(meter_history_undo_driver input ctxt s0 k 0 D Metered History U1 P1).
Qed.
End QcHM.

Module QcHN.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import QaGu Qa41 QaUA Q4Z Qi3 QbX Qay Qdb QaV Qh8 QaM QaI Q4f Qab QaC Qag QaG Qam Qaf Qaq QQ Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import Qa9 QzM Qdv QlX QY Qan QT QU.
Import Qa4u QHO QaK Qac QJ.
Import Qdc QtX QHq.

Import QI3 QjA Qnu Ql7 Qmy Qaj QN Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qak0 QZK QEE Qqo Qbbj Qbbk Qalf Qfu QeS QcW Qqp Qip Quc QgQ QiN QeD QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ Qai QbJ Qbf Qdm QdL.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 

Import Qa9A Qc4Q Qb6O QbSP Qip Qbqw QcZ QtT.

Import Qcf6 QcHL QaFj.
Theorem finish_undo input ctxt s0 k (fin:T):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start 1 ->undo_driver_heads start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->
unpaired_releases_from QG.entry_call start(0+1) ->saved_pair_words QG.entry_call start(0+1) ->
live_union_heads start ->stopped_union_heads start ->
reached QG.entry_call start Qc1.finish_body fin ->2<=clock fin ->reached_budget Qc1.finish_body fin (function_body guestFn_state_restore) undo_price.
Proof.
intros D start Heads Price (r & z & Top & Ztime) U P Live Stop Fin Fclk.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj1 M)as C.
destruct(finish_iteration_origin start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(buffer_prefix_reached head pre Prefix))as Loop.
destruct(frame_loop_enter pre On)as(w & G & Nz & Tick).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(route_reaches _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(path_clock_bound _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=guest_table)by exact(proj1 Mp).
assert(Hi:forall a,w2n heap_limit<=w2n a ->memory fin a=memory pre a)
by(intros a A;exact(timed_epilogue_high_at_prefix input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(finish_entry_cursor_key _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(finish_entry_current_key _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(done_word head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0 & rec0 & _ & Cur0 & Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(driver_record_floor input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo & Up).
destruct(reached_finish_kind start fin rec0 C Fin(eq_trans Kc Cur0))as(kd & Kd & Nk).
unfold gas_cell in Kd,Tag;rewrite Hi in Kd by(change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as <-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank & (_ & Full)).
pose proof Bank as Bank0.
destruct Bank as(child & rec & tail & root & stack & Ex & N & Ch & Lc & Pk & PB & fp & Fm & Buf).
pose proof(proj1 Ex)as(Ev & Cur & _).
pose proof(executing_stack_floor _ _ _ Ex)as Rlo.
pose proof(proj1(nested_frame_geometry _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo & FcHi & _);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:active_child fin child)by(unfold active_child;rewrite Ke;exact Ev).
destruct(reached_finish_kind start fin rec C Fin CurF)as(kd & Kd & Nk).
assert(KdP:gas_cell pre rec 16=panSem.Word kd).
{ unfold gas_cell in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by lia;lia. }
assert(K:gas_cell pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(bank_start_facts pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & _ & _ & _ & _ & _ & G0 & _ & Fp & Gp0 & Gp1 & Sc & _).
assert(Chain:current_chain pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(exact_site _ _ Route)as(ep0 & ->).
destruct(evaluate(Qc1.finish_body,fin))as[rr zz]eqn:Run.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact Ready.
Qed.
End QcHN.

Module QdIZ.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qi3 Qdb QaM QaI Q4f Qab QaC Qag QaG Qam Qaq Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import QzM Qdv QlX.
Import Qa4u QHO QaK Qac.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqo Qbbj Qfu QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QaVZ QCc Qak0 QZK QEE Qagn QN QT QJ QbX QU QQ QY QeD Qqp QcG QadR QaF QaO Qai Qa41 Qaf Qaa Q2s Qbn Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z Qnu QaV Qay Qao Qa9 Qbf QdL.
Import Qany Qbt5 QbZD Qcf6 QaLJ QcZ.
Import QcHM QaFj QcHN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem undo_inside_finish:budget_inside Qc1.finish_body (function_body guestFn_state_restore) undo_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(covered_map _ _ _(covered_both _ _ covered_undo_driver_heads(covered_both _ _ covered_setup(covered_both _ _ loop_head_storage(covered_both _ _ covered_facts covered_histories))))).
intros input ctxt s0 k (Price & D & Open & Facts & Meter & _) (result & last & Top & _ & Ztime) fin LF.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as Bs.
destruct(checked_pair_order (set_clock k s0) M Bs(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:driver_roots_from start(0+1))
by(intros q Late R;exact(payment_root_at_timed_exited input ctxt s0 k (0+1)D (setter_tables_next _ _ Setters)
(proj1(completed_authorizations_up start 0(0+1) ltac:(lia) Auth)) (Tr _ U1 P1) U1 P1 q ltac:(lia)R)).
assert(Roots2:driver_roots_from start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(creation_heads_from_receipt input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(finish_facts_next input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:live_union_heads start).
{ intros head pre Hd Px On Late Op.
pose proof(path_clock_bound _ _ _ _(QeD.buffer_prefix_reached head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:stopped_union_heads start).
{ intros head pre Hd Px On Late Dn;exact(stopped_head_first input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(evaluate(Qc1.finish_body,fin))as[rr zz]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(path_clock_bound _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).

exact(finish_undo input ctxt s0 k fin D Heads1 (Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top (N.le_trans 2 3 _ ltac:(lia) Ztime)))) U1 P1 Lv St LF Late).
Qed.
End QdIZ.

Module QcHO.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qi3 Qdb QaM QaI Q4f Qab QaC Qag QaG Qam Qaq Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import QzM Qdv QlX.
Import Qa4u QHO QaK Qac.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqo Qbbj Qfu QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ QbJ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QCc Qak0 QZK QEE Qagn QN QT QJ QbX QU QQ QY QeD QcG QadR QaF QaO Qai Qa41 Qaf Qaa Q2s Qbn Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z Qnu QaV Qay Qao Qa9 Qbf QdL.
Import Qany Qbt5 QbZD Qcf6 QaLJ QcZ.
Import QcHM QaFj QcHN.
Import Qb5T QaVZ QtJ Qqp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition dirty_payment(start: state 64 HostMemory.HostMemory):=forall head pre child,
reached QG.entry_call start driver head ->Qb3.driver_prefix head pre ->enters_loop frame_guard pre=true ->
2<=clock pre ->active_child(dec_clock pre)child ->~unchanged_epilogue_entry(dec_clock pre) ->
live_replay_data(dec_clock pre)child.
Theorem all_dirty:covered_starts(fun _ _ s0 k=>dirty_payment(set_clock k s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ loop_head_storage(covered_both _ _ covered_facts covered_histories)))).
intros input ctxt s0 k (D & Open & Facts & Meter & _) head pre child At Pre On Time Ev Need.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as Bs.
destruct(checked_pair_order (set_clock k s0) M Bs(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:driver_roots_from start(0+1))
by(intros q Late R;exact(payment_root_at_timed_exited input ctxt s0 k (0+1)D (setter_tables_next _ _ Setters)
(proj1(completed_authorizations_up start 0(0+1) ltac:(lia) Auth)) (Tr _ U1 P1) U1 P1 q ltac:(lia)R)).

pose proof(path_clock_bound _ _ _ _(QeD.buffer_prefix_reached head pre Pre))as Bd.
change(clock pre<=clock head)in Bd.
destruct(classic(done_word head))as[Done|Live].
- destruct(stopped_head_first input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 At Done Pre On ltac:(lia))as(Root & ->).
change(2<=clock head)in Time.
set(cut:=clock head-2).
assert(Bound:cut<=clock start)by(unfold cut;pose proof(path_clock_bound _ _ _ _ At);lia).
assert(Higher:unpaired_releases_from QG.entry_call start(cut+1) /\saved_pair_words QG.entry_call start(cut+1)).
{ split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia) A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia) X Y). }
exact(proj2(meter_replay_heads input ctxt s0 k cut D Meter Bound(proj1 Higher)(proj2 Higher))head child At ltac:(unfold cut;lia) Done Root Ev Need).
- destruct(receipt_head_state start head pre 2 (Open head At ltac:(lia) Live)Pre On Time)
as(_ & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & frames & floor & J & Bounds & St & _).
exact(live_data_from_receipt_head _ bs pl rows n bo arr tx log buf msg fence first frames floor child J Bounds St Ev).
Qed.
End QcHO.

Module Qcru.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QDQ Qmt Qeg QgU QDn Qok Qrk QpI Qcu QaH.
Import Qkr.
Import QbX QaV Qck QbN Qb3.
Import Qtw.

Import Qqo QKT Qf7 Qu9.
Import Qg1 Qe6 Qc5.

Import Qan Qay Qa0 QcU QKi Qc1 QeW QHI QbJ.
Definition epi_edges:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_first].
Example epi_route:unique_route epi_edges (invokes_name(strlit "frame_epilogue")) frame_iteration Qg1.epilogue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epi_frame {F}(iter site:state 64 F):
code iter=guest_table ->follows_route epi_edges frame_iteration iter Qg1.epilogue_call site ->
state_frame site=state_frame iter.
Proof.

intros Code(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & _ & ->).
assert(S1:s1=before_selection iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Eq:site=mid)by(inversion E5;reflexivity).
assert(NotZero:~has_word mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w), Eq:(if _ then _ else _)=_ |- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as <-;discriminate Eq end. }
destruct(source_work_total statement_steps frame_step_select(before_selection iter))as(j & W).
destruct(frame_step_selection _ _ j Step W)as[(_ & Same & _)|(pc & u & n & _ & Call & N & Last & _)].
- rewrite Eq;exact Same.
- exfalso;apply NotZero;rewrite Last.
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection iter)pc) u n Code Call N);unfold frame_call_state,before_selection;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold leave_local,has_word;cbn[set_var set_locals locals res_var];repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End Qcru.

Module Qc4T.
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
Import SourceSemantics Parameters.
Import asm.
Import Qaw QiF QaCg QaFJ Q7W Qacz QWi QabM QabN Q0B Q0Q Qdc QmN Qas QY QT QU QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QiL QQ Qbz QJ Qac Qag QaEE Q1r QaFS QaPe Q6P QYP QaP7 QaQ3 Qhl QkV QN QbD QhV Qdp.
Import Parameters.
Import SourceSemantics.
Import Qcrt QaFj Qa6n Qf4.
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
Import QFS QbjP Qca0 QKA QWi QFm QpX Qdc QmN Qas QY QT QU QJs Q2N QxK QOa QKI QaFC QZ Qaq QaK Ql7 QaE QiL QQ Qac QkV QN Qad Qao Qau.
Import Qan QcHI QcHJ Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiy Qb6 QT Qd6 QcB Qay QiC QbR QhL Qbc QiJ QcH QQ QcM Qat QgZ Qev Qaf QJ QN QjU QFL QG Qiu Qae.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQl Qd9 Qav Qbl Qap Qak QQ Qai QcQ QJ QHq Qba1 Qa3x QrQ QN QG Qaz QdJ.
Import QRw QabY Q4m QaIb QaMO QdB QaQ Qam QU Qdc Qhu.
Import QT Qdp.
Import Qad Qae Qab.
Import SourceSemantics Parameters.
Import panProps.
Import QbR7 QbMU QaAW.
Import HostMemory.
Import Qad4.
Import Lia.
Import Qa7J Q90 Q6P Qr0 Qcv QaIh Qaa.
Import Qa6n QaGr Qa7C Qaz8 QbX Qay QpF Qsq Qaq Qd9 Qan QJ Qac QQ.
Import Qb5 QMd Q0q QaFf.
Import QaK Qaj QaSM QcHO Qcru QEE Qb3 QbM QaTl Qcrs QiL QtJ.
Import QaS QbB QaFj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma unmodified_credit (s:T) w: mapped s ->has_word s(strlit "snap")w ->
FLOOKUP(globals s)journal_key=Some(ValWord w) ->
work_at s (function_body guestFn_state_restore) undo_price.
Proof.
intros M Snap J r t k E N W.
pose proof(restore_work s t r k M E N W)as L.
assert(Zero:journal_remaining s=0).
{ unfold journal_remaining,has_word in *;rewrite J,Snap;cbn[ValWord];lia. }
rewrite Zero,N.mul_0_r in L;eapply N.le_trans;[exact L|unfold undo_price,journal_quote;lia].
Qed.
Lemma choose_epilogue (start head pre en y:T) flag w:
dirty_payment start ->reached QG.entry_call start driver head ->
Qb3.driver_prefix head pre ->enters_loop frame_guard pre=true ->2<=clock pre ->
mapped en ->state_frame en=state_frame(dec_clock pre) ->state_frame y=state_frame en ->
eval en(gas_load(strlit "ev")160)=Some(ValWord flag) ->flag<>n2w 0 ->
eval en restore_arg=Some(ValWord w) ->has_word y(strlit "snap")w ->
work_at y (function_body guestFn_state_restore) undo_price.
Proof.
intros Dirty At Prefix On Late M Eq Entry Flag NZ Snap Hw.
assert(My:mapped y)by(change(mapped(state_frame y));rewrite Entry;exact M).
destruct(classic(FLOOKUP(globals y)journal_key=Some(ValWord w)))as[Same|Diff].
{ exact(unmodified_credit y w My Hw Same). }
change(eval(state_frame en)(gas_load(strlit "ev")160)=Some(ValWord flag))in Flag.
change(eval(state_frame en)restore_arg=Some(ValWord w))in Snap.
rewrite Eq in Flag,Snap.
assert(Child:exists child,active_child(dec_clock pre)child).
{ unfold active_child. change(eval pre(gas_load(strlit "ev")160)=Some(ValWord flag))in Flag.
unfold gas_load,gas_addr in Flag;cbn[eval extra.OPT_MMAP]in Flag.
change(globals(dec_clock pre))with(globals pre).
destruct(FLOOKUP(globals pre)(strlit "ev"))as[[[child]| |]|];try(exists child;reflexivity);try discriminate Flag.
}
destruct Child as(child & Ev).
assert(Need:~unchanged_epilogue_entry(dec_clock pre)).
{ intros[No|(v & SnapshotRead & J)].
- change(eval(state_frame(dec_clock pre))(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)))in No;rewrite Flag in No;injection No as H;exact(NZ H).
- change(eval(state_frame(dec_clock pre))restore_arg=Some(ValWord v))in SnapshotRead.
rewrite Snap in SnapshotRead;injection SnapshotRead as <-;apply Diff;rewrite(f_equal(@globals _ _)(eq_trans Entry Eq):globals y=globals(dec_clock pre));exact J. }
destruct(Dirty head pre child At Prefix On Late Ev Need)as(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Geo & Live & _).
refine(live_entry_credit (dec_clock pre) y _ _ (eq_trans Entry Eq)).
- change(mapped(state_frame(dec_clock pre)));rewrite <-Eq;exact M.
- exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;auto.
Qed.
End Qc4T.

Module QdI0.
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
Import SourceSemantics Parameters.
Import asm.
Import Qaw QiF QaCg QaFJ Q7W Qacz QWi QabM QabN Q0B Q0Q Qdc QmN Qas QY QT QU QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QiL QQ Qbz QJ Qac Qag QaEE Q1r QaFS QaPe Q6P QYP QaP7 QaQ3 Qhl QkV QN QbD QhV Qdp.
Import Parameters.
Import SourceSemantics.
Import Qcrt QaFj Qa6n Qf4.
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
Import QFS QbjP Qca0 QKA QWi QFm QpX Qdc QmN Qas QY QT QU QJs Q2N QxK QOa QKI QaFC QZ Qaq QaK Ql7 QaE QiL QQ Qac QkV QN Qad Qao Qau.
Import Qan QcHI QcHJ Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiy Qb6 QT Qd6 QcB Qay QiC QbR QhL Qbc QiJ QcH QQ QcM Qat QgZ Qev Qaf QJ QN QjU QFL QG Qiu Qae.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQl Qd9 Qav Qbl Qap Qak QQ Qai QcQ QJ QHq Qba1 Qa3x QrQ QN QG Qaz QdJ.
Import QRw QabY Q4m QaIb QaMO QdB QaQ Qam QU Qdc Qhu.
Import QT Qdp.
Import Qad Qae Qab.
Import SourceSemantics Parameters.
Import panProps.
Import QbR7 QbMU QaAW.
Import HostMemory.
Import Qad4.
Import Lia.
Import Qa7J Q90 Q6P Qr0 Qcv QaIh Qaa.
Import Qa6n QaGr Qa7C Qaz8 QbX Qay QpF Qsq Qaq Qd9 Qan QJ Qac QQ.
Import Qb5 QMd Q0q QaFf.
Import QaK Qaj QaSM QcHO Qcru QEE Qb3 QbM QaTl Qcrs QiL QtJ.
Import QaS QbB QaFj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qh8 Qc4T.
Local Definition restore_body_mark (p:prog 64):=match p with
|Seq(While(Cmp _ (Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n")
|_=>false end.
Local Definition restore_fn (f:funname):=bool_decide(f=strlit "state_restore").
Local Example unique_restore_decl:List.forallb(declaration_origin restore_body_mark restore_fn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example restore_parents:List.forallb(excluded_entry(disallowed_parent restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qb5 QMd Q0q QaFf.
Local Definition epi_members:=Eval vm_compute in grow_preparation 24(source_callees (function_body guestFn_frame_epilogue)).
Local Example epi_scope:
List.forallb(excluded_entry restore_mark (member_name epi_members))(functions guestAst)=true /\
List.forallb(excluded_entry(fun _=>false)(member_name epi_members))(functions guestAst)=true /\
excludes_site(fun _=>false)(member_name epi_members)(function_body guestFn_frame_epilogue)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem epilogue_restores (start head pre en:T):
dirty_payment start ->reached QG.entry_call start driver head ->
Qb3.driver_prefix head pre ->enters_loop frame_guard pre=true ->2<=clock pre ->
mapped en ->state_frame en=state_frame(dec_clock pre) ->
reached_budget (function_body guestFn_frame_epilogue) en (function_body guestFn_state_restore) undo_price.
Proof.
intros Dirty Begin Prefix On Late M Eq x r t k Path Mx.
destruct(reached_incoming _ _ _ unique_restore_decl restore_parents (function_body guestFn_frame_epilogue) en x _ (proj1 M)
ltac:(vm_compute;reflexivity) eq_refl Path eq_refl)
as(p & u & At & Edge & [Bad|(f & args & ls & rt & Fn & Here & Call & ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mark:restore_mark p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct epi_scope as(A & C & B).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ A C B (proj1 M) At Mark)as Lex.
destruct(epilogue_restore_call en u p _ args Lex Here)as(-> & _ & -> & flag & Ev & Nz).
destruct(epilogue_restore_entry en _ ls rt(proj1 M)Call)as(w & Snap & _ & Hw & Entry).
exact(choose_epilogue start head pre en _ flag w Dirty Begin Prefix On Late M Eq Entry Ev Nz Snap Hw r t k).
Qed.
End QdI0.

Module QdI1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QDQ Qmt Qeg QgU QDn Qok Qrk QpI Qcu QaH.
Import Qkr.
Import QbX QaV Qck QbN Qb3.
Import Qtw.
Import Qan Qay Qa0 QcU QKi Qc1 QeW QHI QbJ.
Import Qg1 Qcru.
Definition concrete_epi_header(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual _ _) (Call _ f _) _) _=>bool_decide(f=strlit "state_restore")|_=>false end.
Example concrete_epi_calls:origins_checked concrete_epi_header no_origin (message_named(strlit "frame_epilogue")) /\
excludes_site(disallowed_parent concrete_epi_header no_origin)(fun _=>true)QG.entry_call=true /\route_sites(strlit "frame_epilogue")=[Qg1.epilogue_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Theorem epi_iteration_origin {F}(start fin:state 64 F):
code start=guest_table ->reached QG.entry_call start (function_body guestFn_frame_epilogue) fin ->
exists head pre site,reached QG.entry_call start driver head /\driver_prefix head pre /\enters_loop frame_guard pre=true /\
follows_route epi_edges frame_iteration (dec_clock pre) Qg1.epilogue_call site /\child_run Qg1.epilogue_call site (function_body guestFn_frame_epilogue) fin /\state_frame fin=state_frame site.
Proof.
intros C At;destruct concrete_epi_calls as((D & P) & Initial & Only).
destruct(reached_incoming _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p & site & Visit & Edge & [Bad|(fn & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold message_named in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "frame_epilogue")p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(reached_selected (invokes_name(strlit "frame_epilogue")) QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(route_sites(strlit "frame_epilogue")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ start site epi_route C Visit)as(iter & Hit & Follow).
destruct(reached_iteration_prefix start iter C Hit)as(head & pre & Begin & Prefix & On & ->).
exists head,pre,site;auto 9.
Qed.
End QdI1.

Module QaQn.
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
Import QKA Qacz QadN QaoI QFm QpX Q0B QaWL Qas Qc1 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagH QaCO QwX QaDY Qhu Qaa Qbk.
Import QbH QaAq QaxW QmN Qhv QnM QbU Qq7 Q1J Qni Qam QDH Qae.
Import Qaw Q8H QFS QaIJ Qdc Q89 Qavf QAf Qzs QU Qac Qay4 QaH QqI.
Import QY QT QQ QS6 Qab QJ QaY Qag Qaom QabX QN Qdp.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUE Qik QT QMw Qanh Qd9 QaE QQ QJ QaCn QaDZ QaD0 QaD1 QabX QS0 QaH QN QG Qaz Qw7 Qdp.
Import QaJ.
Import words alignment.
Import QaxW Q89 QaE Qa0Y Qhu Qhq Qj3 Qad.
Import Qac3.
Import Qaom Qdc.
Import QacB QjH Qrf Qaz.
Import Qaxg Qd9 Qab QaP QdIS QdIZ.
Import Qaw QbH QY QT QU Qc1 Qap QZ Qaq QaK QQ QJ QaY QU1 QaLt QabX Qhl Qaa QaH QN Qam QG Qbk Qdp Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFS QjH QaZz QR4 Qjm QxX Q89 QIl Qrf Qja QcZ QaHo QLb Qa0X Qhr Qdp.
Import QcP Qa8 Qd1.
Import QaBH Qfw.
Import QaDk QAc Qhq QaGh QaAk QaRD Qwp Qrh.
Import QOZ.
Import QaY.
Import Qfq.
Import Qai QeB QfV QfN.
Import QN QT QJ QaL Qdx Qce Qea Qeo Qch QcL QbA Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Import Qcn.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn0 ProtectedGlobal Qah.
Import QLB Qwo QIQ Qcf Qlw Qb0.
Import Qaq Qf7 QazQ QbE.
Import QBZ Qanh Qab QqZ.
Import QaY4.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0E.
Import panSem.
Import Qas Qdq QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpq.
Import Q1V QqZ Qf7 Qc6 Qaut QqE Qg6 Qaq QbE.
Import QG Qai QaCe QFu QPi QFD Qbi QaQ QOE Qb6 Qauy Qd1 Qb0 QaX Qap Qcb Qan QgZ QbN QZ Qar.
Import QaY8 QaoV QaZq QaZr QLD Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QMK Q6f Qj3 Qacu.
Import QaJT.
Import QaDY Qaom QaCn Qac3 QaD1 QaD0 QaDZ Qaxg QacB QaZF QarS Qrf Qja QaXS QaDk QOZ QaAk QaZk QaBH QBZ QaCe QaWF QaXL QIu Qf7 Qbe QaCa QcP QaAq Qfw Qa7 QsH Qcy QR4 Qk6 QLb.
Import Qaw QiF Q8H QlL QaCg QaFJ Q7W QaSU Qacz QWi QaDr QagH QabM QabN Q0B Q0Q Qdc QmN Q29 QNw QgQ Qas Qc6 QY QT QU Q1X QJs Qd9 Q2N QxK QOa QjA Qc1 Qr0 QZ Qaq QpP Qdm QaK Ql7 QRc QiL QQ QqZ Qbz QJ Qac Qag QaEE QaTZ Q7Z Q1r QaFS QaPe QHq Qaql QwX Q6P QYP QaP7 QaQ3 Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdp Qae.
Import Qaa Qab QkV QEE QahD.
Import QaZV QaGu.
Import QaOl Qa03 Qrh Qv0 Qrx QjH Q89 QaY Qa9 Qah6 QKA QabX Qbv QaoI.

Import QaGu QaUA Qi3 Qdb QaM QaI Q4f QaC Qag QaG Qam Qaq Qft Qah Qcm Qad QKt QYl QadK QtK QzS QFH QEP.
Import QxA QdR.
Import QzM Qdv QlX.
Import Qa4u QHO QaK Qac.
Import Qdc QtX QHq.

Import QI3 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAb QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqo Qbbj Qfu QeS QcW Qip Quc QgQ QiN QbM QbB QaS Qb3 QaAv QazF Qax0 Qwv QR2 Qaoa Qsd Qij QIx QyL QaGn Q9X QqZ Qdm.
Import QPp QOX Qalf QQX Qajp Qbbk Qa9A QrX Qsc Qvz QFz Qwz QCc Qak0 QZK QEE Qagn QN QT QJ QbX QU QQ QY QeD QcG QadR QaF QaO Qai Qa41 Qaf Qaa Q2s Qbn Qan Qfb Qav Qa6t Qdk Qt6 QA6 Qaeg QdE Qh8 Q4Z Qnu QaV Qay Qao Qa9 Qbf QdL.
Import Qany Qbt5 QbZD Qcf6 QaLJ QcZ.
Import QcHM QaFj QcHN.
Import Qb5T QaVZ QtJ Qqp.
Import Qc4T QdI0 QcHO QdI1 Qcru QbJ Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem undo_inside_epi:budget_inside (function_body guestFn_frame_epilogue) (function_body guestFn_state_restore) undo_price.
Proof.
refine(budget_inside_late 3 _ _ _ _).
refine(covered_map _ _ _(covered_both _ _ all_dirty covered_facts)).
intros input ctxt s0 k (Dirty & Facts) (result & last & Top & _ & Ztime) en Here.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
set(start:=set_clock k s0)in *.
pose proof(proj1 M:code start=guest_table)as C.
destruct(epi_iteration_origin start en C Here)as(head & pre & site & Begin & Prefix & On & Follow & Edge & Eq).
pose proof(route_reaches _ _ _ _ _ Follow)as V.
assert(Ci:code(dec_clock pre)=guest_table).
{ pose proof(path_code _ _ C _ _ Begin)as Ch.
exact(path_code _ _ Ch _ _ (QeD.buffer_prefix_reached head pre Prefix)). }
pose proof(epi_frame _ _ Ci Follow)as Frame.
destruct(evaluate(function_body guestFn_frame_epilogue,en))as[rr zz]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Top E)as End.
pose proof(path_clock_bound _ _ _ _ V)as Hi.
pose proof(child_clock_bound _ _ _ _ Edge)as Hi2.
assert(Late:2<=clock pre)by(pose proof(evaluate_clock _ _ _ _ E);cbn[dec_clock set_clock clock]in Hi;lia).
exact(epilogue_restores start head pre en Dirty Begin Prefix On Late (path_mapped _ _ _ _ M Here) (eq_trans Eq Frame)).
Qed.
Theorem undo_inside_rounds:budget_inside frame_iteration (function_body guestFn_state_restore) undo_price.
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_facts (covered_both _ _ undo_inside_finish undo_inside_epi))).
intros input ctxt s0 k (Facts & F & E) s At en r t j Inside.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(round_restore_route s en(path_code _ _ (proj1 M:code (set_clock k s0)=guest_table) _ _ At)Inside)as(b & u & [-> | -> ] & Hit & Call).
- exact(F u (reached_trans _ _ _ _ _ _ At Hit) en r t j Call).
- exact(E u (reached_trans _ _ _ _ _ _ At Hit) en r t j Call).
Qed.
End QaQn.

Module QaQo.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QW4 Qi3 Qbxl QG1.
Import QaJE QaLJ.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QU QaB Qc5 Qe6 QLk QaZ Qaq5 QaK2 QXN.
Import QatZ QaLH QaJE Qaxl.
Import Qavo.
Import Qav9.
Import QaPt QaFj.
Open Scope N_scope.
Definition restore_given:=List.app new_given [(strlit "state_restore",undo_price)].
Definition revert_exit_flat:N:=728171465123324778.
Lemma revert_exit_checked:is_some (exit_cost (upper_map restore_given)) revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) restore_given ->
returns_paid round_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok round_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.
End QaQo.

Module QaXm.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44.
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
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLk QaZ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import Qv3 Q44 QauZ.
Import QU QaB Qc5 Qe6 QLk QaZ Qaq5 QaK2 QXN.
Import QatZ QaLH QaJE Qaxl.
Import Qavo.
Import Qav9 Qawa Qajp Qany.
Import QaQm QaPt Qapi QaLJ.
Import QaFj QaQn QaQo.
Import QaLI.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Lemma hot_rate_lift {F} root (start:state 64 F) p n:
floor_ok p=true ->returns_paid witness_rate root start p n ->
returns_paid lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(floor_room p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root (start:state 64 F):
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
List.Forall (rate_holds lean_rate root start) hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D (proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 create_plan (hot_rows++round_rates lean_rate m).
Lemma split_cost {F} root (start:state 64 F) m R n:
(forall f args out,known m sharp_rows f args=Some out ->reached_row root start f args out) ->
List.Forall (rate_holds lean_rate root start) R ->
paid_split lean_rate m R split_all=Some n ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(known_case s (strlit "op") split_all eq_refl)as(a & Ia & Kn).
destruct(most_paid (paid_range lean_rate m R) split_all n a C Ia)as(j & Q & Le).
unfold paid_range in Q.
destruct(walk_ok lean_rate _ sharp_loops R root start A
(loops_hold root start) B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=upper_map marked_given in paid_split lean_rate m (split_rows m) split_all.

Definition mark_flat:N:=3939428576834312937.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root (start:state 64 F) gs q:
(let m:=upper_map gs in paid_split lean_rate m (split_rows m) split_all=Some q) ->
List.Forall (given_on root start) gs ->
paid_env witness_rate root start (QKP.rate_of hot_layers) ->
returns_paid lean_rate root start (function_body guestFn_op_dispatch) q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _ (rows_hold _ _ _ G) _ Check).
unfold split_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(rates_hold _ _ _ _ G)].
Qed.
Definition exit_rows m:=fold_rates lean_rate (known m sharp_rows) sharp_loops 200 exit_plan [].
Definition exit_cost m:=walk lean_rate (known m sharp_rows) sharp_loops (exit_rows m) 200 [] frame_finish_select.

Definition lower_given:=List.app restore_given [(strlit "destroy_storage",marked_price)].
Lemma revert_exit_checked:is_some (exit_cost (upper_map lower_given)) revert_exit_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque normal_quote_using upper_map normal_lookup frame_finish_select walk known sharp_loops.
Lemma revert_exit_paid {F} root (start:state 64 F):
List.Forall (given_on root start) lower_given ->
returns_paid lean_rate root start frame_finish_select revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ sharp_loops _ root start (rows_hold _ _ _ G)
(loops_hold root start) _ 200%nat _ [] _ s (is_some_eq _ _ revert_exit_checked) At M H _).
- unfold exit_rows;apply fold_rates_ok;[exact(rows_hold _ _ _ G)|apply loops_hold|constructor].
- intros x a v A;discriminate A.
Qed.

Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price ->given_in_rounds round_given ->covered_paid lean_rate frame_iteration revert_exit.
Proof.
intros Sm Given;refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ Given (covered_both _ _ Sm scratch_inside_rounds)) (covered_both _ _ hot_environment (covered_both _ _ logs_in_rounds undo_inside_rounds)))).
intros input ctxt s0 k ((G & Site & Union) & E & Logs & Undo) s At M H.
specialize(G s At).
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:paid_env witness_rate frame_iteration s (QKP.rate_of hot_layers)).
{ intros f ps body rt n D Q;exact(paid_inside _ _ _ _ _ _ _ At (E f ps body rt n D Q)). }
assert(P:paid_env lean_rate frame_iteration s (QKP.rate_of [(dispatch_name,mark_flat)])).
{ apply paid_env_put.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite dispatch_decl in D;injection D as _ <- _;exact(marked_dispatch _ _ marked_given mark_flat mark_checked Gm B). }

pose proof(upper_env _ _ _ Gm)as Env.
assert(GU:List.Forall (given_on frame_iteration s) scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(given_one _ _ "htab_union_into" _ _ _ (Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall (given_on frame_iteration s) new_given).
{ constructor;[|exact G].
refine(given_one _ _ "incorporate_child_on_success" merge_prefix scratch_merge_flat _ (scratch_merge_reached _ _ GU (Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall (given_on frame_iteration s) restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall (given_on frame_iteration s) lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached frame_iteration s (Seq frame_step_select frame_finish_select) (before_selection s)).
{ refine(reached_child _ _ _ _ _ _ (reached_root _ _) (QJ.dec_run (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select) s (ValWord(n2w 0)) eq_refl eq_refl)). }
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+(mark_select+5)) eq_refl _).
refine(exclusive_sequence _ s mark_select revert_exit_flat _ (proj1 M) M H (N.le_refl _) _ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _ (reached_child _ _ _ _ _ _ Sq (seq_left_run _ _ _)) M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u (reached_child _ _ _ _ _ _ Sq (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hu).
Qed.
End QaXm.

Module Qbua.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
 
 
Definition pair_mark (p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark pre_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(excluded_entry pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s pre_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=guest_table ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->calls_here c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(first_named_call pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F) name:evaluate(nullary_leaf name,s)=(None,t) ->False.
Proof.
unfold nullary_leaf;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s)) as [[o|] u];[discriminate|].
rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name (s u:state 64 F):evaluate(If(pre_guard i)(nullary_leaf name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s (pre_guard i)) as [[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn [evaluate_body];congruence].
Qed.
Fixpoint last_free p (plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name (s x:state 64 F) c a:lreach(nullary_leaf name)s c x ->calls_here c check_name a ->x=s.
Proof.
intros L Here;unfold nullary_leaf in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(first_lchild _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p (plan:pre_plan p):last_free p plan=true ->forall (s x:state 64 F) c a,lreach p s c x ->calls_here c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn [last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(no_call_reach _ _ _ _ _ _ L Here Free).
- unfold pre_arm in L;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(first_lchild _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(no_call_reach _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ pre_route=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match pre_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=guest_table ->reached pre_pair s pre_pair e ->e=s.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(child_code _ _ _ _ C Edge)as Cu.
destruct pre_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(excluded_reach pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=guest_table ->frame_values s ->pairs_ok pre_body s.
Proof.
intros C V;refine(pairs_lexical [check_name] pre_body s C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ pre_route route_free _ _ _ _ L Here)as ->.
assert(b=pre_pair)as -> by(rewrite(Qdb.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _ (C:code(set_locals ls(dec_clock s))=guest_table) In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End Qbua.

Module Qc4U.
Import Qaqn QaGo QTR QgL QaoZ.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qk6 QjH Qatx Qatk QWh Qahp Qave QauR Qu2 QR4 Qjm QxX Qdc QTY QEY QfL Qas QT Qym QU QalT Qap QaU Qak QIl QQ QcZ Qto Qp6 Qab Qai QJ Qde Qac Qag Qaqm Qatz Qv9 Qsq QGx Qpq Qaa QN Qam Qhr QG Qaz.
Import QaDv Qiq Qah Qbb QjM QcJ Qcb QhY Qhe Qwt Qbr QaV.
Import Qbn3.
Import Qbt Qan QbnZ Qblt Qc5 Qbf Qe6 QbD QhV QaM Qaf.
Open Scope N_scope.
Import QH2 QzE Qar.
Import QJ QFK QGe QeL QdO Qapy Qaad Qawx QPp.
Import Base Classical.
Import Qay Qaad QPp QayP QaBv Qajq QaOx QeL.
Import Qa9 Qan Qa4 QbC QQ QN Qc1 QY QaK QU Qac.
Import QbnZ Qbt3.
Import QaU Qe6 Qbf Qc5 QbZm.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation dispatcher:=(function_body guestFn_op_dispatch).
Local Opaque evaluate guest_table guestAst.
 
Lemma left_none {F}(a b:prog 64)(s:state 64 F):fst(evaluate(Seq a b,s))=None ->fst(evaluate(a,s))=None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u];[exact E|reflexivity].
Qed.
Theorem completed_opcode {F} f k(h x t:state 64 F)c args b ls rt:evaluate(frame_iteration,h)=(None,t) ->round_check f k=true ->code h=guest_table ->
reached frame_iteration h c x ->calls_here c f args ->QJ.entry_call x f args b ls rt ->
exists pc,let s:=frame_call_state(before_selection h)pc in
reached frame_iteration h frame_dispatch_call s /\fst(evaluate(frame_dispatch_call,s))=None /\eval h stop_test=Some(ValWord(n2w 0)) /\
eval s frame_opcode_fetch=Some(ValWord(n2w k)) /\reached frame_dispatch_call s b(set_locals ls(dec_clock x)) /\
state_frame(set_locals ls(dec_clock x))=state_frame s.
Proof.
intros Run Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
assert(Dead:forall p,(match p with panLang.Assign _ _ _=>true|_=>false end)=true ->excludes_site(invokes f)no_dispatch p=true)by(intros [];try discriminate;reflexivity).
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0 & V0 & R0 & F0 & P0).
injection V0 as <-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1 & G1 & I1 & F1 & P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,F1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2 & _ & I2 & F2 & P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,F2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc & Pc & I3 & F3 & P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3 & _ & I4 & F4 & P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,F4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er & Er & I5 & F5 & P6).
injection Er as <-.
exists pc;cbv zeta.
change(reached frame_dispatch_call(frame_call_state(before_selection h)pc)c x)in I5.
set(s:=frame_call_state(before_selection h)pc)in *.
assert(Cs:code s=guest_table)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
assert(Whole:fst(evaluate(frame_dispatch_call,s))=None).
{ change(fst(evaluate(frame_dispatch_call,s)))with(fst(evaluate(frame_dispatch_call,frame_call_state(before_selection h)pc)));refine(eq_trans(eq_sym F5)_);refine(eq_trans(eq_sym F4)_);refine(eq_trans(eq_sym F3)_);refine(eq_trans(eq_sym F2)_);refine(eq_trans(eq_sym F1)_).
refine(left_none _ _ _ _);refine(eq_trans(eq_sym F0)_).
exact(f_equal fst Run). }
split;[exact Site|split;[exact Whole|split;[exact G1|]]].
assert(Nm:invokes f frame_dispatch_call=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0 & l0 & r0 & E0 & Hit & P7).
pose proof(Qdb.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s frame_opcode_fetch)as[val|]eqn:Fetch;[|discriminate Args];injection Args as <-.
destruct(byte_word _ _ _ Fetch)as(w & ->).
assert(Op:has_word(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk & Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(entry_reached _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
Lemma spendable_below_weight {F}(s:state 64 F)ev n:active_child s ev ->gas_potential s n ->spendable s ev<n.
Proof.
intros Active(child & rec & chain & E & C & Spill & ->);unfold active_child in Active;rewrite Active in E;injection E as <-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail & ->);unfold spendable;change(cell_nat s ev 64+cell_nat s ev 192<cell_nat s ev 64+cell_nat s ev 192+1+runnable_bit s ev rec+chain_weight s tail);lia.
Qed.
End Qc4U.

Module Qc4V.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qmf Qwz QBu QrX Qsc Qvz QFz QVW.
Import Qase QaAB Qanc Qarz QalZ QasP Qdy QE1 Qtw Qauq Q35.
Import QMi Qdk Qfb Qax QTo Qks Qi0 QbD QaBu Qpk QaDB.
Import Qaph QaD9 QaEa QaF0 Qap8 QUj QQX.






Import QrB Qsc QFz QaDC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Theorem metered_heads:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall head x,reached QG.entry_call start (function_body guestFn_run_frames)head ->Qb3.driver_prefix head x ->enters_loop frame_guard x=true ->2<=clock x ->metered_head x).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts covered_histories))).
intros input ctxt s0 k (D & Facts & Meter & _);cbv zeta;intros head x Hd Pre On Late.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(_ & Checked & _).
pose proof(raised_premises input ctxt s0 k D Meter Checked)as Prem.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
exact(proj1(Above head Hd x Pre On ltac:(lia))).
Qed.
End Qc4V.

Module Qb6Q.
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
Import QbL1 Qu7 QlT Qtm QY QT Qk1 QadV QU QZ Qbhe Qth Q9O QaL Qcv MessageFields Qat Qr1 Qbz Qp7 QqP QJ Qac Qa5 QN Qll Qbs QeC Qqe.
Import QakR Qbb7.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

 
Lemma size_argument {F}(s:state 64 F) vs ls rt n:
has_word s(strlit "in_size")n ->
extra.OPT_MMAP(eval s)binding_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock s))(strlit "data_n")n.
Proof.
intros Arg Args Look.
cbn [binding_actuals List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
End Qb6Q.

Module Qb6R.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbua Qrw Qpm Qa4 QasV Qbt Qbp Qag.
Local Opaque evaluate guest_table guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->calls_here site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->finish_or_error o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example entry_checked:forallb(excluded_entry run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->calls_here site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true) by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct entry_checked as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->gas_cell en msg 96=panSem.Word n ->
gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(lreach_reached _ _ _ _ L)as At;pose proof(path_code _ _ C _ _ At)as Cx.
assert(b=pre_body)as -> by(rewrite(Qdb.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold gas_cell in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=guest_table ->
(forall p,reached start_body entry prologue p ->state_frame p=state_frame entry ->pairs_ok prologue p) ->pairs_ok start_body entry.
Proof.
intros C All.
refine(pairs_lexical [strlit "frame_prologue"] start_body entry C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qdb.entry_body x _ _ _ _ _(path_code _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qb6R.

Module Qcrv.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbua Qrw Qpm Qa4 QasV Qbt Qbp Qag.
Local Opaque evaluate guest_table guestAst.
Import Qb6R QJn Qaru Qazi QqF QUE QSz Qjm.
Local Opaque evaluate guest_table guestAst.
 
Theorem transfer_cells input ctxt s0 k lower (entry en:S) cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start start_body entry ->late_run lower start_body entry ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->readable_start_mode entry child cr msg ->
reached start_body entry prologue en ->state_frame en=state_frame entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(start_body,entry)))).
{ destruct(evaluate(start_body,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(readable_paid_prologue_word input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(reached_trans _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:active_child en child)by(change(active_child(state_frame en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:fresh_logs_above en child(cr+n2w 103)%w).
{ apply(fresh_log_fields_memory_frame entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->calls_here site(strlit "emit_transfer_log")args ->fresh_logs_above x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(fresh_log_fields_memory_frame en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(returning_prologue_prefix_cell input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(creation_emitter_record input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia) High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more (z p:S)m child:=exists entry cr,reached open_target z start_body entry /\reached start_body entry prologue p /\state_frame p=state_frame entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child(cr+n2w 103)%w /\
gas_cell p child 64=gas_cell z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached open_target z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical [strlit "frame_start"] open_target z (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Em) Fr
ltac:(rewrite Ge;exact Ev) ltac:(rewrite Ge;exact Cur) ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=start_body)by(rewrite(Qdb.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(state_frame p=state_frame x)in Ep.
 
assert(Gas:gas_cell x child 64=gas_cell z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:continuation_word op)by(exists rec;rewrite Ge;exact Cur).
pose proof(returned_frame_open_length op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(load_cell_word op m 120)Open)as Length.
destruct(frame_open_message_memory op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(load_cell_word op m 120)Length(load_cell_word op m 40)(load_cell_word op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
unfold gas_cell at 1;rewrite Keep.
- change(gas_cell opened child 64=gas_cell z m 40);rewrite G64,<-(load_cell_word op m 40);unfold gas_cell;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp) _ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(state_frame p));rewrite Ep;exact Mx|].
split;[unfold active_child;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold gas_cell;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold heap_ptr_at;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(fresh_log_fields_memory_frame x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold gas_cell at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem open_site_pairs ws kb X input ctxt s0 k lower (z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start open_target z ->late_run lower open_target z ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
gas_cell z m 16=panSem.Word sender ->gas_cell z m 32=panSem.Word recipient ->
readable_key bs tx msg fence first z sender ->readable_key bs tx msg fence first z recipient ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok open_target z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R (Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:indexed_transfer_tables op bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold memory_globals;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop)) Open G ltac:(rewrite Me;exact Lower) Top)as(Switch & Te & J).
assert(Pass:preserves_reservations z p bs tx msg fence first).
{ exact(preserve_reservations_trans z op p _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:pinned_bundle cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(world_bundle cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(reached_trans _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(indexed_transfer_tables_same_data p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@memory_globals _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold gas_cell;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,readable_key bs tx msg fence first z key ->readable_key bs tx msg fence first entry key).
{ intros key K0;apply(readable_key_keep p entry);[intros Ow;apply owning_state_frame;exact(eq_sym Ep)|exact(readable_key_keep z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold active_child;rewrite <-Eg;exact Act) Fc ltac:(unfold gas_cell;rewrite <-Eme;exact Link) Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a [->|[->| ->]];apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End Qcrv.

Module Qcrw.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qdd QeL Qev QOu Qzt QaPd QaQ Qam Qaz.
Import Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qbk QTR QgL Qaz1 QaxC Qaz2 QaFN Qacd QM9.
Import Qas Qd6 Qo9 QbL QaE QbS QQU Qde Qax1 Qalc.
Import QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QaR Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT QaoZ.
Import Qaf QnL QaW QnT Qan QaI QaC Qa9 QGx QX8 Q66 Q0P.
Import Qax QaF2 Qa9G QPp Qajq Qbb7 Qtm Qk1 QadV Qbhe.
Import Qth QaL Qcv MessageFields Qat Qbz Qa5 QeC Qa6 QaF QaO Qqj Qg0.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm Qdc.
Import QfL QY Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import Qbg QaK Qak QIl Qrf Qpe QcZ Qab Qakw Qai QJ Qac.
Import Qalo Qaa QqI Qqc Qhr QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ Qa9F Qo2 QmZ Qll QaM QlT Qu7 Qqe.
Import QlQ QkV QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH.
Import Qqn QakR QasG Qp7 QqP QaXk.

Import QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH Qqn QakR QasG Qp7 QqP.
Import QbJm.
Import Qb6Q QbWI QbL1 QbOm QaXk Qbt8 Qbua Qb6R Qcrv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(function_body guestFn_start_child).
Local Abbreviation message_site:=Qth.child_msg_site.
Theorem generic_slots (s x:S)c a ev empty:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach begin_generic s c x ->calls_here c(strlit "start_child")a ->
exists v,reached begin_generic s message_site v /\lreach message_site v c x /\same_slots call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off [144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in L;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N2)|].
assert(Local:has_word y0(strlit "empty")empty) by(unfold y0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame y0 y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qhf.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as Du.
change(lreach(Seq depth_test (snd depth_parts))u c x)in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N1)|].
destruct(success_depth_test _ _ Guard) as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du (seq_right_run _ _ _ _ Guard))as Dr.
change(reached begin_generic s(snd depth_parts)u)in Dr;rewrite S1 in L4,Dr.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr (dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=guest_table)by exact(path_code _ _ Code _ _ Dt).
destruct(lexical_marker w0 x (strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr") _ c a (strlit "start_child") C0 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=guest_table)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x (strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr") _ c a (strlit "start_child") C1 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key clear_at_call=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(framed_sound key clear_at_call Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes (v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->frame_record ev ->
lreach message_site v c x ->calls_here c(strlit "start_child")a ->
forall g0 n0,has_word v(strlit "gas")g0 ->has_word v(strlit "in_size")n0 ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 40=panSem.Word g0 /\gas_cell x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(lreach_reached _ _ _ _ L)as Visit.
unfold Qth.child_msg_site,begin_generic in L;rewrite actual_child_binding in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(child_message_globals en t fp sp val (proj1 M) Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(forwarded_argument v vs ls rt g0 G0 Args Fn)as G1.
pose proof(size_argument v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold has_word in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(constructed_child_endowment en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_payload_fields en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=guest_table ->has_word e(strlit "kind")(n2w 1) ->
(reached child_body e open_target(ordinary_entry e) ->pairs_ok open_target(ordinary_entry e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical [strlit "frame_start"] child_body e C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(calls_one_here _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(skip_create_prelude e K))in Run;injection Run as <-.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ In) Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs (g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->
(forall z m,reached begin_generic g open_target z ->generic_open g z m ev rec ->gas_cell z m 40=panSem.Word gas ->gas_cell z m 96=panSem.Word size ->pairs_ok open_target z) ->
pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical [strlit "start_child"] begin_generic g (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2) ltac:(rewrite Gv2;exact Ev) ltac:(rewrite Gv2;exact Sp) ltac:(rewrite Gv2;exact Fp) ltac:(exact(proj1(proj2(proj2(proj2 Ord))))) Side Fr Lv2 Here gas size
ltac:(unfold has_word;rewrite Slots2 by(left;reflexivity);exact Gas) ltac:(unfold has_word;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev) ltac:(rewrite Gv;exact Sp) ltac:(rewrite Gv;exact Fp) Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold has_word in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rv(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz) _ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(ordinary_entry e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(ordinary_entry e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(ordinary_entry e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ce|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold has_word,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold has_word;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply ordinary_aligned_cell;rewrite <-(proj2 Mx);exact Dm0. }
unfold ordered_arenas;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(quiet_arguments_at_binding g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold has_word;rewrite Slots by(unfold transfer_keys;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context (cacheTag:storage_pin).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower (g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start begin_generic g ->late_run lower begin_generic g ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
pinned_bundle cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok begin_generic g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep) C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(reached_domain _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal) Cs Cr
(readable_key_keep g z _ _ _ _ _ sender Pass Sender)(readable_key_keep g z _ _ _ _ _ recipient Pass Recipient) C96 C40 Fit Cap).
Qed.
End Pins.
End Qcrw.

Module Qcrx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qa1 Qso Qlm Qm3 QR9 Qhm.
Import QaM Qut QgB.
Import QuR QaZ QaB.
Import QST QaT.
Import Qazc.
Import backend_common.
Import QaLa Qda Qat Qba.
Import QnU Qkd.
Import QnF Q7M.
Local Opaque guest_table evaluate.
Import Qod Qa39 QaWn Qag QY QaK Qaq Qc0 Qbz QaC QhG.
Import Qa0o Ql1 Qlc Qe5 QUU.
Local Opaque endpoint_pricing.
Import QbLH QaJJ QaA QaI Qaj Qcu.
Import QbUP Qb07 Qa5w QcQ3.
 
Lemma price_growth cur d fee:
memory_price_words((cur+d)/32)=memory_price_words(cur/32)+fee ->cur mod 32=0 ->d mod 32=0 ->3*d<=32*fee.
Proof.
intros Price A B.
pose proof(N.div_mod cur 32 ltac:(discriminate))as C;rewrite A in C.
pose proof(N.div_mod d 32 ltac:(discriminate))as D;rewrite B in D.
set(w:=cur/32)in *;set(v:=d/32)in *.
replace((cur+d)/32)with(w+v)in Price by(rewrite C,D;replace(32*w+0+(32*v+0))with((w+v)*32)by lia;now rewrite N.div_mul by discriminate).
unfold memory_price_words in Price.
pose proof(N.div_le_mono(w*w)((w+v)*(w+v))512 ltac:(discriminate) ltac:(nia)).
lia.
Qed.
Theorem joint_growth {F}(s t:state 64 F)ev cur fee delta gas:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n fee<=gas ->gas<=200000000 ->3*w2n delta<=32*w2n fee.
Proof.
intros M Fr Ev Len Roof Al Run Paid Budget.
assert(Fin:fee<>gas_ceiling_word)by(intro E;subst fee;change(w2n gas_ceiling_word)with 18446744073709551615 in Paid;lia).
destruct(bound_marginal_quote _ _ _ _ _ _ _ M Run)as(f & x & m & u & Mm & Dm & Lm & Tail & X & AX & FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=gas_ceiling_word))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved & q & Read & B & _).
assert(Em:active_child m ev)by(unfold active_child;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:gas_cell m ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(frame_slot 32)=Some saved)in Read;rewrite(frame_slot_read m ev 32 cur Em (scalar_frame_access m ev 32 Mm Fr ltac:(lia)eq_refl) LenM)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Sv:has_word entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(stored_word entry v _ _ _ _ (gas_address_eval entry _ ev 32 Em) W First)))as Cell.
destruct(store_keeps_bindings _ _ _ _ First)as(Lv & Gv).
assert(EvV:active_child v ev)by(unfold active_child;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(bound_marginal_quote _ _ _ _ _ _ _ (mapped_preserved _ entry _ _ First Mm) After)as(g & y & m2 & u2 & Mm2 & D2 & Lm2 & Rest2 & Y & AY & SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest2)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _) _,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=gas_ceiling_word))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply returned_expression in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as <- <-.
assert(NZ:g<>gas_ceiling_word)by(intro Eq;assert(T:bool_decide(g=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>gas_ceiling_word)by(intro Eq;assert(T:bool_decide(f=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px & Fx).
destruct(SecondPrice ev (cur+x)%w Fr EvV Cell Align NZ)as(Py & Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
rewrite Add in Py;rewrite Dsum,Fsum.
apply(price_growth (w2n cur)(w2n x+w2n y)(w2n f+w2n g));[rewrite N.add_assoc,Py,Px;lia|exact Al|].
rewrite <-Dsum;exact Axy.
Qed.
End Qcrx.

Module Qcf7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbCK Qlc QY QT Qbye Q4F Qaq QaK QhH Qby7 QaL QQ Q4R Qe5 Qat QclD Qa5w Qa0o QaJJ QJ Qac Qag Ql1 QN QeC.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque guest_table evaluate.
Local Opaque endpoint_pricing.
Import Ql1 QaJJ QcwZ QbQA Qaae QbHj QcaP QaM Qcrx QaL.
 
Theorem paid_region_size {F} cc(s t:state 64 F)ev gas cur key tail rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=30000002 ->
gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate((transfer_quote_region cc key tail),s)=(Some(panSem.Return rv),t) ->
exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(call_value i j k l) /\w2n(saturated_operand i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z (reached_root (transfer_quote_region cc key tail) s) E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",quad_shape);(strlit "n1",quad_shape);(strlit "s2",quad_shape);(strlit "n2",quad_shape)],(expansion_cost,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(a1 & b1 & c1 & d1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(i1 & j1 & k1 & l1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(quote_two_size entry z value C Body)as(f & delta & -> & Limit).
pose proof(combined_quote_data entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(warm_lookup_data_frame st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:memory_globals u=memory_globals s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:gas_cell u ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(paid_call_memory cc u last ev gas f delta tail rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm) Eu Gu Cap2 Qu Region)as(Fin & Paid).

assert(Afford:w2n f<=30000002)by lia.
pose proof(joint_growth entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia) ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(cost2_covers entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia) eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover & _).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
Theorem quiet_region_size {F} (s t:state 64 F)ev gas cur key tail rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 64=panSem.Word gas ->w2n gas<=30000002 ->
gas_cell s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(handler_quote_region key tail,s)=(Some(panSem.Return rv),t) ->
exists i j k l,FLOOKUP(locals s)(strlit "in_size")=Some(call_value i j k l) /\w2n(saturated_operand i j k l)<=2^32.
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;assert(Cap2:w2n gas<=200000000)by lia;pose proof(proj1 M)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z (reached_root (handler_quote_region key tail) s) E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",quad_shape);(strlit "n1",quad_shape);(strlit "s2",quad_shape);(strlit "n2",quad_shape)],(expansion_cost,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Off:FLOOKUP(locals s)(strlit "in_start")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(a1 & b1 & c1 & d1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "in_size")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(i1 & j1 & k1 & l1 & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,quad_shape)=shape_of ?v |- _=>destruct(shape_is_quad v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(quote_two_size entry z value C Body)as(f & delta & -> & Limit).
pose proof(combined_quote_data entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(warm_lookup_data_frame st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:memory_globals u=memory_globals s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:gas_cell u ev 64=panSem.Word gas)by(unfold gas_cell;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(paid_access_memory u last ev gas f delta tail rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm) Eu Gu Cap2 Qu Region)as(Fin & Paid).

assert(Afford:w2n f<=30000002)by lia.
pose proof(joint_growth entry z ev cur f delta 200000000 M Fr Ev Cur Roof Al Body ltac:(lia) ltac:(lia))as Grow.
change(w2n cur<=2965299200)in Roof.
destruct(cost2_covers entry z ev cur a1 b1 c1 d1 i1 j1 k1 l1 a b c d i j k l f delta M Fr Ev Cur Al ltac:(lia) eq_refl eq_refl eq_refl eq_refl Body Fin)as(Cover & _).
exists i1,j1,k1,l1;split;[assumption|].
change(2^32)with 4294967296.
destruct Cover as[->|Cover];[vm_compute;discriminate|lia].
Qed.
 
Fixpoint swap(mark:prog 64->bool)(r p:prog 64):prog 64:=if mark p then r else match p with
| Dec k sh e b=>Dec k sh e(swap mark r b)
| Seq a b=>Seq a(swap mark r b)
| DecCall k sh f a q=>DecCall k sh f a(swap mark r q)
| _=>p end.
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Local Ltac decided:=match goal with |- context[bool_decide ?P]=>let H:=fresh in
assert(H:bool_decide P=true)by(apply bool_decide_spec;first[reflexivity|assumption|congruence]);rewrite H;clear H end.
Lemma path_returns {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
exists z,evaluate(swap mark stop p,s)=(Some(panSem.Return(ValWord(n2w 0))),z).
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _ (z & R)|a b s mid E A _ (z & R)|k sh f args q s pc ls rt v mid E En Run Sv Sr _ (z & R)].
- destruct target;cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V;subst sh;decided;change(set_locals(locals s |+ (k,v))s)with(set_var k v s);rewrite R;reflexivity.
- cbn[swap];rewrite E;eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact R.
- cbn[swap];rewrite E;destruct En as(vs & Args & Look & Tick);eexists;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|].
rewrite fix_clock_evaluate,Run;repeat decided;cbn[andb];first[rewrite R;reflexivity|change(set_locals(locals s |+ (k,v))mid)with(set_var k v(set_locals(locals s)mid));rewrite R;reflexivity|match goal with |- ?G=>fail 1 G end].
Qed.
Lemma path_slots {F} mark keys target(u:state 64 F)p s:caller_path mark target u p s ->
forall t,prefix_target mark keys p=Some t ->t=target /\same_slots keys s u.
Proof.
intro P;induction P as[E|k sh e b s v E V Sh _ IH|a b s mid E A _ IH|k sh f args q s pc ls rt v mid E En Run Sv Sr _ IH];intros t Q.
- destruct target;cbn[prefix_target]in Q;rewrite E in Q;injection Q as <-;split;try reflexivity;intros key _;reflexivity.
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> & Slots);split;[reflexivity|intros key I;rewrite(Slots key I);exact(unshadowed keys k s s v K key I)].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(_ && _)%bool eqn:C;[|discriminate Q];apply andb_true_iff in C as(_ & Fr).
destruct(IH _ Q)as(-> & Slots);split;[reflexivity|intros key I;rewrite(Slots key I)].
apply forallb_forall with(x:=key)in Fr;[exact(framed_sound _ _ Fr _ _ _ A Logic.I)|exact I].
- cbn[prefix_target]in Q;rewrite E in Q;destruct(existsb _ keys)eqn:K;[discriminate Q|].
destruct(IH _ Q)as(-> & Slots);split;[reflexivity|intros key I;rewrite(Slots key I);eapply unshadowed;eassumption].
Qed.
End Qcf7.

Module Qc4W.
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
Import Qaz3 QbaK QbQY Qaum QcAa QaQR QcAb QY QT QU QhB Qdo QkY Qaq Qjo Qpa Q8l Qa1 QaL QQ QbO Qab QaJj Qp7 QJ QmM Qaen Qaa QN QG QbD QhV QaaO Qll QNJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbvO.
 
Theorem quiet_call_gas (start a h site:S) op ev rec gas:
let body:=function_body(opcode_decl op) in
(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall x,caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view a ev rec x /\spendable x ev+2<=spendable a ev) ->
caller_path started_mark (started_site body) site body h ->eval site forwarded_field=Some(ValWord gas) ->
spendable site ev+w2n gas+2<=spendable a ev.
Proof.
intros body Kind M At Fr Gap Before Path Field.

assert(Cut:prefix_target (fun p=>started_mark p || request_mark p) [] body=Some(request_site(reserve_tail body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(x & Early & After).
destruct(Before x Early)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(quiet_request_path _ _ _ _ (proj1 Mx) After)as(u & request & Walk & Step & Req & Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.

pose proof(access_view_data a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(reservation_view u site a op ev rec request gas Kind (path_mapped _ _ _ _ M All) Fr Eu Req Gap Vu Walk Field)
as(rest & More & R & Vr & Debit).
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(after_paid_expansion op))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit, More;rewrite Shape in Hit,More.
destruct(caller_path_seq_inv _ _ _ _ _ _ More eq_refl)as(z & Call & Tail).
destruct(expansion_view start rest z a ev rec _ M (reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))
Fr Gap Vr Call)as(Mz & Vz & Drop).
destruct(expansion_tail_view op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack & Obs) & _) & Len) & Final).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End Qc4W.

Module Qc4X.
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

Import QWr QaFM Qc6 Qa02 QaNs QqI Qbs Qpb.
Import QbkH.
Import QbZx.

Import QmQ QK6 QaQP Qap2 Qa6.

Import QVw.
Import QTR.
Import Qahn QaeM QDk Qi0 Qb5 Qbg Qjo QmY QeH QbRW Qazl QX8 Qks Qll Qad Qae.
Import Qdv Q5Z QaeK QaB QkK.
Import Qqa QyM Qjp QlT Qtm QkA Qav QII QfE QbaX QXE Qqe.
Import QaZH QakX Qaw.
Import Q1L QaMA QaAs QaFQ QavH QpB Qja QaYl Qa3r Qa7w Qa9e QX9 Qqc.

Import Qa2g.
Import QbP Q9W QWh QfL QavG QaYh QxC QcZ QeJ Qa3s QaTa QaP5 Qmf Qar Qa7z.
Import QbEL QbA0 QbAW QbAX QbAV QbAU QbAZ QbAY QaAt QaoJ QaEz QzE Qbeg QaUQ QaYj QaOh QaCl QaBm Qaho QbTD QbN3.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.

Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QaU Qbf Qc5 Qdm Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67.
Import Qgy Qaf Qan QPa Qalc QgL QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QbN4 QaIl QadR Qalf QPp Qajq.
Import QbL Qbt6 QbEM QbTE QbTF Qhr QbkG QH2 Qarr QaAS QZz QPR QkV QdR QKG QbgK Qbt7 QbZy.
Import QaXk QZ QbE QiG Qjw Qao QhC QdM Qrw QasV Qbt Qbp Qag QO9 Qcu QqJ Qd8 QbfV QyS Qel Qbu QkY QdT Qe5 Qlc Ql1 QaJJ Qwx QaXH QaQR QlQ QbaK Qb7 QNK QJf Qaz3 QcaQ QcaP QbHj Qaae QaL Qct Qax QbD QhV QlU QaF2 QbJl Qcrx Qcf7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma generic_size_actual {F}(s:state 64 F) args vs p ls rt:
List.nth_error args 9=Some(Var Local(strlit "isz")) ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists size,has_word s(strlit "isz")size /\FLOOKUP ls(strlit "in_size")=Some(ValWord size).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v9 as[[size]| |];try discriminate ty9.
destruct(Qdv.mmap_nth _ _ _ _ _ Eval First)as(rv & [= <-] & Arg).
exists size;split;[exact Arg|reflexivity].
Qed.
Local Abbreviation generic_only:=(calls_one[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Lemma sat_value k sh src b(e:S)q x i j m n:FLOOKUP(locals e)src=Some(call_value i j m n) ->code e=guest_table ->lreach(DecCall k sh(strlit "sat_word")[Var Local src]b)e q x ->generic_only q=true ->
exists u,lreach b u q x /\FLOOKUP(locals u)k=Some(ValWord(saturated_operand i j m n)) /\memory_globals u=memory_globals e /\code u=guest_table /\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Val Ce L Q;destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(body & ls & rt & val & z & En & Run & _ & _ & Next)].
- vm_compute in Q;discriminate Q.
- destruct(reader_keep _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz & Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
assert(Out:val=ValWord(saturated_operand i j m n)).
{ pose proof En as(vs & Args & Look & _);rewrite Ce in Look.
cbn[extra.OPT_MMAP eval]in Args;rewrite Val in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
refine(sat_word_result _ z i j m n val _ Run);reflexivity. }
eexists;split;[exact Next|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[now rewrite Out|contradiction]|]].
split;[unfold memory_globals;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Definition call_op op:=op=241 \/op=242 \/op=244 \/op=250.
Definition is_mark(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "is")|_=>false end.
Definition paid_op op:=((op=?241)||(op=?242))%bool.
Definition size_mark op:=if paid_op op then funds_mark else is_mark.
Definition quote_at op:=if paid_op op then paid_quote op else handler_quote_region(masked_operand_name op)(after_access(function_body(opcode_decl op))).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Definition size_tail op:=swap(size_mark op)stop(after_access(function_body(opcode_decl op))).
Definition quote_allow f:=arithmetic_reader 5 f ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Definition quote_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "op_mcopy";strlit "op_call";strlit "op_callcode";strlit "op_delegatecall";strlit "op_staticcall"].
Definition quote_apart f:=negb(in_list quote_users f).
Definition quote_check op:bool:=
checked_extra_effects launch_store(effect_function access_bnd 5)(before_mark joint_quote_mark(function_body(opcode_decl op)))
&& reached_prefix_check joint_quote_mark quote_apart(arithmetic_read_only(arithmetic_reader 5))quote_allow(function_body(opcode_decl op)).
Example quote_paths op:call_op op ->let body:=function_body(opcode_decl op)in
prefix_target(fun p=>size_mark op p||joint_quote_mark p)[]body=Some(quote_at op) /\size_mark op(quote_at op)=false /\
(match prefix_target(size_mark op)[strlit "in_size"](quote_at op)with Some _=>true|None=>false end)=true /\quote_check op=true.
Proof. intros[->|[->|[->| ->]]];vm_compute;repeat split;reflexivity. Qed.

Definition site_args(p:prog 64):list(exp 64):=match p with panLang.Call _ _ a=>a|DecCall _ _ _ a _=>a|_=>[] end.
Definition last_shape(p:prog 64):Prop:=p=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(site_args p) \/
(p=DecCall(strlit "started")(dc_sh p)(strlit "generic_call")(site_args p)(dc_q p) /\hasc(strlit "generic_call")(dc_q p)=false).
Definition size_shape(pay:prog 64):Prop:=
pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")[Var Local(strlit "in_size")](dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
last_shape(dc_q(dc_q(dc_q(dc_q pay)))) /\
List.nth_error(site_args(dc_q(dc_q(dc_q(dc_q pay)))))0=Some forwarded_field /\List.nth_error(site_args(dc_q(dc_q(dc_q(dc_q pay)))))9=Some(Var Local(strlit "isz")).
Lemma last_site p(e:S)c x args:last_shape p ->lreach p e c x ->calls_here c(strlit "generic_call")args ->x=e /\args=site_args p.
Proof.
intros [E|(E & N)] L Here.
- rewrite E in L;pose proof(fun H=>lone_call _ _ _ _ _ _ H L)as Lone;destruct(Lone Logic.I)as(-> & ->).
cbn[calls_here]in Here;split;[reflexivity|destruct Here as(_ & Eq);first[exact Eq|exact(eq_sym Eq)]].
- rewrite E in L;destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
+ cbn[calls_here]in Here;split;[reflexivity|destruct Here as(_ & Eq);first[exact Eq|exact(eq_sym Eq)]].
+ exfalso;exact(no_call_reach _ _ _ _ _ _ Tail Here N).
Qed.
Lemma pay_inputs pay(v:S)c x args b ls rt i j m n:size_shape pay ->code v=guest_table ->FLOOKUP(locals v)(strlit "in_size")=Some(call_value i j m n) ->
lreach pay v c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
exists gas,eval v forwarded_field=Some(ValWord gas) /\eval x forwarded_field=Some(ValWord gas) /\
has_word(set_locals ls(dec_clock x))(strlit "gas")gas /\has_word(set_locals ls(dec_clock x))(strlit "in_size")(saturated_operand i j m n).
Proof.
intros (E1 & E2 & E3 & E4 & E5 & A0 & A9) C Size L Here Entry.
pose proof(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1 & L1 & M1 & C1 & Slots1).
assert(Size1:FLOOKUP(locals e1)(strlit "in_size")=Some(call_value i j m n))by(rewrite Slots1 by discriminate;exact Size).
rewrite E2 in L1;destruct(sat_value _ _ _ _ _ _ _ _ _ _ _ Size1 C1 L1 Q)as(e2 & L2 & Isz & M2 & C2 & Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3 & L3 & M3 & C3 & Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4 & L4 & M4 & C4 & Slots4).
destruct(last_site _ _ _ _ _ E5 L4 Here)as(-> & ->).
pose proof Entry as(vs & Eval & Look & _);rewrite C4 in Look.
destruct(generic_forwarded_actual _ _ _ _ _ _ A0 Eval Look)as(gas & Fwd & Gas).
destruct(generic_size_actual _ _ _ _ _ _ A9 Eval Look)as(size & Isz4 & Len).
unfold has_word in Isz4;rewrite Slots4,Slots3,Isz in Isz4 by discriminate;injection Isz4 as <-.
exists gas;split;[|split;[exact Fwd|split;[exact Gas|exact Len]]].
unfold forwarded_field in Fwd |- *;cbn[eval]in Fwd |- *;rewrite Slots4,Slots3,Slots2,Slots1 in Fwd by discriminate;exact Fwd.
Qed.
Definition quiet_pay op:=match prefix_target is_mark[](function_body(opcode_decl op))with Some p=>p|None=>panLang.Skip end.
Example size_cut_check:size_shape call_pay /\size_shape cc_pay /\size_shape(quiet_pay 244) /\size_shape(quiet_pay 250).
Proof. vm_compute;repeat split;first[left;reflexivity|right;split;reflexivity|reflexivity]. Qed.
Example quiet_cut_check op:op=244 \/op=250 ->prefix_target is_mark[](function_body(opcode_decl op))=Some(quiet_pay op) /\
free(before_mark is_mark(function_body(opcode_decl op)))=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Lemma size_cut op(h:S)c x args:call_op op ->lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->
exists pay v tgt,caller_path(size_mark op)tgt v(function_body(opcode_decl op))h /\lreach pay v c x /\size_shape pay.
Proof.
intros Op L Here.
pose proof(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Kind:(op=241 \/op=242) \/(op=244 \/op=250))by(unfold call_op in Op;tauto).
destruct Kind as[Paid|Quiet].
- destruct paid_cut as(T1 & T2 & F1 & F2 & S1 & S2 & A1 & A2 & R1 & R2).
assert(Sh:exists tgt pay,prefix_target funds_mark[](function_body(opcode_decl op))=Some tgt /\free(before_mark funds_mark(function_body(opcode_decl op)))=true /\
tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true /\free(rest tgt)=true /\size_shape pay).
{ destruct Paid as[->| ->];[exists call_target,call_pay|exists cc_target,cc_pay];repeat(split;[assumption|]);apply size_cut_check. }
destruct Sh as(tgt & pay & T & F & E & A & R & Pay).
destruct(cut_state generic_only funds_mark(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)
as(v & pre & Lv & Path & Rv & Run & Same).
exists pay,v,tgt;split;[replace(size_mark op)with funds_mark by(destruct Paid as[->| ->];reflexivity);exact Path|split;[|exact Pay]].
rewrite E in Lv;destruct(lreach_seq_inv _ _ _ _ _ Lv)as[(-> & _)|[In|(z & _ & In)]].
+ contradiction Here.
+ destruct(lreach_if_inv _ _ _ _ _ _ In)as[(-> & _)|(w & _ & In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
+ exfalso;exact(free_out _ _ _ _ R In Q).
- destruct(quiet_cut_check op Quiet)as(T & F).
destruct(cut_state generic_only is_mark ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) _ _ h c x T F Q L)
as(v & pre & Lv & Path & _).
exists(quiet_pay op),v,(quiet_pay op);split;[replace(size_mark op)with is_mark by(destruct Quiet as[->| ->];reflexivity);exact Path|split;[exact Lv|]].
destruct Quiet as[->| ->];apply size_cut_check.
Qed.
Example quote_closed:forallb(excluded_entry joint_quote_mark quote_apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma quote_gas op(h x:S)q ev rec:call_op op ->mapped h ->frame_record ev ->startup_stack h ev rec ->
reached(function_body(opcode_decl op))h q x ->joint_quote_mark q=true ->spendable x ev=spendable h ev.
Proof.
intros Op M Fr St At Mark.
destruct(quote_paths op Op)as(_ & _ & _ & Chk);apply andb_true_iff in Chk as(_ & Prefix).
refine(proj2(reached_prefix_sound joint_quote_mark quote_apart(arithmetic_read_only(arithmetic_reader 5))quote_allow(function_body(opcode_decl op))h
(fun s=>startup_stack s ev rec /\spendable s ev=spendable h ev) _ _ _ quote_closed _ Prefix h q x(proj1 M)(reached_root _ _)(conj St eq_refl)At Mark)).
- intros s t Same(S1 & S2);split;[exact(startup_stack_data s t ev rec Same S1)|].
rewrite <-S2;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Same:memory t=memory s).
- intros p Pure u r t Now(S1 & S2)Run _.
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound _ 5) p Pure u t r (path_code _ _ (proj1 M) _ _ Now)Run)as Same.
split;[exact(startup_stack_data u t ev rec Same S1)|].
rewrite <-S2;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst Same:memory t=memory u).
- intros p f args Ok Called.
unfold quote_allow in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|Pop]|Mask].
+ intros u b ls rt r t Now(S1 & S2)Enter Run Flow.
destruct(reader_keep _ _ _ _ _ _ _ _ Pure(path_code _ _ (proj1 M) _ _ Now)Enter Run)as(Mz & Gz).
assert(Same:memory_globals t=memory_globals u)by(unfold memory_globals;now rewrite Mz,Gz).
split;[exact(startup_stack_data u t ev rec Same S1)|].
rewrite <-S2;unfold spendable,cell_nat,gas_cell;now rewrite Mz.
+ refine(neutral_stack_invocation _ h ev rec _ M Fr p f args _ Called).
apply bool_decide_spec in Pop;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Mask;subst f;intros u b ls rt r t Now(S1 & S2)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Now)as Mu.
pose proof Enter as(vs & _ & Found & _);assert(Lg:=Found);rewrite(proj1 Mu)in Lg.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs b ls rt Lg(set_locals ls(dec_clock u))t ex(proj1 Mu)Run). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Found)as ->.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
pose proof S1 as(Ev & Cur & Em & Pl).
destruct(to_address_masked_writes(set_locals ls(dec_clock u))t ev v(proj1 Mu)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(Gl & Mem).
change(globals t=globals u)in Gl.
assert(Low:forall i,i+8<=240 ->gas_cell t ev i=gas_cell u ev i).
{ intros i I;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite <-S2;unfold spendable,cell_nat;rewrite !Low by lia;reflexivity].
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Em|]]].
destruct Pl as(base & sp & cap & fp & top & B8 & B16 & B232 & Rest);exists base,sp,cap,fp,top;rewrite !Low,Gl by lia;exact(conj B8(conj B16(conj B232 Rest))).
Qed.
 
Theorem site_size op(o h v:S)tgt ev rec:call_op op ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
access_view o ev rec h ->spendable h ev<=30000002 ->caller_path(size_mark op)tgt v(function_body(opcode_decl op))h ->
exists i j m n,FLOOKUP(locals v)(strlit "in_size")=Some(call_value i j m n) /\w2n(saturated_operand i j m n)<=2^32.
Proof.
intros Op M Fr Gap View Gas Path.
destruct(quote_paths op Op)as(Cut & Off & Keep & Chk).
apply andb_true_iff in Chk as(ChkV & _).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut Off)as(x & Early & After).
destruct(before_mark_state _ _ _ _ _ Early)as(pre & Run & Same).
pose proof(access_view_keep _ _ _ o ev rec _ ChkV M Fr Gap View Run Logic.I)as Vp.
assert(Mark:joint_quote_mark(quote_at op)=true)by(destruct Op as[->|[->|[->| ->]]];reflexivity).
pose proof(quote_gas op h x _ ev rec Op M Fr(proj1(proj1(proj1(proj1 View))))(cut_path_reaches _ _ _ _ _ Early)Mark)as Dx0.
pose proof(access_view_data o pre x ev rec(eq_sym Same)Vp)as Vx.
assert(Dx:spendable x ev<=30000002)by lia.
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
destruct Vx as(((Stack & _) & Buf & Ar) & (cur & Len & Al)).
pose proof(proj1(proj1 Stack))as Ev.
pose proof(load_cell_word x ev 64)as Gx.
assert(Bound:w2n(load_table(memory x)ev 64)<=30000002)by(unfold spendable,cell_nat in Dx;rewrite Gx in Dx;cbn[theWord]in Dx;lia).
assert(Roof:w2n cur<=scratchEnd).
{ destruct Buf as(fp & Fp & Base & Cap & Below);destruct Ar as(hp & fp1 & sp & (_ & Fp1 & _) & (_ & _ & _ & Fs & Top & _)).
rewrite Fp in Fp1;injection Fp1 as <-.
rewrite load_cell_word in Len;injection Len as Len;rewrite Len in Cap;lia. }
destruct(path_returns _ _ _ _ _ After)as(z & Ret).
assert(Size:exists i j m n,FLOOKUP(locals x)(strlit "in_size")=Some(call_value i j m n) /\w2n(saturated_operand i j m n)<=2^32).
{ destruct Op as[->|[->|[->| ->]]].
- exact(paid_region_size false x z ev _ cur(masked_operand_name 241)(size_tail 241)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(paid_region_size true x z ev _ cur(masked_operand_name 242)(size_tail 242)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(quiet_region_size x z ev _ cur(masked_operand_name 244)(size_tail 244)_ Mx Fr Ev Gx Bound Len Roof Al Ret).
- exact(quiet_region_size x z ev _ cur(masked_operand_name 250)(size_tail 250)_ Mx Fr Ev Gx Bound Len Roof Al Ret). }
destruct Size as(i & j & m & n & Size & Fit).
destruct(prefix_target(size_mark op)[strlit "in_size"](quote_at op))as[t|]eqn:K;[|discriminate Keep].
destruct(path_slots _ _ _ _ _ _ After t K)as(_ & Slots).
exists i,j,m,n;split;[rewrite(Slots(strlit "in_size")(or_introl eq_refl));exact Size|exact Fit].
Qed.
End Qc4X.

Module QcHP.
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

Import QWr QaFM Qc6 Qa02 QaNs QqI Qbs Qpb.
Import QbkH.
Import QbZx.

Import QmQ QK6 QaQP Qap2 Qa6.

Import QVw.
Import QTR.
Import Qahn QaeM QDk Qi0 Qb5 Qbg Qjo QmY QeH QbRW Qazl QX8 Qks Qll Qad Qae.
Import Qdv Q5Z QaeK QaB QkK.
Import Qqa QyM Qjp QlT Qtm QkA Qav QII QfE QbaX QXE Qqe.
Import QaZH QakX Qaw.
Import Q1L QaMA QaAs QaFQ QavH QpB Qja QaYl Qa3r Qa7w Qa9e QX9 Qqc.

Import Qa2g.
Import QbP Q9W QWh QfL QavG QaYh QxC QcZ QeJ Qa3s QaTa QaP5 Qmf Qar Qa7z.
Import QbEL QbA0 QbAW QbAX QbAV QbAU QbAZ QbAY QaAt QaoJ QaEz QzE Qbeg QaUQ QaYj QaOh QaCl QaBm Qaho QbTD QbN3.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.

Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QaU Qbf Qc5 Qdm Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67.
Import Qgy Qaf Qan QPa Qalc QgL QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QbN4 QaIl QadR Qalf QPp Qajq.
Import QbL Qbt6 QbEM QbTE QbTF Qhr QbkG QH2 Qarr QaAS QZz QPR QkV QdR QKG QbgK Qbt7 QbZy.
Import QaXk QZ QbE QiG Qjw Qao QhC QdM Qrw QasV Qbt Qbp Qag QO9 Qcu QqJ Qd8 QbfV QyS Qel Qbu QkY QdT Qe5 Qlc Ql1 QaJJ Qwx QaXH QaQR QlQ QbaK Qb7 QNK QJf Qaz3 QcaQ QcaP QbHj Qaae QaL Qct Qax QbD QhV QlU QaF2 QbJl Qcrx Qcf7.
Open Scope N_scope.
Import ListNotations.
Import Qaz3 QWr Qqu QcCm Qa9h QmM QaaO QbIh Qbp7 Qbep QbR1 QaQR QbvO QbqI Qc4W Qc4X.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,has_word g(strlit "gas")gas /\has_word g(strlit "in_size")size /\w2n size<=2^32 /\w2n gas<=200000000.
Lemma start_view(s h:S)ev rec:state_frame h=state_frame s ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->access_view s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(access_view_data s s h ev rec(f_equal(@memory_globals _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:state_frame h=state_frame s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->
spendable s ev<=30000002 ->light_value_writes h(opcode_decl op)ev rec ->
(forall o node a0,calls_here node(strlit "get_account")a0 ->above_continuation(funds_setup op)h o ev rec node(strlit "get_account")a0) ->
lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(size_cut op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(site_size op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(pay_inputs pay v c x args b ls rt i j m n Shape(path_code _ _(proj1 Mh)_ _ (cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & Fv & _ & Gas & Len).
assert(Path':caller_path funds_mark tgt v(function_body(opcode_decl op))h).
{ replace funds_mark with(size_mark op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(light_value_funds s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_ & a0 & b0 & c0 & d0 & gas' & _ & Fv' & Paid).
rewrite Fv in Fv';injection Fv' as <-.
exists(saturated_operand i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(function_body(opcode_decl op))h ->
mapped s ->state_frame h=state_frame s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->len_aligned s ev ->
spendable s ev<=30000002 ->light_pricing_writes h(opcode_decl op)ev rec ->
lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(size_cut op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(site_size op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(pay_inputs pay v c x args b ls rt i j m n Shape(path_code _ _(proj1 Mh)_ _ (cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & _ & Fx & Gas & Len).
assert(Start:caller_path started_mark(started_site(function_body(opcode_decl op)))x(function_body(opcode_decl op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d & ->).
destruct(quiet_shape d)as(Cut & N1 & Free & _).
destruct(cut_state(calls_one[strlit "generic_call"])started_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(function_body(opcode_decl(quiet_op d)))_ h c x Cut Free
(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w & pre & In & Cp & _).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
- destruct d;exact Cp.
- exfalso;exact(no_call_reach _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path request_mark(request_site(reserve_tail(function_body(opcode_decl op))))y(function_body(opcode_decl op))h ->access_view s ev rec y /\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(light_priced_request s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V & P);split;[exact V|lia]. }
pose proof(quiet_call_gas start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(saturated_operand i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QcHP.

Module Qc4Y.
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

Import QWr QaFM Qc6 Qa02 QaNs QqI Qbs Qpb.
Import QbkH.
Import QbZx.

Import QmQ QK6 QaQP Qap2 Qa6.

Import QVw.
Import QTR.
Import Qahn QaeM QDk Qi0 Qb5 Qbg Qjo QmY QeH Qbt QbRW Qazl QX8 Qks Qll Qad Qae.
Import Qdv Q5Z QaeK QaXH QaB QkK.
Import Qb7 Qqa QyM Qjp QlU QlT Qtm QkA Qav QII QaL QfE QbaX QXE Qqe.
Import QaZH QakX Qaw.
Import Q1L QaMA QaAs QaFQ QavH QpB Qja QaYl Qa3r Qa7w Qa9e QX9 Qqc.

Import Qa2g.
Import QbP Q9W QWh QfL QavG QaYh QxC QcZ QeJ Qa3s QaTa QaP5 Qmf Qar Qa7z.
Import QbEL QbA0 QbAW QbAX QbAV QbAU QbAZ QbAY QyS QaAt QaoJ QaEz QzE Qbu Qbeg QaUQ QaYj QaOh QaCl QaBm Qaho QbTD QbN3.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qcu Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv Qag QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.

Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import Qgy Qaf Qan QPa Qalc QgL QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QbN4 QaIl QadR Qalf QPp Qajq.
Import QbL Qbt6 QbEM QbTE QbTF Qhr QbkG QH2 Qarr QaAS QZz QPR QlQ QkV QdR Qbp QKG QaF2 QbgK Qbt7 QbZy.
Open Scope N_scope.
Import ListNotations.
Import QaZI QbDH Qbep Qaz3 QWr QkY QhV QbJl Qbua QcHP.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem paid_pairs input ctxt s0 k lower(s u h:S) op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body(opcode_decl op))h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->state_frame h=state_frame s ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let builder:=BuilderKeyBuffer buf in
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->tx_links s tx ->
len_aligned s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start begin_generic g ->(forall r t,evaluate(begin_generic,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->
pairs_ok begin_generic g) ->
pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
pose proof(pin_tables cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical [strlit "generic_call"](function_body f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D))(reached_trans _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(value_writer_sites input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>paid_record_writers o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(function_body f0)h begin_generic en)by exact(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached frame_dispatch_call s(function_body f0)h1 ->state_frame h1=state_frame s ->evaluate(before_mark funds_mark(function_body f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\indexed_transfer_tables pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq1:memory_globals h1=memory_globals s)as MG1.
assert(Ah:guest_arenas h1)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1) Fr Gap (executing_stack_data s h1 ev rec MG1 Ex) Before After
(buffer_data_transfer s h1 ev MG1 Buf) Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr (tx_links_frame s h1 tx Lk MG1(f_equal (@memaddrs 64 _)Eq1)(f_equal (@be 64 _)Eq1)) Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(paid_sender_result_cut input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op (path_mapped _ _ _ _ Ms Hit1) Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(pin_transfer cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables_cut input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):memory_globals en=memory_globals pre)as Same.

assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(reached_domain _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(executing_stack_data pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(reached_trans _ _ _ _ _ _ Site At) _ Aev Cur Em _ Sp Top _
(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables) _ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Rn)).
- unfold guest_arenas,arena_pointers;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qc4Y.

Module QdI2.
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
Import Qazk QgL.
Import QFm QSr Qjm Qdc QE3 Qij Qdo QiN QyY Qaq Qdm Qct QcW Qtd QzT QGv QkB QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qum Qsq QT7.
Import QF6 QvV QPO.


Import QayO.
Import QacC.

Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import Qajq QPp QaIl QbcS.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import QiV QkC.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.



Import QbO.

Import QbM.
Import QzA Qdy QeD.
Import QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo QQ1 QW2 Qun Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb.
Import Qlb.
Import Qe6 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Import Qbn4 QaCv QPp Qajq.
Import QaEC QgL.
Import QmG Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import QH2 Qar.
Import Qaf5 Qgy QyN QtD Q65 QgU Qeg QzE QaY QbcT QbgK.
Import Qjo QWf Qc6 Qpb QbL Qhr Qbt7 QbJl Qbt8.
Open Scope N_scope.
Import QkY QhV QbEN Qbua Qcrw Qc4Y.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached frame_dispatch_call s(function_body(opcode_decl op))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(chain_regions s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After (path_mapped _ _ _ _ M Site) Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(tx_links_of s _ _ _ _ _ _ _ _ _ _ _ _ Indexed) Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(chain_regions s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga (proj1(proj1(nested_frame_geometry _ _ _ Nest))) Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdI2.

Module Qc4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qay Qaj Qe6 Qbc QcM Qat Qpm Qev Qaf Qan QJ QbN QN.

Import extra.
Import Q3u QbuU QUU QqP.
 
Open Scope N_scope.

Local Definition emit_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](QcM.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_emit_away_from_transfer_branch:
forallb(excluded_entry emit_site dispatch_name)(functions guestAst)=true /\
excludes_site emit_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.


Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
eval(prologue_entry en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=prologue_entry en msg).
pose proof(increment_eval s (strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(read_stored_scalar s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s (panLang.Load One(QU.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0) then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem zero_transfer_excludes_emit_transfer_log {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
reached prologue en site caller ->calls_here site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:emit_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(excluded_reach emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach emit_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
Lemma zero_test_entry {F}(s:state 64 F) body ls rt:
code s=guest_table ->
QJ.entry_call (set_var(strlit "v")zero_value s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=function_body guestFn_u256_is_zero /\FLOOKUP ls(strlit "a")=Some zero_value.
Proof.
intros C (vs & Args & Lookup & _).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")zero_value s))[Var Local(strlit "v")]=Some[zero_value]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _;split;reflexivity|discriminate Lookup].
Qed.

Lemma zero_guard_no_emit {F}(s caller:state 64 F)site:
code s=guest_table ->eval s transfer_value=Some zero_value ->
reached guarded_transfer s site caller ->emit_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_emit_away_from_transfer_branch as(Closed & _).
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb [One;One;One;One])transfer_value
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s transfer_value=Some _|-_=>rewrite V in Eq;injection Eq as <- end.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(p & u & Edge & Within)];[discriminate Move|].
cbv beta iota delta [guarded_transfer prologue_prefix prologue guestFn_frame_prologue function_body body] in Edge.
inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & _)end.
pose proof(excluded_reach emit_site dispatch_name Closed (function_body guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")zero_value s))) site caller C eq_refl Within)as Bad;congruence.
- match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & Arg)end.
match goal with E:evaluate(function_body guestFn_u256_is_zero,?st)=_|-_=>
rewrite(zero_test_run st Arg)in E;injection E as <- <- end.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(p' & u' & Branch & Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as <-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(excluded_reach emit_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem quiet_excludes_emit_transfer_log {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
reached prologue en site caller ->calls_here site(strlit "emit_transfer_log")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag & Field & [->|Value]).
{ exact(zero_transfer_excludes_emit_transfer_log en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:emit_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_emit_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach emit_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s transfer_value=Some zero_value).
{ unfold transfer_value;cbn [eval];rewrite(increment_eval s (strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached (if ?test then _ else _) _ _ _=>destruct test in After end.
+ exact(zero_guard_no_emit s caller site Code V After Move).
+ pose proof(excluded_reach emit_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach emit_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Qc4Z.

Module QdI3.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qdd QeL Qev QOu Qzt QaPd QaQ Qam Qaz.
Import Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qbk QTR QgL Qaz1 QaxC Qaz2 QaFN Qacd QM9.
Import Qas Qd6 Qo9 QbL QaE QbS QQU Qde Qax1 Qalc.
Import QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QaR Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT QaoZ.
Import Qaf QnL QaW QnT Qan QaI QaC Qa9 QGx QX8 Q66 Q0P.
Import Qax QaF2 Qa9G QPp Qajq Qbb7 Qtm Qk1 QadV Qbhe.
Import Qth QaL Qcv MessageFields Qat Qbz Qa5 QeC Qa6 QaF QaO Qqj Qg0.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm Qdc.
Import QfL QY Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import Qbg QaK Qak QIl Qrf Qpe QcZ Qab Qakw Qai QJ Qac.
Import Qalo Qaa QqI Qqc Qhr QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ Qa9F Qo2 QmZ Qll QaM QlT Qu7 Qqe.
Import QlQ QkV QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH.
Import Qqn QakR QasG Qp7 QqP QaXk.

Import QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH Qqn QakR QasG Qp7 QqP.
Import QbJm.
Import Qc4Z Qcrw Qb6Q QbWI QbL1 QbOm QaXk Qbt8 Qbua Qb6R Qcrv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
gas_cell en msg 96=panSem.Word n ->gas_cell en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=200000000 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(quiet_excludes_move_ether en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(quiet_excludes_emit_transfer_log en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->quiet_transfer z m ->
gas_cell z m 96=panSem.Word size ->gas_cell z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm (flag & Flag & Q) Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R (Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm) _(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(frame_record_slot_domain p child Mp Fc 112 ltac:(lia) ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->quiet_generic_arguments g ->
has_word g(strlit "gas")gas ->has_word g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=200000000 ->pairs_ok begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _ (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _) C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdI3.

Module QdI4.
Import byte.
Import QpU QaMy QaKI Qkj QaIR Qahm QaE8 Qmf Qvk QeX.
Import QbC Qbp Q6j Qahp QaDm QajI Qik QLr Qcd.
Import Qa7 Qdd QeL QOu Qzt QaPd Qam Qbv QtX QaBl.
Import QayP Qa7Q QaXj QaOx QcY Qi6 Qg8 Qqv Qjn.
Import Qko QGT QI5 QaDp Qbk Qaz1 QaxC Qaz2 QaFN Qacd.
Import QM9 QbL QQU Qax1 Qalc QaLu Qv9 QaLv QaLw.
Import QaKX QaLx QaR Qaad Qawx QaBv Qbx QaNh QaHX.
Import QIT QaoZ QnL QaW QnT Qan QaI QaC QGx QX8 Q66.
Import Q0P Qa9G Qbb7 Qtm Qk1 QadV Qbhe Qth Qcv MessageFields.
Import Qat Qa5 QeC Qa6 Qqj Qg0 Qa1 QaqU QWh QaDq Qadh.
Import QaLl QaBh QawR Qaho QfL Qnp QaLs Qaee QavG QaKP QaP3 QXd.
Import QIl Qrf Qpe Qakw Qalo QbQ Qawc QxR QawB QaxK QawC QawD Qa9F.
Import Qo2 QmZ QaM QlT Qu7 QkV QtZ Qrr Qr1 QWJ QEL.
Import QPh Qhb QkH Qqn QakR QasG Qp7 QbJm QbV QiC QahU.
Import QdS QgZ Q8Q Qaga QaL Qbu Qb5 Qgt Qbo QgY QaT.
Import QvL QbE Qe5 QaaO QUU QhH Q9O Qqe QTR QjH QWr QaFM.
Import QaAS QlU Qbg Qjo QLw Qa02 QKG Qazl QaNs QqI.
Import Qll Qbs Qpb.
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
Import Qazk QFm QSr Qij QyY Qtd QGv QaCo Qai7 Qaa0 Q9b.
Import Q9a Q6X Q9m QaYn Qum QF6 QvV QayO QacC.
Import QiF QhW Qhr QbcS Q9A Qsi QOg Qis Qw9.
Import QNx Q1Z QO1 QY4 QOm Qiz Qaw Qc6 QjL.
Import Qd9 QCx Qag QUB QZN QMs QDc Quf QHT Qpr.
Import Qm0 QPT QKX QZW Q1Y QSI Qqm QrU QqS Qkf.
Import QUI QQJ QMD QOf Q1q QNL QaH.
Import QN9 QMA Q4z Q2p Q4n QKp Q12 QO2.
Import QQd Q4M Qrx Qae Qaq Qqb Qip Q2o QIx Qvy.
Import Qsd Qa9 QiV QkC QaZ QgB Qc1 Qg1 QaB Qqp QbN Qa0.
Import QqZ QbJ QAb Qqo QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ QacB Qac3 QakW QaAv QazF QWH.
Import QEE QZK QahD Qax0 QaNx Q9k QIK Q9B QKo QR5.
Import QFn QZe QX2 QXM QXU Qaoa QaP Qaz QOl.
Import QWs QS5 QVU QaE QWp QWU QUA QSg QV3 QHQ QV2.
Import QWT QU QbO QbM QzA Qdy QeD QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO Qyx QIS Qad Qv8 QOS.
Import Qbi QHc QJe Qap QRc QsK QtH QnI QbD QJV QjJ.
Import QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4 QOP Qdn.
Import Qde QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV.
Import QE3 QiS QVM QCO QrB QOe QY QT Qah Qca Qd6 Qdb.
Import QeW Qff QfH Qo9 QZ QsG QpK QaK QxB QL8.
Import Qmz QCk QMm QbS Qa4 QcZ QaS Qyc.
Import Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm.
Import Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR.
Import Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN.
Import Qao Qau QoU QnY QzU Qs7 QSS QgQ Qav QQ1 QW2 Qun.
Import Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o QPU.
Import QPc Qol QUg QEA QAJ.
Import QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi.
Import Q9Y Q9Z Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw.
Import QSK QD0 QFc Qt9 QavM Qdk QPO Qaeg Qt6 QA6.
Import QxV Qay QdO QaIl QrX Qsc Qvz QFz QBu Qfb Qlb.
Import Qe6 QHI QdL Qbn3 Qblt Qbt4 QbiH Qbn4 QaCv.
Import QPp Qajq QaEC QgL QmG QWf Qh6 Qjm Qdc Qas.
Import QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai.
Import QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl.
Import QBZ QaQ QN QG QgK QT7 Q67 Qax QH2 Qar Qaf5 Qgy.
Import QyN QtD Q65 QgU Qeg QzE QaY QbgK QaxV QaXH QmM.
Import QmY Qcm Q5Z Qqc Qdo QaF2 QlQ QbeO QbcT.

Import QaXk Qbt8.
Open Scope N_scope.
Import ListNotations.
Import QbqI Qbua QdI3 QcHP.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(function_body(opcode_decl(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(quiet_body b)h ->state_frame h=state_frame s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->calls_here c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:state_frame h=state_frame x)by(rewrite Eq;exact Begin).
assert(Dh:memory_globals h=memory_globals x)by exact(f_equal(@memory_globals _)Eh).
pose proof(executing_stack_data x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(executing_scratch_ptr h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(quiet_shape b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical [strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(lreach_reached _ _ _ _ L)as Ry.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=begin_generic)as ->.
{ rewrite(Qdb.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower begin_generic g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(begin_generic,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(generic_arenas input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:opcode_decl(quiet_op b)=guestFn_op_staticcall \/opcode_decl(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(opcode_decl(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(run_keeps_key _ _ (proj2 active_writer_table)(started_prefix(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:quiet_generic_arguments g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(handler_generic_arguments(quiet_op b)y vs begin_generic ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(installed_frame_words input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdI4.

Module QdI5.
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
Import Qazk QgL.
Import QFm QSr Qjm Qdc QE3 Qij Qdo QiN QyY Qaq Qdm Qct QcW Qtd QzT QGv QkB QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qum Qsq QT7.
Import QF6 QvV QPO.


Import QayO.
Import QacC.

Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import Qajq QPp QaIl QbcS.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import QiV QkC.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.



Import QbO.

Import QbM.
Import QzA Qdy QeD.
Import QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo QQ1 QW2 Qun Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb.
Import Qlb.
Import Qe6 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Import Qbn4 QaCv QPp Qajq.
Import QaEC QgL.
Import QmG Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import QH2 Qar.
Import Qaf5 Qgy QyN QtD Q65 QgU Qeg QzE QaY QbcT QbgK.
Import Qjo QWf Qc6 Qpb QbL Qhr Qbt7 QbJl Qbt8.
Open Scope N_scope.
Import QkY QhV QbEN Qbua Qcrw Qc4Y.
Import QaU QbDG QbqI QcHP QdI4.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->fst(evaluate(frame_dispatch_call,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002) ->eval s frame_opcode_fetch=Some(ValWord(n2w(quiet_op b))) ->
reached frame_dispatch_call s(function_body(opcode_decl(quiet_op b)))h ->state_frame h=state_frame s ->pairs_ok(function_body(opcode_decl(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(executing_stack_data x s ev rec(f_equal(@memory_globals _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(quiet_pricing_writes input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdI5.

Module Qc40.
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
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.


Import QFZ Qhf.
Import QbOm.
 
Definition after_code_fields:=List.skipn 3 payload_fields.
Example code_store_suffix:after_stores 10 message_program=
Seq (Store(message_slot 104)(local_arg "code_address")) (write_fields after_code_fields depth_program).
Proof. reflexivity. Qed.
Theorem message_code_field {F} (s t:state 64 F) m parent gas bank n transfer ret:
has_word s (strlit "m") m ->has_word s (strlit "pm") parent ->
message_arguments s gas bank ->has_word s (strlit "code_address") n ->
has_word s (strlit "transfer") transfer ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\gas_cell t m 104=panSem.Word n /\gas_cell t m 136=panSem.Word transfer.
Proof.
intros M P (Sc & G & B & V & tr & stat & dis & Tr & St & Dis) N Tr' E;unfold has_word in Tr';rewrite Tr in Tr';injection Tr' as <-.
destruct(skip_message_stores 10 _ _ _ _ E) as (u & Loc & Run).
rewrite code_store_suffix in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (v & Store & More).
destruct(local_store_frame u v m (strlit "code_address") n 104 ltac:(unfold has_word;rewrite Loc;exact M)
ltac:(unfold has_word;rewrite Loc;exact N) Store) as (Lv & Cell & Other).
assert(Sv:scalar_inputs v) by (unfold scalar_inputs,has_word;rewrite Lv,Loc;exact Sc).
destruct(written_fields_return after_code_fields _ _ _ m ret ltac:(unfold has_word;rewrite Lv,Loc;exact M)
Sv ltac:(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12) More) as (z & Lz & Keep & End).
assert(L:locals z=locals s) by congruence.
destruct(depth_transfer_return z t m parent tr stat dis ret) as (d & Old & Result & Depth & Flag & Last);
try solve [unfold has_word;rewrite L;assumption];try exact End.
split;[exact Result|split;[|exact Flag]];unfold gas_cell;rewrite Last,Keep;[exact Cell| |].
all:intros off In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets.
Qed.

Theorem child_code_field {F} (s t:state 64 F) fp sp gas bank n transfer ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
message_arguments s gas bank ->has_word s (strlit "code_address") n ->
has_word s (strlit "transfer") transfer ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\gas_cell t m 104=panSem.Word n /\gas_cell t m 136=panSem.Word transfer.
Proof.
intros C Sp Fp Order Args N T E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
destruct(read_one_scalar _ _ _ Read) as ([parent] & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & V & Look & New & Fields & ->).
injection V as <-.
assert(Fn:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;cbn [code set_var set_locals] in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?st)=_=>destruct(new_message_block st u fp sp val C Sp Fp Order New) as (m & -> & _) end.
lazymatch type of Fields with evaluate(_,?st)=_=>exists m;exact(message_code_field st z m parent gas bank n transfer ret eq_refl eq_refl
(constructor_arguments s u parent m gas bank Args) ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N) ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T) Fields) end.
Qed.
End Qc40.

Module QdI6.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qdd QeL Qev QOu Qzt QaPd QaQ Qam Qaz.
Import Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qbk QTR QgL Qaz1 QaxC Qaz2 QaFN Qacd QM9.
Import Qas Qd6 Qo9 QbL QaE QbS QQU Qde Qax1 Qalc.
Import QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QaR Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT QaoZ.
Import Qaf QnL QaW QnT Qan QaI QaC Qa9 QGx QX8 Q66 Q0P.
Import Qax QaF2 Qa9G QPp Qajq Qbb7 Qtm Qk1 QadV Qbhe.
Import Qth QaL Qcv MessageFields Qat Qbz Qa5 QeC Qa6 QaF QaO Qqj Qg0.
Import Qaj Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm Qdc.
Import QfL QY Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import Qbg QaK Qak QIl Qrf Qpe QcZ Qab Qakw Qai QJ Qac.
Import Qalo Qaa QqI Qqc Qhr QG Qad Qbs Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawc QxR QawB QaxK QawC QawD.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qaq QQ QZ Qa9F Qo2 QmZ Qll QaM QlT Qu7 Qqe.
Import QlQ QkV QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH.
Import Qqn QakR QasG Qp7 QqP QaXk.

Import QtZ Qrr Q9O Qr1 QWJ QEL QPh Qhb QkH Qqn QakR QasG Qp7 QqP.
Import QbJm.
Import Qb6Q QbWI QbL1 QbOm QaXk Qbt8 Qbua Qb6R Qcrv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaP QiC Qav QgZ Qiu Qbu Qay Qdy QaxV QzW Qnp QXd Qadh QaLl QaF2 Qbt6 Qcrw Qc40.
 
Local Abbreviation creation_calls:=(calls_one[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]gc_rest2=Some creation_message /\
excludes_site(calls_one[strlit "start_child"])(fun _=>true)(before_mark message_mark gc_rest2)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(excluded_entry message_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry message_mark init_only)(functions guestAst)=true /\excludes_site message_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach gc_body g c x ->calls_here c(strlit "start_child")args ->
exists m,reached gc_body g gc_rest2 m /\lreach gc_rest2 m c x.
Proof.
intros L Here.
pose proof(calls_one_here[strlit "increment_nonce";strlit "start_child"] _ _ _ Here eq_refl)as Want.
pose proof(calls_one_here[strlit "start_child"] _ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_body gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest1 gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(reached_trans _ _ _ _ _ _ R1 Rw)as R2.
destruct(lreach_seq_inv _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)creation_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
has_word(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn [creation_actuals extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start gc_body g0 ->lower<=clock x ->
lreach gc_body g0 c x ->calls_here c(strlit "start_child")args ->
exists m,has_word x(strlit "cm")m /\gas_cell x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(reached_trans _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(calls_one[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ g c x Cut Free
(calls_one_here[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold creation_message in Lv.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:guest_arenas v).
{ refine(paired_source_arena message_mark start v creation_message lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(reached_trans _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(child_code_field en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold creation_begin in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdI6.

Module QdI7.
Import byte.
Import QpU QaMy QaKI Qkj Qag Qai7 QaIR Qahm Qazk QaCo QaE8.
Import Qmf QaY Qvk QeX Qay QbC Qbp Q6j QkC Qahp.
Import QaDm QajI Qik Qav QaV Qbb QLr Qcd Qbr Qa4.
Import Qa7 Qbz Qdd QeL Qev QOu Qzt QaPd QaQ Qam.
Import Qaz Qbv QH2 QzE Qar QtX QaBl QayP Qa7Q QaXj.
Import QaOx QdT QcY Qi6 Qg8 Qqv Qjn Qko QGT QpK QI5.
Import QaDp Qqn Qbk QTR QgL.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qaz1 QaxC Qaz2 QaFN Qacd QM9 Qas Qd6 Qo9.
Import QbL QaE QbS QQU Qde Qax1 Qalc QaLu Qv9.
Import QaLv QaLw QaKX QaLx Qsq QaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaqU QjH QWh QaDq Qadh QaLl QaBh QawR Qaho Qjm QfL.
Import QY QT QU Qnp QaLs Qaee QavG QaKP QaP3 QXd Qdo Qap QaU.
Import QZ Qaq Qbg QaK Qak QIl Qrf Qpe QQ Qab Qakw Qai.
Import QJ Qac Qalo Qaa QqI QN Qqc Qhr QG Qad Qbs Qae Qaad.
Import Qawx QaBv Qbx QaNh QaHX Qah Qdb QdO QIT Qdc.
Import QaoZ Qaf Qhb QPh QnL QasG QaW QnT Qan QkV QlQ Qaj.
Import QaI QaC Qa9 QGx QX8 Q66 Q0P Qax QqP QcZ.

Import QaF2 Qa9F Qa9G QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QJ QN Qao.

Import QaXk Qa3R QaV8 QaqJ QbJQ QhS QasV Qbt Qbc Qbq.
Local Opaque evaluate guest_table guestAst.
Import Qbua Qrw Qpm Qa4 QasV Qbt Qbp Qag.
Local Opaque evaluate guest_table guestAst.
Import Qb6R QU Qaj QaF2 QPp Qcf7 QaL Qbu Q3u Qr1 QaM Qat.
Local Opaque evaluate guest_table guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq prologue_prefix prologue_dispatch.
Definition ca_body:=match prologue_dispatch with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(calls_one[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)after_msg) /\
prologue_dispatch=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some prologue_dispatch /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(excluded_entry dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=guest_table ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a) _ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t r (path_code _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(path_code _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(arithmetic_reader_sound 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E] end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical [strlit "run_precompile"] prologue en C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(no_call_reach _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(gas_address_eval en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(calls_one_here[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg prologue_dispatch s c x
ltac:(vm_compute;reflexivity) Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(path_slots _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:has_word v(strlit "msg")msg).
{ unfold has_word;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v prologue_dispatch(eq(msg+n2w 104)%w)C _ (reached_trans _ _ _ _ _ _ R2 Rv) ltac:(vm_compute;reflexivity) _ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(lreach_dec_inv _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(increment_eval v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(lreach_if_inv _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(no_call_reach _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(no_call_reach _ _ _ _ _ _ In Here No).
Qed.
End QdI7.

Module QdI8.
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
Import Qaj QaT.
Import QaL2 QkH Qdo QbRJ QWJ QEL Qag Qbx.
Import QbaV.

Import Q0P Qaz1 QaxC Qaz2 QaFN Qacd Qjm Qdc QM9 QT Qah Qd6 Qdb Qo9 Qap QbL Qbg QaK QbS QcZ QQU Qaf QaLu Qv9 QaLv QaLw QaKX QaLx Qsq QX8 Qhr Qad Qbs QaR.

Import QgL QTR.
Import QjH QWh QaCN QPa QfL Qas QY Qhb QU QalT Qaee QaFP QXd QaU QZ Qaq Qak QaE Qvm QPn QQ QaP4 Qab Qai QPh QJ Qde Qac Qax1 Qaqm QaMM Qalc QanI Qa01 QaOg Qalo Qaa QN Qqc QG QasG Qaz Qax QH2 QzE Qar QbkF.
Import Qa4C QbaC Qa9 QkV QlQ Qay Qan Qev QxC QaF2 Qbt6 Qa9F QcHw QcfX Qa9G QcfY QcfZ Qcf0 Qcf1 Qcrk QadR Qalf QPp Qajq Qaad QaoZ QdO Q66 QGx QaHX.
Open Scope N_scope.
Import ListNotations.
Import Qaru QbEM Qbua Qb6R Qcrv QdI7.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation root:=(function_body guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower (a u w e:S) ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->QJ.entry_call w(strlit "start_child")sc_args p ls rt ->
(exists m,has_word w(strlit "cm")m /\gas_cell w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Entry (mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached sc_call w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaL2.create_args=Some vs)in A.
cbn[QaL2.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:has_word en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:has_word en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:has_word en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:has_word en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=ordinary_entry en0).
assert(Frame:state_frame s=state_frame w)by reflexivity.
assert(Seed:launch_index s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(prelude_frame_tables w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(created_key_keep w s _ _ _ _ _ _(preserve_reservations_frame w s b1 t1 msg f1 i1 Frame)R)].
- unfold has_word;rewrite Loc by discriminate;exact Mse.
- unfold has_word;rewrite Loc by discriminate;exact Fse. }
assert(Kind:has_word s(strlit "kind")(n2w 2)).
{ unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical [strlit "frame_start"](function_body guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(calls_one_here _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached frame_dispatch_call a child_prelude s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:creation_locals en0 z).
{ apply creation_init_locals;[exact Kie|].
pose proof Pre as Step1;change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:scalar_locals z(strlit "csnap"::resume_args)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold has_word;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent_cut input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(creation_prelude_bundle_cut cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
pose proof(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:has_word z(strlit "cm")m)by(unfold has_word;rewrite NamesS by auto;exact Cm).
assert(Kz0:has_word z(strlit "kind")(n2w 2))by(unfold has_word;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Lz))as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lz)Here En)as AtB.
assert(b=function_body guestFn_frame_start)as ->.
{ rewrite(Qdb.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell)) Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Lz)).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit (proj1 journal_globals_fixed));exact Journal. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite frame_slot_offset by lia;lia]. }
assert(ReadZ:readable_key bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:pinned_bundle cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(world_bundle cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:has_word s(strlit "cm")m0)by(unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:gas_cell entry m 104=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold gas_cell;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,gas_cell en1 q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(reached_trans _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(function_body guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(reached_trans _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite frame_slot_offset by lia;lia.
Qed.
End TrackCache.
End QdI8.

Module QdI9.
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
Import QTR.
Import Qac0 QjH Qadh QU2 Q7l QY QU QaFR Q16 QFf Qa4 QlI QVF QbC Qvm QPn QLw Qcu Qde QaMK QaP8 QaZJ QanI Qa7A Qv9 Qat7.
Import QzE Qar.
Import Qazk.
Import QnY QFm QSr QnI QE3 Qij Qdo Qap QyY QbM Qaq QaK QaE Qb3 QbB QaS Qab Qtd QGv Qag QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qpr Qm0 Qol Qum Qaa.
Import QF6 QvV Qqm QrU QPO.
Import QT.
Import QaH.
Import QayO.
Import QacC.
Import Qdp.
Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import QbcS.
Import QaEC.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import Qgy Qaf Qan QPa Qalc QgL QH2 QyN QaR QtD Q65 Qtk Qbni Qpe Qnp QXd Qalo Qaol Qaz Qaad Qay Qa9 QdO QbEI QbEJ QbEK QaF2 QbN4 QbEM QaIl QadR Qalf QPp Qajq.
Open Scope N_scope.
Import ListNotations.
Import QcZ QbgK Qbua QdI6 QdI8 Qav.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(creation_handler d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical [strlit "generic_create"](creation_handler d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(lreach_reached _ _ _ _ L)as Rc.
assert(b=gc_body)as ->.
{ rewrite(Qdb.entry_body caller _ _ _ _ _(path_code _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(creation_packet_prefix_at_cut root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(receipt_handler_sender_cut input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(creation_bundle_prefix_at_cut cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(account_snapshot_frame a pre en bs tx Eq Spre))].
refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(packet_reservations_trans a pre en _ _ _ _ _ _ Pass(packet_reservations_frame pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@memory_globals HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical [strlit "start_child"]gc_body en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh(lreach_reached _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.declaration_base _ _ _ D)U P(reached_trans _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=sc_args)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdI9.

Module QdJa.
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
Import Qazk QgL.
Import QFm QSr Qjm Qdc QE3 Qij Qdo QiN QyY Qaq Qdm Qct QcW Qtd QzT QGv QkB QaCo Qai7 Qaa0 Q9b Q9a Q6X Q9m QaYn Qum Qsq QT7.
Import QF6 QvV QPO.


Import QayO.
Import QacC.

Import QiF.
Import QhW.
Import Qhr.
Import QgU.
Import Qajq QPp QaIl QbcS.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import QiV QkC.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.



Import QbO.

Import QbM.
Import QzA Qdy QeD.
Import QGN QFR Qt8 Qqr.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 Qfr QbB Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS Qaa QaF Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo QQ1 QW2 Qun Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb.
Import Qlb.
Import Qe6 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Import Qbn4 QaCv QPp Qajq.
Import QaEC QgL.
Import QmG QWf Qh6 Qjm Qdc Qas QiN QdT QaU Qbf Qc5 Qdm Qct Qak QQ QcW QzT Qai QJ Qac QkB QaMN Qaow QqY Qqs Qsq QQx Qalq Qhl QBZ QaQ QN QG QgK QT7 Q67 Qax.
Import QH2 Qar.
Import Qaf5 Qgy QyN QtD Q65 QgU Qeg QzE QaY QbcT QbgK.
Open Scope N_scope.
Import Qbua QdI9.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached QG.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(creation_handler d)h ->state_frame h=state_frame s ->pairs_ok(creation_handler d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
assert(Same:gas_cell s ev 168=gas_cell s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:linked_slot s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(rebase_child_rows_to_runtime s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(chain_regions s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdJa.

Module QaGy.
Import Q9A.
Import Qsi QOg Qis Qw9 Qqs QNx.
Import BBCopy QaP.
Import Qaa Qac QnY.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import Qiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaw QkC QnI QtH QgQ Qas Qc6 QjL Qg1 QU Qd9 QpT Qap QaU Qbf QbM QaK QCx QbB QQ QaS QdL Qai QeH Qjz QjI QhK QJ Qag QUB QZN QMs QDc Quf QHT Qpr Qm0 QPT QIK QKX QZW Q1Y QSI Qqm QrU QqS QdB QdE QeS QaQ QN Qkf QG QbD Qaz Qdp.
Import QUI Qol QQJ.
Import QoT QMD.
Import QhQ QqY QOf.
Import QKo Q1q QNL Qae Qak QCO QrB Qt9 Qb3 Qab.
Import QT QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2 QaE.
Import QQd Q4M QeD.
Import Qrx.
Import QFn.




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
Import Qae Qaq.
Import Qqb Qip Q2o QIx.
Import Qvy Qsd.


Import Qa9.
Import Qe6 QiV QkC QcW Qdm.
Import QaZ QgB Qc1 Qg1 QaB Qqp QbN.
Import Qa0 QqZ QbJ QAb Qqo.
Import QyL QtJ QpT Qdp Qu4 QDI QKa.
Import QdB Qo4 QIm QZ4 QhQ.
Import QacB Qac3 QakW QaAv QazF QWH QEE.
Import QZK QahD Qax0 QaNx Q9k QIK Q9B.
Import QKo QR5 QFn QZe QX2.
Import QXM QXU Qaoa.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QHQ QV2.

Import QWT.

Import QU.
Import Qas.

Import Qbf.
Import QbO.

Import QbM.
Import QzA Qax Qdy QeD.
Import QGN QFR QmG Qt8 Qeg Qqr QaU.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 QdL Qfr QbB Qc5 Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM.
Import QCO QrB.

Import QOe QY QT Qah Qca Qd6 Qdb QeW Qff QfH Qcm Qo9 QZ QsG QpK QaK Qct QxB QL8 Qmz QCk QMm QbS Qa4 QcZ QaS Qyc Qd2 QqV Qab QaO Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QJ Qac QmR Qco QuN QeS Qaa QaF QgK Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QgQ Qav Qdo Qak QQ1 QQ Qai QW2 QN Qun QG Q7m Q1M QKe QqT QtL QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi Q9Y Q9Z.
Import Qak0 QaBU QaaK Qabi Q9C QLM QBK QPw QSK QD0 QFc Qt9.
Import panSem.
Import QavM.
Import Qdk.
Import QPO.
Import Qaeg.
Import Qt6.
Import QA6.
Import QxV.
Import Qay.
Import QdO.
Import QaIl QrX Qsc Qvz QFz QBu Qfb Qak QQ.
Import Qlb.
Import QaU Qe6 Qbf Qc5 QHI QdL.
Import Qbn3 Qblt Qbt4 QbeO QbiH.
Open Scope N_scope.
Import Qbn4 Qajq.
Import QrB QkY QhV QbD Qjo QbiH Qblt QbeO QHI Qa9 QaXk QPp QbqI QbcT QaCv Q67.
Import Qa3R Qb6N QaIm Qbua Qc4U Qc4V QdI2 QdI5 QdJa.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>ends_late 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(frame_dispatch_call,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):metered_head x ->state_frame s=state_frame x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->len_aligned s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold active_child in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(spendable_below_weight x ev credit Act Pot)as Low.
split;[apply(len_aligned_keep x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,cell_nat,gas_cell in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=function_body(opcode_decl op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ loop_head_targets metered_heads))).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets & Meters)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=function_body(opcode_decl(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ loop_head_targets metered_heads))).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets & Meters)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=creation_handler d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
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
Example round_closed:forallb(through_entry(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart frame_iteration=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>ends_late 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)frame_iteration h ->evaluate(frame_iteration,h)=(None,t) ->pairs_ok frame_iteration h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>ends_late 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(frame_dispatch_call,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ stopped_rounds All))).
intros input ctxt s0 r ((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(reached_iteration_prefix start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=guest_table)by exact(reach_code start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(through_calls(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)frame_iteration h pre_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=guest_table)by exact(reach_code h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(completed_opcode f k h y t c args (bodyof f) ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->pairs_funded frame_iteration s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(covered_late 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(raised_reached 3 _ _ _ _ At)(raised_run 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(raised_reached 3 _ _ _ _ He))as V.
exact V.
Qed.
End QaGy.

Module QaXn.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QUj QQX Q9D QM1 Qbf QdG Qhm.
Import QarA.
Import Qaa6 Q37 Qacj.
Import QuS QauZ QXN Qv3.
Import Qe6.
Import words.
Import Qaxl.
Import QaEO.
Import QaIm Qal0 QrX Qsc.
Import QasB QaGy Qapi Qaua Qawa QaLI.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Lemma pre_entry {F} root (start:state 64 F) n:
returns_paid lean_rate root start run_body n ->
rate_holds lean_rate root start (with_pre n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body) by exact(f_equal body_of (eq_trans (eq_sym D) QaqI.run_decl)). subst body.
exact(P s R M H).
Qed.

Lemma funded_check:is_some (seeded_quote [with_pre pre_new] lean_rate marked_given [84;85;240;245] paid_ranges) funded_price=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Theorem done_rate:given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) lean_rate funded_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))]. }
exact(proj2(seeded_opcodes frame_iteration s [with_pre pre_new] lean_rate marked_given [84;85;240;245] paid_ranges funded_price
Gm (List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _))
(is_some_eq _ _ funded_check) s t j (reached_root _ _) M Heap E W)).
Qed.
End QaXn.

Module QdJb.
Import QHU QGz QoO Qis Qh5 QuA.
Import Qxr.
Import QgL.
Import QuE.
Import QwH.
Import Qq9.
Import QY QZ Qam.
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










Import QQQ.






Import Qiq Qah Qaf Qaa QBR.
Import Qw4.











Import QPG QRO.
Import QiB.
Import QJc QOM QP2 Qds Qn6 QdI Qdn.






Import QzZ Qbj Qmn Qcw Qd7 QfF QiP Qdu QrE QpC QCl.
Import QHU QoO.
Import Qxr.
Import QgL.

Import QwH.

Import QZ.
Import QbF Qn8 Qdh Qcb Qde Qo1 QkB QJt QJr QqC QvN QoC QbY QbA.
Import QRp QIg.
Import Ql2.
Import Qq6.
Import QFV QlW Qua QcA QnJ Qre Qio Qdf QlH QHw Qwh QnG QvD.
Import QQe QO3 Qus QpN Qvh Qhy QyJ Qsb Qby QHE QbE.
Import Qq9 QPu Qgy.
Import QRf QRg Qtf Qtx QaX Qyl QbW.
Import QGz Qj7.
Import QGy QNk QON.
Import QuA Qis QDU QPV QjX QQG QPk.
Import QLx QLT QPF QMW QOV Qh5.
Import QuE.
Import Qaw Ql9 QMq QCP Qd4 Qas QQP QuH Qid QT Qbl Qap QBT Qgo Qep Qrt QvJ Qtn Qa7 Qkz Qai QJ Qac Qzh Qt4 QQ7 QAi QaQ QN Qam QG Qaz Qp0 QqW Qpp Qsu Qfm QdJ.
Import QK7 QEZ QFY Qa3 Qbe QbK Qar QY QaJ QaH QU Qad.
Import QOW.
Import QSk Qbi Qiz QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp QUi.
Import QY1 QKy QcJ.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.

 
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QRi QavJ QavK QbYp Qb5M QaOq QaSd QaTd QaU0 QaSc QaW8 QaTe Qa1a Qa2n QaU1 Qbtp QceS.
Import QabZ QaQh.

 
Import QwW Qa2o QcG9 Qc3y.
Theorem scan_outer_origin input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>scan_high_arrays (history_cut arr) item p k \/Q p k in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock mid ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_seed_rows item seed (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first_head ->state_frame first_head=state_frame b ->evaluate(While outer_guard account_scan_body,first_head)=(None,mid) ->
reached builder_incorporation_call b storage_outer_tail mid ->
let High:=scan_high_arrays (history_cut arr) item in

input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len /\watched_band arr buf tx packet msg c len) ->apart_from Q item ->
(forall p k,seed p k ->forall c len,Q c len ->segment_apart c len p k) ->
(forall c len,Q c len ->source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)) ->
gas_cell mid tx 32=gas_cell b tx 32 /\
exists h0 outer sources,storage_iterator_directory mid tx h0 outer sources /\
runtime_tables_owning mid bs tx msg fence first(fun b n=>owns b n \/storage_iterator_segments sources b n) /\
forall inner,reached storage_outer_tail mid builder_storage_scan inner ->lower<=clock inner ->
(exists X,storage_iterator_rows inner h0 sources X) /\storage_outer_snapshot mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(site_account_scan input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed (fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)
as(Transport & StableB & SnapOuter & SepMid & _ & Link & Carry & Tx & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
destruct Use as(Above & SeedOf & Use);
pose proof(proj1 Use)as SrcUse;destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k (r & J & W & Part);pose proof(reusable_table_start tailfin h0 r p k (proj1(Rows r J W)) Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) builder_incorporation_call b _ _ (path_code _ _ C _ _ Build) eq_refl Site)).
change(FLOOKUP(globals(state_frame b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof(registered_scan_with_tables mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->source_carry b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)).
{ intros c len J;exact(Transport c len (band_beside bs _ _ _ _ _ _ _ (proj2(Each c len J)) ltac:(lia) ltac:(lia)) (Seed c len J)). }
set(Src:=storage_iterator_segments sources) in *.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p /\w2n p+k<=w2n h0).
{ intros p k (r & J & W & Part);destruct(Rows r J W)as((Base0 & Key0 & Wide0 & Cont) & _).
pose proof(reusable_table_start tailfin h0 r p k (proj1(Rows r J W)) Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(reusable_table_contents_segments tailfin h0 (table_address r) (table_bytes r) (table_stride r) _ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:runtime_tables_owning mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(runtime_combine mid bs tx msg fence first owns Q Src _ _).
- exact(runtime_meet mid bs tx msg fence first owns Q (proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(runtime_subset mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:history_reads_within mid dir(away_all Both)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
apply(reads_meet mid hp1 dir parts records zones Both Cat);intros p k [J|J].
- exact(carried_reads b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1 & Hi1).
exact(carried_region_reads b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J) ltac:(lia)). }
split;[exact(proj1(proj2(proj2 SnapOuter)))|].
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(output_descendant_nibble_origin input ctxt s0 fuel out b _ D Root (reached_trans _ _ _ _ _ _ Sys Build))) _);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->low_scan_words pl bo lo a).
{ intros a [E|(Top & Sp & Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,low_scan_words pl bo lo a ->scan_words start pl bo a).
{ intros a [E|(Top & Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as <-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->index_scan_word owns lo bs arr buf a).
{ intros a J;refine(low_words_selected bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a (Down a J));
[unfold lo;change(w2n sponge_frontier)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)builder_key=Some(ValWord buf)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) builder_incorporation_call b _ _ CodeB ltac:(vm_compute;reflexivity) Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->witness_cache_after_workspaces start w).
{ intros w Now;rewrite Name in Now;injection Now as <-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site)) U P KeyMid reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed) Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Space Name _ _)as Loop.
{ intros p k [J|(r & Ir & Wd & Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_ & _ & (_ & Slot) & _ & _ & (top & Rd) & _).
pose proof Now as(_ & _ & (_ & Slot') & _ & _ & (top' & Rd') & _).
apply(reusable_address_unique mid top' top actual item(fresh_instance_is_reusable mid top' actual Rd')
(fresh_instance_is_reusable mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_ & _ & _ & _ & _ & _ & _ & _ & TxF & FenceM & _).
refine(near_wide_context_set mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX) h ix Pt Nm Good c l Z)as(Low0 & Hi0 & Buf0 & Gap).
destruct J as[J|J].
+ pose proof(Gap p k(or_intror J))as G;unfold segment_apart in *;tauto.
+ pose proof(InFence p k J);right;lia.
- intros p k z l [J|J] Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k [J|J].
+ exact(proj2(Each p k J)).
+ pose proof(proj1(SrcSpan p k J));apply band_after_packet;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1 & _ & _ & RowsI & _) & _) & _ & Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End QdJb.

Module QdJc.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc.
Import QRi Qalu.
Import QHU QGz QoO Qis Qh5 QuA.
Import Qxr.
Import QgL.
Import QuE.
Import QwH.
Import Qq9.
Import QY QZ Qam.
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






Import QaR QaD.


Import QQQ.






Import Qiq Qah.
Import Qw4.











Import QPG QRO.
Import QiB.
Import QJc QOM QP2 Qds Qn6 QdI Qdn.






Import QzZ Qbj Qcw Qd7 QfF QiP Qdu QrE QpC QCl.







Import QbF Qn8 Qdh Qcb Qde Qo1 QkB QJt QJr QqC QvN QoC.
Import QRp QIg.
Import Ql2.
Import Qq6.
Import QFV QlW Qua QcA QnJ Qre Qio Qdf QlH QHw Qwh QnG QvD.
Import QQe QO3 Qus QpN Qvh Qhy QyJ Qsb Qby QHE QbE.
Import QPu Qgy.
Import QRf QRg Qtf Qtx QaX Qyl QbW.

Import QGy QNk QON.
Import QDU QPV QjX QQG QPk.
Import QLx QLT QPF QMW QOV.

Import Qaw Ql9 QMq QCP Qd4 Qas QQP QuH Qid Qbl Qap QBT Qgo Qep Qrt QvJ Qtn Qa7 Qkz Qai Qzh Qt4 QQ7 QAi QaQ QG Qaz Qp0 QqW Qpp Qsu QdJ.
Import QK7 QEZ QFY Qa3 Qbe QbK Qar QaJ QaH QU Qad.
Import QOW.
Import QSk Qbi Qiz QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp QUi.
Import QY1 QcJ.
Import QN QT Qaf QJ Qbo QbG QaG QaV Qmx QbY QbA Qau Qaq Qaa.
Import Qac Qdg.
Import Qcz.
Import QvI QeF.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR QZ Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc QgL QoO.
Import QRi Qalu.
Import QHU QGz Qis Qh5 QuA.
Import Qxr.
Import QuE.
Import QwH.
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
Import Qaw QcA Ql9 QbF Qby Qd4 Qas QuH Qid QT QU QnG Qbl Qn8 Qap QBT Qgo Qep Qrt QvJ Qtn Qdh Qa7 Qkz Qcb Qai Ql2 QJ Qde Qac Qo1 QkB QpN QJt QIg Qua Qzh QJr QqC QFV Qus Qt4 QvN QAi QnJ QEZ Qhy QN Qar QG Qaz Qp0 Qsb Qtx Qtf QqW Qpp Qsu QoC QbY QbA Qyl Qad Qgy QdJ QyJ.
Import QJK QFK QGe QaV Qay QBV Qa0 Qab8.
Import extra.
Import QRp.
Import Qq6.
Import QlW Qre Qio Qdf QlH QHw Qwh QvD.
Import QQe QO3 Qvh QHE QbE.
Import QK7 QPu.
Import QRf QRg QaX QbW.
Import QGy.
Import QOW QQQ.
Import Qiq QPF.
Import Qw4.
Import Qcw QbK.
Import QJc QpC QOM QP2 Qds Qdu Qdn.

Import QzZ Qbj QrE Qd7 QiP QCl.
Import QDU QPV QQG QPk.
Import QPG QNk QRO QON.
Import QLx Qiz.
Import QLT QMW QOV.
Import QMq QCP QQP QQ7.
Import QFY Qa3 Qbe QaJ.
Import QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp.
Import QUi.
Import QY1 QcJ.
Import QUJ Qs0 Qmd Qh6 QpN.
Import QH3 Qak8 Qml Qah Qbc QbN Qaf Qaa.
Import Qac.
Import Qasp QgX QrN QjX Qad.
Import Qbi QiB QX4 QaH Qar QacR Qby.
Import QdI Qn6 QfF Qhh.
Import Quj Qhy Ql2 QnG.
Import QE2.
Import QvI QeF QRz QNy Qae5 QabB QaAd.
Import Qa6b QEZ QSk QFV QJD QaQ Qaf6.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QqW Qpp Qsu QwW Qid QcfI.
 
Import QdJb Qgy.
Theorem builder_directory_floor packet input ctxt s0 fuel (sys en b first_head z:S) bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first_head ->state_frame first_head=state_frame b ->
evaluate(While outer_guard account_scan_body,first_head)=(None,z) ->lower<=clock z ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
packet_scan_entry packet sys out en b bs pl rows n bo arr) ->
entry_cache start en bs arr ->
reached builder_incorporation_call b storage_outer_tail z ->
exists tx msg fence first h0 outer sources,
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) /\
w2n tx+72<=w2n(table_address outer) /\storage_iterator_directory z tx h0 outer sources /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\forall p k,storage_iterator_segments sources p k ->owns p k) /\
forall inner,reached storage_outer_tail z builder_storage_scan inner ->lower<=clock inner ->
(exists X,storage_iterator_rows inner h0 sources X) /\storage_outer_snapshot z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n sponge_frontier)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(incorporation_after_output start en (proj1 M) R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(entry_scan_seed start en ws bs arr ltac:(lia) ltac:(lia) ltac:(lia) Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:heap_ptr_at b hp)by(change(heap_ptr_at(state_frame b)hp);rewrite Frame;exact PtE).
assert(WC:witness_storage_cache b hp ws item)by(change(witness_storage_cache(state_frame b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(path_clock_bound _ _ _ _ ToEn);pose proof(path_clock_bound _ _ _ _ Build);pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(transaction_setup_tables start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key setup_keys ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(setup_key_frame _ _ _ Code Route key J).
exact(setup_key_frame _ _ _ Code (reached_trans _ _ _ _ _ _ Route ToEn) key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _ (or_introl eq_refl)).
change(FLOOKUP(globals(state_frame en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(prior_directory_frame sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) DirKeep)
as(KeyDir & DirFrame).
destruct(transaction_setup_order start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)builder_key=Some(ValWord buf)).
{ rewrite(Keys _ (or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)builder_key=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf (Limit hcat Hcat)).
pose proof(scan_storage_origin sys b hcat Hcat (StRow hcat Hcat)
(Keys _ (or_intror(or_intror(or_introl eq_refl)))) Header)as Origin.
assert(IndexLow:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->segment_apart c l p k)by(intros c l []).
pose proof(restore_scan_registry sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:storage_key_order bs tx)by(unfold storage_key_order;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:iterator_publication tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(publish_history_iterator tailfin en bs tx msg fence first _ packet (w2n stop-w2n packet)
RunTabs (or_intror(conj eq_refl eq_refl)) Size FitPacket ltac:(lia) SameD SameB Words0 Keys0). }
assert(Bands:forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:segment_apart bs (w2n buf+64-w2n bs) p k).
{ refine(Move v prev w q OldCache Live bs (w2n buf+64-w2n bs) ltac:(lia) ltac:(lia) ltac:(lia) _ p k Seg).
intros a l J;destruct(Buffer a l J);unfold segment_apart;lia. }
unfold segment_apart in Gap;lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(scan_storage_protected sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet) msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold heap_ptr_at in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:heap_ptr_at en top).
{ change(heap_ptr_at(state_frame en)top);rewrite <-Frame;exact Htop. }
destruct(scan_directory_transport sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(builder_pair_from_origins sys b
(builder_index_origin_trans sys en b AcOrigin (builder_index_origin_frame en b Frame)) Origin Pair0)as Pair.
destruct(scan_entry_layout sys en b dir tx top accIndex v prev Frame Htop IName IReady (Transfer _ PrevReads) OldCache (fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->history_reads_within b dir (away_from c l))by(intros c l []).
assert(Limit0:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0 []. }
pose (Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold heap_ptr_at in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:live_cache en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(live_cache_same en b w0 i0 Live (f_equal(@memory_globals _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold heap_ptr_at in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:live_cache b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(history_select_seed item (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k []).
pose proof(set_seed_earlier sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub (proj1(Bands ws item LiveEntry)) ltac:(lia) ltac:(lia) ltac:(lia) TxPacket
(proj1 Cache) Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
assert(Words:forall a,system_early_catalog_cells pl bo a ->index_scan_word region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n sponge_frontier)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(registry_rows_at_builder sys b bs tx arr _ Inner Registry ltac:(lia) Snap)as Rb.
destruct(scan_outer_origin input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia) PL BO ltac:(lia) Msg Init KB Nib L ltac:(lia) ltac:(lia) Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia) Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia) Words (fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(OuterKept & h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split].
{ apply (Name (Build_record_table 32 20 24 8));[unfold tx_rows;cbn[List.In];tauto|].
change(gas_cell b tx 32=panSem.Word(table_address outer));rewrite <-OuterKept;exact(proj2(proj1(proj2 Dir0))). }
split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QdJc.

Module QbA3.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import QaiK QnA QUc QaY QWx QbB QaP Qah.
Import QGE QSw Qa0 Qbm QkP.
Import Qbu QaV QKl Qail Q9j Qb7 Qa5 QeC QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP QcV Qb4 Qqu QlZ QbZ QtO QEO QmF QY Qad Qae QdW Qay.
Import QkP Qac QH7 QQt QHa.
Import QhZ QMj QbI Qas QdH QeC Qjp Qbx Qat Q0f Qcy Qbh QaA QaY QbA.
Import QF3 Qml QcC Qa5 QaL QcI Qao.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Import finite_map.
Import panLang.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import SourceSemantics.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Import QabB QZH Qyr QTW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qsp QlZ Qp3 QQ Qai Qaf QcC QJ QtA QeF QN Qar QG Qdi Qi8 Qad Qau.
Import HostMemory.
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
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
Import QaA QkI QY Qub QaL QQ QcZ Qbh Qab Q7h QJ Que Qtg Qeu Qa5 QN QG Qo3 Qkp Qao QvU Q7P.
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh Qaa QcL.
Import Q74 QQ2 QPe Qdn QbF.
Import QuK Qkv QDj QbJ QaP Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qfm.
Import QBV QAq Qxw.
Import QkB QkL QbW Qky QvI Qiq QpN QoI.
Import QQR.
Import Q8l QKl QZH QnA QRz QNy QOw QabB QasA QaAd Qaf6.
Import QJD.
Import QwW Qid QHh QagV Qasf QakC QaQ QaR Qa2 Qbe QaJ Qar QaH Qaym.
Import QR8 Qapg Qa5b.
Import QavR QvP Qamk QawY Qsu Qpp QqW Qa5c QbAS QavN Q8L.
Open Scope N_scope.
Import QIp Qg5 QaX Qad QcE QaD QcO QnZ Qef QcHi QOX Qaci.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Import QaMe QxJ QeU.
Lemma outer_space {F}(s:state 64 F)hp r c:reusable_instance_ready s hp r ->
gas_cell s(table_address r)24=panSem.Word c ->
w2n(table_address r)+88+120*w2n c<=w2n hp.
Proof.
intros R C;destruct(ready_blocks s hp r R)as(_ & _ & d & D & _ & H & W & K).
rewrite C in D;injection D as <-.
destruct R as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Layout & _).
destruct Layout as((_ & A2 & _) & K1 & K2 & _).
set(cap:=array_capacity(table_arrays_at r))in *.
assert(Mr:(cap+1)*20<=(cap+1)*table_stride r)by(apply N.mul_le_mono_l;lia).
lia.
Qed.
Definition outer_delta {F}(sys z:state 64 F):Prop:=
exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot z tx 32 out /\leaf_table_slot z out 24 c /\
room z+160+120*w2n c<=room sys.
Lemma delta_from_directory (sys z:S) bs tx msg fence first owns h0 outer sources:
(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
w2n tx+72<=w2n(table_address outer) ->
runtime_tables_owning z bs tx msg fence first owns ->storage_iterator_directory z tx h0 outer sources ->
outer_delta sys z.
Proof.
intros Limit Floor Tabs Dir.
pose proof Dir as(Ts & Slot & _).
pose proof Tabs as(hp & old & fresh & warm & Hp & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Rdy & _) & _).
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot z tx 32(table_address r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & Away).
destruct(single_entries z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|]]].
pose proof(proj2 Slot)as So;rewrite (proj2 Sr) in So;injection So as Eq.
rewrite <-Eq in Floor.
pose proof(outer_space z hp r c Rr Cc)as End.
unfold room,heap_credit,heap_ptr_at in *;rewrite Hp;cbn [ValWord];rewrite (proj2(N.leb_le _ _) Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n heap_limit)eqn:Hi;
lia.
Qed.
End QbA3.

Module QbA4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QEV QaO QaF Qag Qga Qax Qdy Qce.
Import QaiK QUc QWx QbB.
Import QGE QSw Qa0 Qbm.
Import Qail Q9j Qb7 Qan.
Import Qbc Qcj QcV Qb4 Qqu QtO QEO QmF QdW Qay.
Import QkP QH7 QQt QHa.
Import QMj QbI Qas QdH Qbx Qat Q0f Qcy.
Import QF3 QcI.
Import QbN QjK QiQ QSo Qf0 Qih Qfb QG2 Qgc Qdg QSN.
Import Qh2 Qe9 Qcr QcF Qib QZ QS2 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Import Qyr QTW.
Import Qsm QmJ QT QU QbZ Qap Qsp QlZ Qp3 Qai QcC QtA QeF Qdi Qi8 Qad Qau.
Import Qrj QLg.
Import Qku QaD QaX Qam QaG QXc Qph QeC Qbu Qjp QaY QbY Qac QbA Qi4.
Import Qae.
Import Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
Import QaA QkI QY Qub QaL QQ QcZ Qbh Qab Q7h QJ Que Qtg Qeu Qa5 QN QG Qo3 Qkp Qao QvU Q7P.
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh Qaa QcL.
Import Q74 QQ2 QPe Qdn QbF.
Import QuK Qkv QDj QbJ QaP Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qfm.
Import QBV QAq Qxw.
Import QkB QkL QbW Qky QvI Qiq QpN QoI.
Import QQR.
Import Q8l QKl QZH QnA QRz QNy QOw QabB QasA QaAd.
Import QJD.
Import Qid QHh Qasf QakC QaQ QaR Qa2 Qbe QaJ Qar QaH Qaym.
Import QR8 Qapg Qa5b.
Import QavR QvP Qamk QawY Qsu Qpp QqW Qa5c QavN Q8L.
Import Qaf6 Qa7D QarX Qbt2 QaSi Qbxj QqH Qaoj Qlw Qvj QXr.
Import QagV QwW QbAS QaYG QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import QdJc QbA3.
Theorem delta_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
merge_scan_inputs start lower ->
forall sys (z:S),reached QG.entry_call start tx_body sys ->reached tx_body sys storage_outer_tail z ->lower+1<=clock z ->outer_delta sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(tail_origin sys z (path_code _ _ (proj1 M) _ _ Root) At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3;pose proof(path_clock_bound _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(count_initial_order input ctxt s0 k (lower+1) sys bo arr pl rows n bs cell D U P Places Root ltac:(lia) State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:entry_cache start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(count_owner_cache start sys o inc inc bs pl rows n bo arr M Root Route (ex_intro _ cell Cat) Cache _).
destruct(packet_scan_entry_from_work out start sys o inc inc bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(builder_directory_floor out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr (lower+1) D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA (ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Limit & Floor & Dir & (owns & Tabs & Cover) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work)). }
exact(delta_from_directory sys z1 bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir).
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_delta:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0) tx_body sys ->reached tx_body sys storage_outer_tail z ->outer_delta sys z).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys z Root At.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(delta_from_scans input ctxt s0 (k+1) 0 D U1 P1 Scans (more_clock 1 sys) (more_clock 1 z)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
End Facts.
End QbA4.

Module Qcf8.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc.
Import QRi Qalu.
Import QHU QGz QoO Qis Qh5 QuA.
Import Qxr.
Import QgL.
Import QuE.
Import QwH.
Import Qq9.
Import QY QZ Qam.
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









Import QQQ.






Import Qiq Qah.
Import Qw4.











Import QPG QRO.
Import QiB.
Import QJc QOM QP2 Qds Qn6 QdI Qdn.






Import QzZ Qbj Qcw Qd7 QfF QiP Qdu QrE QpC QCl.







Import QbF Qn8 Qdh Qcb Qde Qo1 QkB QJt QJr QqC QvN QoC.
Import QRp QIg.
Import Ql2.
Import Qq6.
Import QFV QlW Qua QcA QnJ Qre Qio Qdf QlH QHw Qwh QnG QvD.
Import QQe QO3 Qus QpN Qvh Qhy QyJ Qsb Qby QHE QbE.
Import QPu Qgy.
Import QRf QRg Qtf Qtx QaX Qyl QbW.

Import QGy QNk QON.
Import QDU QPV QjX QQG QPk.
Import QLx QLT QPF QMW QOV.

Import Qaw Ql9 QMq QCP Qd4 Qas QQP QuH Qid Qbl Qap QBT Qgo Qep Qrt QvJ Qtn Qa7 Qkz Qai Qzh Qt4 QQ7 QAi QaQ QG Qaz Qp0 QqW Qpp Qsu QdJ.
Import QK7 QEZ QFY Qa3 Qbe QbK Qar QaJ QaH QU Qad.
Import QOW.
Import QSk Qbi Qiz QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp QUi.
Import QY1 QcJ.
Import QN QT Qaf QJ Qbo QbG QaG QaV Qmx QbY QbA Qau Qaq Qaa.
Import Qac Qdg.
Import Qcz.
Import QvI QeF.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR QZ Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc QgL QoO.
Import QRi Qalu.
Import QHU QGz Qis Qh5 QuA.
Import Qxr.
Import QuE.
Import QwH.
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
Import Qaw QcA Ql9 QbF Qby Qd4 Qas QuH Qid QT QU QnG Qbl Qn8 Qap QBT Qgo Qep Qrt QvJ Qtn Qdh Qa7 Qkz Qcb Qai Ql2 QJ Qde Qac Qo1 QkB QpN QJt QIg Qua Qzh QJr QqC QFV Qus Qt4 QvN QAi QnJ QEZ Qhy QN Qar QG Qaz Qp0 Qsb Qtx Qtf QqW Qpp Qsu QoC QbY QbA Qyl Qad Qgy QdJ QyJ.
Import QJK QFK QGe QaV Qay QBV Qa0 Qab8.
Import extra.
Import QRp.
Import Qq6.
Import QlW Qre Qio Qdf QlH QHw Qwh QvD.
Import QQe QO3 Qvh QHE QbE.
Import QK7 QPu.
Import QRf QRg QaX QbW.
Import QGy.
Import QOW QQQ.
Import Qiq QPF.
Import Qw4.
Import Qcw QbK.
Import QJc QpC QOM QP2 Qds Qdu Qdn.

Import QzZ Qbj QrE Qd7 QiP QCl.
Import QDU QPV QQG QPk.
Import QPG QNk QRO QON.
Import QLx Qiz.
Import QLT QMW QOV.
Import QMq QCP QQP QQ7.
Import QFY Qa3 Qbe QaJ.
Import QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp.
Import QUi.
Import QY1 QcJ.
Import QUJ Qs0 Qmd Qh6 QpN.
Import QH3 Qak8 Qml Qah Qbc QbN Qaf Qaa.
Import Qac.
Import Qasp QgX QrN QjX Qad.
Import Qbi QiB QX4 QaH Qar QacR Qby.
Import QdI Qn6 QfF Qhh.
Import Quj Qhy Ql2 QnG.
Import QE2.
Import QvI QeF QRz QNy Qae5 QabB QaAd.
Import Qa6b QEZ QSk QFV QJD QaQ Qaf6.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QqW Qpp Qsu QwW Qid QcfI.
Import Qlf.
Import Qav3 Qa7P QbY.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
 
Import QaMe.
Theorem joint_system_directory input ctxt s0 fuel (sys out en b first_head z:S) packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out body sys ->reached body sys system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->
reached builder_incorporation_call b (While outer_guard account_scan_body) first_head ->state_frame first_head=state_frame b ->
evaluate(While outer_guard account_scan_body,first_head)=(None,z) ->lower<=clock z ->
reached builder_incorporation_call b storage_outer_tail z ->open_scan_facts start sys out en packet bs pl rows n bo arr ->
exists tx msg fence first h0 outer sources,storage_iterator_directory z tx h0 outer sources /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\ (forall p k,storage_iterator_segments sources p k ->owns p k)) /\
forall inner,reached storage_outer_tail z builder_storage_scan inner ->lower<=clock inner ->
(exists X,storage_iterator_rows inner h0 sources X) /\storage_outer_snapshot z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site
(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:witness_cache_after_workspaces start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ Code ltac:(vm_compute;reflexivity) ToEn)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k R Piece);lia. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat (fun c l (J:Q c l)=>match J with end)). }
destruct(history_select_seed item (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
pose proof(set_seed_earlier sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q
(fun p k (J:Q p k)=>match J with end) Limit0 (fun _ _ _ _ _ _ _ _ p0 k0 (J:Q p0 k0)=>match J with end)
Seed Frame LiveEntry SourcePub (proj1(Bands ws item LiveEntry)) ltac:(lia) ltac:(lia) ltac:(lia) TxPacket
(proj1 Cache) Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G) ltac:(now rewrite G) L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia) Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words (fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qcf8.

Module Qcf9.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import QaiK QnA QUc QaY QWx QbB QaP Qah.
Import QGE QSw Qa0 Qbm QkP.
Import Qbu QaV QKl Qail Q9j Qb7 Qa5 QeC QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import Qab Qbc Qcj QaP QcV Qb4 Qqu QlZ QbZ QtO QEO QmF QdW Qay.
Import QkP QH7 QQt QHa.
Import QhZ QMj QbI Qas QdH QeC Qjp Qbx Qat Q0f Qcy QaA QaY.
Import QF3 Qml QcC Qa5 QaL QcI Qao.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Import QabB QZH Qyr QTW.
Import finite_map alist.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qsp QlZ Qp3 QQ Qai Qaf QcC QJ QtA QeF QN Qar QG Qdi Qi8 Qad Qau.
Import HostMemory.
Import Qrj QLg.
Import Qku QaD QaX Qam QaG QXc Qph QeC Qbu Qjp QaY Qac Qi4.
Import Qae.
Import Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
Import QaA QkI QY Qub QaL QQ QcZ Qbh Qab Q7h QJ Que Qtg Qeu Qa5 QN QG Qo3 Qkp Qao QvU Q7P.
Import Qs0 Qby Qaz.
Import Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh Qaa QcL.
Import Q74 QQ2 QPe Qdn QbF.
Import QuK Qkv QDj QbJ QaP Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qfm.
Import QBV QAq Qxw.
Import QkB QkL QbW Qky QvI Qiq QpN QoI.
Import QQR.
Import Q8l QKl QZH QnA QRz QNy QOw QabB QasA QaAd Qaf6.
Import QJD.
Import QwW Qid QHh QagV Qasf QakC QaQ QaR Qa2 Qbe QaJ Qar QaH Qaym.
Import QIp.
Import QR8 Qapg Qa5b.
Import QavR QvP Qamk QawY Qsu Qpp QqW Qa5c QavN Q8L.
Import QhQ Qmd Qai QdE QbY QbA.
Import QXX Qaci Qa7P QbqF QbnY QbiD.
Import Basic Ast HostMemory.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import QaFi.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Import QaV3 Qa5e QbY QbA QaYG.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QVW Qao Qaf QbeM.
Import QbZi QazH Qblo QbiF Qa2y QaV3 Q44 QaPn QaFi QbnY QbqF Qa7P QbiD QOX QXX Qsc QrX QFz Qvz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
 
Import QbI8 Qcf8 QaMe.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start(lower+1).
Hypothesis P:saved_pair_words QG.entry_call start(lower+1).
Hypothesis Seeds:payment_seeds start(lower+1).
Hypothesis Txs:later_transaction_returns start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D).
Theorem joint_outer sys0 (z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 storage_outer_tail z ->lower+1+1<=clock z ->joint_at (lower+1+1) z.
Proof.
intros Root0 At Time.
pose proof(declaration_base _ _ _ D)as Base.
destruct(sys_tail_origin sys0 z(path_code _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(path_clock_bound _ _ _ _ Visit)as T2;pose proof(path_clock_bound _ _ _ _ Build)as T3.
destruct(system_merge_facts input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys & out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys system_incorporate_call inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)
as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs & Cover) & All).
refine(joint_from_directory start z1 bs tx msg fence first owns h0 outer sources _ M (reached_trans _ _ _ _ _ _ Root0 At) Tabs Cover Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
End At.
Theorem joint_system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
(forall inc (b:S),reached sys_body sys system_incorporate_then_mark inc ->reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_at b) /\
(forall z,reached sys_body sys storage_outer_tail z ->joint_counts z)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _(covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order(set_clock(k+2)s0)M B(live_saved_pairs_sound _(proj1 M)Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split.
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 inc)(more_clock 2 b)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ Route)(more_reached 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros z At.
exact(joint_more 2 z(joint_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(more_clock 2 sys)(more_clock 2 z)
(more_reached 2 _ _ _ _ Root)(more_reached 2 _ _ _ _ At)(N.le_add_l _ _))).
Qed.
Definition system_tail:N:=tail_joint storage_row_price.
Definition system_builder_literal:N:=Eval vm_compute in builder_paid_price system_tail.
Lemma system_builder_literal_eq:builder_paid_price system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->paid_at C s p b ->paid_at C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
returns_paid storage_rate sys_body sys(function_body guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ joint_system_tables storage_row_rate))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys builder_program s)in At;change(paid_at storage_rate s builder_program system_builder_literal).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(system_builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
refine(tail_joint_paid storage_rate z storage_row_price Mz Hz (Outer z Az) _).
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
Qed.
Print system_builder_literal.
End Qcf9.

Module QcHQ.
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
Import QG Qow Qoo QlN QMu Qaah.
Import QaO QaF QN0 QN QT QQ QJ Qak Qhg QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3 QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS.
Import QHW Q7r Q92 Qaai Qbf Qyj QSD QGP Qxl Qly QcH Qaa7 QgF QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao Qph QB9 QHt Qr4 Qax QIj.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz QPx Qak1.
Import QbB QyO QoB QgS Qf4.
Import QgT Qaa.

Import Qalg QxJ Qaor Q4N Qamu Qac7 Q2a QJ Qaa.
Import Qamg Qanz Qaic QapA.
Import QapB Qaoc Qvz QyH QacH.
Import Qaos QaoN QKP.
Import Qap9.
Import Qaod QwW QaK1 Qaqr Q44.
Open Scope N_scope.
Import Qv3 Q2a QQX QaLI Qac7 Q8L QUj QbI8 QazH Qa2y Qa2w Qcf9.
Definition economical_price:N:=5888701109531761.
Lemma economical_checked:QKP.paid_quote (normal_lookup entry_map) ws_layers storage_scan_body=Some economical_price.
Proof. vm_cast_no_check(eq_refl(Some economical_price)). Qed.
Local Opaque normal_lookup entry_map QKP.paid_quote.
Theorem economical_rate:covered_starts(fun _ _ s0 k=>returns_paid witness_rate QG.entry_call(set_clock k s0)storage_scan_body economical_price).
Proof.
refine(covered_map _ _ _ (covered_both _ _ decoder_capped ws_environment));intros input ctxt s0 k (D & Env).
refine(QKP.paid_quote_ok _ _ _ _ _ _ _ (entry_env _ _ _) Env economical_checked).

intros ps p sh E;change(fst decoder_fact)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "decode_witness_to_mpt"))=Some QDy.decoder_body) by (vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End QcHQ.

Module Qc41.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QbA3 QxJ Q44 QaV3.
Import QcHQ.
 
Definition scan_byte:N:=86000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:statement_steps outer_loop+row_cost economical_price 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost economical_price n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof (N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(statement_steps outer_loop+row_cost 0 0).
revert H;generalize((statement_steps outer_loop+row_cost economical_price 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F) d:
mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->
room sys<=room z+d ->
returns_paid C storage_outer_tail z storage_scan_body economical_price ->
paid_at C z storage_outer_tail(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound) D Pay.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite (proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite (proj2 Cell)in Y;injection Y as <-.
refine(at_mono C z _ _ _(tail_paid C z economical_price tx out m 1747626 M H Pay Ts Slot Cell _) _).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qc41.

Module QaU9.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV3 Qa5e QbY QbA QaYG.
Import HostMemory.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QrX Qsc Qvz QVW Qao Qaf QazH Qblo QbeM QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa2y QbA4 Qc41 QcHQ Qaic QxJ.
Definition tx_rate:N:=7000000000000000000.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid tx_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at tx_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QaU9.

Module Qcry.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.






Import Qanc QalZ Qaph.
Open Scope N_scope.
Import ListNotations.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaIk QatZ QKP.
Import Qavo.
Theorem system_rated_frames rate cheap dear:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) rate cheap) ->covered_paid rate frame_iteration dear ->
covered_paid rate (function_body guestFn_run_frames) (ledger_total 98 cheap dear regular_root_credit (regular_root_credit+98)).
Proof.
intros Cs Cc Split Dear.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup Split)(covered_both _ _ (covered_both _ _ Dear rounds_open_credit)
(covered_both _ _ covered_facts(covered_later _ 3(covered_both _ _ covered_facts covered_histories)))))).
intros input ctxt s0 k ((D & Rounds) & (Row & Fund) & Facts & Late & Meter & _).
unfold start_setup in D;unfold start_facts in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(raised_premises input ctxt s0 (k+3) D Meter Checked)as Prem.
refine(ledger_run_frames _ _ open_potential 98 cheap dear rate ltac:(lia) Pay (rated_rounds input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)
Row _ _ _ Fund).
intros s t q Me G;exact(open_potential_data s t q Me G).
Qed.

Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn.
Definition low_total:N:=Eval vm_compute in ledger_total 98 funded_price revert_exit regular_root_credit (regular_root_credit+98).
Theorem low_frames:given_in_rounds round_given ->covered_paid lean_rate (function_body guestFn_run_frames) low_total.
Proof.
intros G;change low_total with(ledger_total 98 funded_price revert_exit regular_root_credit (regular_root_credit+98)).
refine(system_rated_frames _ _ _ _ _ (done_rate G)(revert_dear all_marked G));vm_compute;discriminate.
Qed.
End Qcry.

Module QbN6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE QbY QbA.
Import QaFi.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qay Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QPp Qay QdO Qvz QFz.
Import Qbf QbM Qalf QadR QaSn QaZ3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7C Qdb Qa1k.
Import QMQ QU QaRi QbNU QaS Qd2 Qn2 QbtL QaR5.
Import Qc2S QbJc Qawa Qajp Qaqr.
Lemma zero_work (start e:S):mapped start ->
reached QG.entry_call start clear_storage e ->
empty_transaction_storage e ->Qf4.work_at e counted_destroy_body (destroy_counted 0).
Proof.
intros M R (tx & tab & Ts & (_ & Slot) & Root).
destruct storage_origins as(D & P & Top & Off).
destruct(reached_incoming destroy_mark (fun _=>false)storage_name D P QG.entry_call start e clear_storage (proj1 M) Top Off R destroy_matches)
as(p & u & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
unfold storage_name in N;apply bool_decide_spec in N;subst f.
destruct(destroy_binds u _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) En)as(_ & a & A).
refine(counted_destroy_work e 0(path_mapped _ _ _ _ M R) _ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _ (or_introl Root))));rewrite E;exact A.
Qed.

Theorem sign_marked:budget_inside (function_body guestFn_set_delegation) destroy_program marked_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (covered_more 1 _ covered_writer_one))).
intros input ctxt s0 k ((M & _) & Writers) en At e r t j R Me E N W.
destruct(delegation_depth_origin _ _ (proj1 M) At)as(depth & Site & V).
destruct(preparation_origin _ _ (proj1 M) Site)as(prep & Rp & Step & Same).
destruct(Writers _ _ _ (more_reached 1 _ _ _ _ Rp)(more_reached 1 _ _ _ _ Step) Same (more_reached 1 _ _ _ _ V))as(_ & _ & _ & Empty & _).
eapply N.le_trans.
- refine(zero_work _ _ M (reached_trans _ _ _ _ _ _ At R) _ r t j E N W).
exact(Empty _ (more_reached 1 _ _ _ _ R) ltac:(change(1<=clock e+1);lia)).
- vm_compute;discriminate.
Qed.
End QbN6.

Module QaUa.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp4 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj Qdl QiS Qps Qb8 Qjb QaR Qcx Qne QaP Ql6 QnQ Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QcH Qak Qav QhL QcB Qe8 QgZ Qcg Qb4 Qao Qml Qab QaI Qdy QgV Qax QaY Qdk Qfb QeZ QaT9 QaUl QfY QcG Qbs QaO QaF Qac QgO Qai QbN Qhi Qag.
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
Import QN QT Qhm QG Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import Q07 QyH QdG QaF QQ QJ Qv3 QKP.

Import QaK1 QaRd QQX QUj Q4N QaDA QaDC QbNP QrX Qwz QDy QbV QJ QaqI QgF Q37.
Import QaXh QaTl Q2a Qvz Qsc Qbf Qacj Qal0 Qajp Qany QadR Qalf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Import Qaqr Qaww QUj Qcry QaLI QbN6 Qapi QQX QaDA.
Lemma sign_check:is_some (delegation_rate lean_rate (auth_map marked_given)) delegation_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque delegation_rate auth_map.
Theorem delegation_paid_lower:signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid lean_rate QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) delegation_flat).
Proof.
intros O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(delegation_rate_ok (function_body guestFn_set_delegation) s lean_rate (auth_map marked_given) _ delegation_flat (is_some_eq _ _ sign_check) s(reached_root _ _)).
exact(with_sign_ok _ _ _ (upper_env (function_body guestFn_set_delegation) s marked_given Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",delegation_flat)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over message_list) low_seed chain_names with Some l=>l|None=>[] end.
Lemma low_rows_are:row_table [] (full_over message_list) low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check (eq_refl (Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall (given_on root start) message_list ->returns_paid lean_rate root start (function_body guestFn_run_frames) low_total ->
returns_paid lean_rate root start (function_body guestFn_set_delegation) delegation_flat ->paid_env lean_rate root start (rate_of low_rows).
Proof.
intros G R D;refine(row_table_ok lean_rate root start [] (full_over message_list) chain_names (full_over_ok root start message_list G) (List.Forall_nil _) low_seed low_rows _ low_rows_are).
refine(paid_env_put lean_rate root start [(strlit "set_delegation",delegation_flat)] _ _ _ _);[refine(paid_env_put lean_rate root start [] _ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof delegation_decl as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:covered_budget destroy_program destroy_given ->blob_price_fine ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall (given_on QG.entry_call start) message_list /\paid_env lean_rate QG.entry_call start (rate_of low_rows)).
Proof.
intros A C;pose proof(low_frames(rounds_given_from(budget_within frame_iteration _ _ A)C))as R.
pose proof(delegation_paid_lower(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C))as D.
refine(covered_map _ _ _(covered_both _ _ (base_given_at A C)(covered_both _ _ R D))).
intros input ctxt s0 k (G & Hr & Hd);cbv zeta;pose proof(message_list_ok _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QaUa.

Module Qb6S.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.






Import Qanc QalZ Qaph.
Open Scope N_scope.
Import ListNotations.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Import QaU8 Qav9 Qapi Qaua QasB QaLI QaXm QaXn QaU9 QazH QaUa Qaww QaDA.
Definition joint_frames_total:N:=Eval vm_compute in ledger_total 98 funded_price revert_exit tx_credit (tx_credit+98).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid lean_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total).
Theorem joint_frames:given_in_rounds round_given ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid lean_rate tx_body sys (function_body guestFn_run_frames) (ledger_total 98 funded_price revert_exit tx_credit (tx_credit+98)))).
refine(hot_frames_from lean_rate funded_price revert_exit _ _ (done_rate G) (revert_dear all_marked G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:covered_budget destroy_program destroy_given ->blob_price_fine ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(rounds_given_from(budget_within frame_iteration _ _ A)C)). Qed.

Lemma raise_tx {F} root (start:state 64 F) p n:floor_ok p=true ->returns_paid lean_rate root start p n ->returns_paid tx_rate root start p n.
Proof. intros Ok R s At M H;exact(rate_at lean_rate tx_rate s p n ltac:(vm_compute;discriminate) Ok M H (R s At M H)). Qed.
Theorem tx_frame_seed:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) /\
returns_paid tx_rate QG.entry_call start (function_body guestFn_set_delegation) delegation_flat).
Proof.
intros A C;refine(covered_map _ _ _ (covered_both _ _ (joint_frames_hold A C)(delegation_paid_lower(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k (R & D);split.
- intros sys Root;refine(raise_tx _ _ _ _ _ (R sys Root));vm_compute;reflexivity.
- refine(raise_tx _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
End Qb6S.

Module QcHR.
Import QGw Qt9 QAb QY QC4 Qvy Qd6 Qwv QNB QhB QjA Qc1.
Import Q3w Qqo Q30 QR2 QUG Qnu QHA QdT QcY QZ Qaq Qdm.
Import QaK QeD Qa0 Qb3 QcW QdL QrS QdM QBK QWH Q5X.
Import QZK Qqb Qy7 Q0n QakW Qsd Qac QaC2 QaEK QH3 QaD7 QaD5.
Import QaEL QaEM QaC3 QbE QKD Q4l QKa Qa9 QjF QIx Qad Qae.
Import Basic.
Import Qhm Qav Qph Qao QIj QHt QuY QrV Qr4 QzC QwW Qid.
Import QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX Qv4.
Import QBy QQ3 QgF QvK QWK QaFZ.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOP QXf QKA QsK QGN QgQ QT QL9 QNT Qj4.
Import QU Qm4 QFE QaU Qec QiW QbM QH9 Qaj Qak QaG QVS QPq.
Import QPz Qa4 QpV QQ QgB QaCr QaCY QaCZ QaC0 QaAy QaBt Qap7 QaBs.
Import QaCs Qaq4 QaC1 QaCu QazG QaCt QGi Q0q Q2Q Qrn Qab Qtd.
Import QeH Qol QPA Qun Qsw QkY QA6 Qaoq Qas7 Qasd.
Import QLM Qs7 Qagn QNu Qanw QF7 QatW QEE Qage.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QoZ.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0V Q9o QnY QkC QoT QkF Qb1 Qxq.
Import QzB Qoo QgS Qmd QoB Qai.
Import Qow Qjz QjI QhK Qt6 QhQ QAz QlN.
Import QeS QMt QB8 Qy3 Qzg QqT QtL QYT QvV QMr QJF.
Import QAQ QvG QA5 QAK QzU QasO QaP QPw QZi.
Import Qnb Qaa QN Qaxk Qaq3 QaxI Qav7 QaAA QaGx Qayn QCc Qazj.
Import QRu QSX Qaz QalG QrB QhV Qob QaS QdG QaF QaO.
Import QN0 QJ QbO QhS QaB Qc5 Qbf Qfr QrG QdE Qax6.
Import Qax5 QbB QQn QaCW Qwz QBu QrX Qsc Qvz QFz QVW Qase.
Import QaAB Qarz QasP Qdy QE1 Qtw Qauq Q35 QMi Qdk Qfb.
Import Qax QTo Qks Qi0 QbD QaBu Qpk QaDB QaD9 QaEa QaF0 Qap8.
Import QUj QQX Qan Qavm QaAz QeL Qbp QO9 QJf QeX Qmf.
Import QbC QxJ Qv3 QKP QaDC QaKh Qaq5 Qacj Q9D Qanc QalZ Qaph.






Import Qanc QalZ Qaph.
Open Scope N_scope.
Import ListNotations.
Import Qal0 Q44 Qajp Qany Qaqr QaOy QaPs.
Import QaJB QaJ9 Q1D Qt6 Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaIk QatZ QKP.
Import QaXl Qavo.
Definition joint_frames_total:N:=Eval vm_compute in ledger_total 98 paid_opcode_total joint_price tx_credit (tx_credit+98).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid heap_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total).
Theorem joint_frames:given_in_rounds round_given ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid round_rate tx_body sys (function_body guestFn_run_frames) (ledger_total 98 paid_opcode_total joint_price tx_credit (tx_credit+98)))).
refine(hot_frames_from round_rate paid_opcode_total joint_price _ _ (near_rated G) (joint_dear G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:covered_budget destroy_program destroy_given ->blob_price_fine ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(rounds_given_from(budget_within frame_iteration _ _ A)C)). Qed.
End QcHR.

Module QbZE.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import Qblm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QPx Qa1f QaT8 QaYF Qa1h QbcQ Qbll QYe QY8 QaM.
Import Qv3 QKP QaK1 QaRd QQX QUj Q4N Qwz QDy QarX QaSi Qa6u Qao Qb4 QdG.
Import Qaqr QaXi QaIk QbgJ Qbxk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbN1 QcHR.






















Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque full_over message_list message_rows row_table row_price row_quote marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price del_paid_price deep_quote.




End Transaction.
End QbZE.

Module QdJd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.

Import SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import QaM QOo.
Import QZ QRr QcG QaF QaO.
Import string.
Import mlstring.
Import Ast.
Import QRr QcG QaF QaO QZ0 QT Qyi.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import QZC Qd2 QQ QaF QaO QgF QdG Qhm QcG Qbf Qpw Qaa QJ Qbu Qgz QaA Qcy Qa5 Qao Qbs QgT.
Import Qbof Qbog QbAQ QaL Qci QU QW4.
Import QkS Qgu QOo Qd0 Qyi Q2s QaU5.
Import QuS QM1 QaqI Q5H QXN QalY Qanx QaV0 QamE Q37 Qanb QaMd QUj.
Import QE4 QrX Qsc Qwz.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qaww QQX QxJ Qv3 QauY.
Open Scope N_scope.
Import QgT Q1u QbTq QwW QaDA QaLG QaIj.

Import Q2a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qaod Qaic Q44 QazH.
Section Read.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Theorem read_paid a n m b:reached_budget root start(function_body guestFn_ws_storage_root_of)a ->reached_budget root start(function_body guestFn_memeq)n ->
returns_paid C root start read_rest m ->m<=b+56*C ->
statement_steps read_rest+(n+100)<=b ->
returns_paid C root start read_body(statement_steps read_body+(a+b)).
Proof.
intros A N0 Rest Le Small s Re M H.
change(paid_from C(room s)s(DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]read_rest)(statement_steps read_body+(a+b))).
refine(bind_from C(room s)_ _ _ _ _ s a b M H(N.le_refl _)_ _).
{ intros body ls rt En;pose proof(called_code _ _ _ _ _ _ _ M En root_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(A _ r t k(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ _ _ _ _ En))M E good W)]. }
intros body ls rt v z En B S1 S2 Mz Hz Rz;pose proof(called_code _ _ _ _ _ _ _ M En root_code)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B S1 S2):reached root start read_rest _)as Ru.
set(u:=set_var(strlit "root")v(set_locals(locals s)z))in *.
assert(Mu:mapped u)by exact Mz;assert(Hu:has_heap u)by exact Hz;change(room z)with(room u)in Rz.
destruct(root_keeps(set_locals ls(dec_clock s))z v M H B)as[Em|Kept].
2:{ change(room z)with(room u)in Kept;change(room(set_locals ls(dec_clock s)))with(room s)in Kept.
intros r t k E good W;destruct(Rest u Ru Mu Hu r t k E good W)as(P & Y);split;[nia|exact Y]. }
assert(Vr:FLOOKUP(locals u)(strlit "root")=Some v)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
change(FLOOKUP(globals u)(strlit "empty_trie_root")=Some v)in Em.
assert(V:exists w,v=ValWord w)by(destruct v as[[w]| |];try discriminate S1;exists w;reflexivity);destruct V as(w & ->).
assert(Args:forall vs,extra.OPT_MMAP(eval u)[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]=Some vs ->vs=[ValWord w;ValWord w;ValWord(n2w 32)]).
{ intros vs X;cbn[extra.OPT_MMAP eval]in X;rewrite Vr,Em in X;now injection X. }
assert(Small':b=statement_steps read_rest+(n+(b-(statement_steps read_rest+n))))by lia;rewrite Small'.
change(paid_from C(room s)u(DecCall(strlit "eq")One(strlit "memeq")[Var Local(strlit "root");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)]read_same)(statement_steps read_rest+(n+(b-(statement_steps read_rest+n))))).
refine(bind_from C(room s)_ _ _ _ _ u n _ Mu Hu Rz _ _).
{ intros body ls1 rt1 En1;pose proof(called_code _ _ _ _ _ _ _ Mu En1 equal_code)as ->.
split;[vm_compute;reflexivity|intros r t k E good W;exact(N0 _ r t k(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ _ _ _ _ En1))Mu E good W)]. }
intros body ls1 rt1 v1 z1 En1 B1 _ _ Mz1 Hz1 Rz1;pose proof(called_code _ _ _ _ _ _ _ Mu En1 equal_code)as ->.
assert(Pt:pointers(set_locals ls1(dec_clock u))w).
{ destruct En1 as(vs & X & L & _);apply Args in X;subst vs;unfold lookup_code in L;rewrite(proj1 Mu),QL2.memeq_lookup in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _.
split;reflexivity. }
pose proof(memeq_self _ z1 w v1 Pt B1)as ->.
set(u2:=set_var(strlit "eq")(ValWord(n2w 1))(set_locals(locals u)z1)).
assert(Hu2:has_heap u2)by exact Hz1;change(room z1)with(room u2)in Rz1.
assert(G2:eval u2(Cmp NotEqual(Var Local(strlit "eq"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ assert(Q:FLOOKUP(locals u2)(strlit "eq")=Some(ValWord(n2w 1)))by(unfold u2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
cbn[eval];rewrite Q;vm_compute;reflexivity. }
assert(Nz:n2w 1<>(n2w 0:word 64)).
{ intro X;pose proof(eq_refl:w2n(n2w 1:word 64)=1)as W1;rewrite X in W1;assert(W0:w2n(n2w 0:word 64)=0)by reflexivity;rewrite W0 in W1;lia. }
set(zero:=panLang.Const(n2w 0):exp 64).
pose proof(leave_from C(room s)u2(Cmp NotEqual(Var Local(strlit "eq"))zero)(panLang.RStruct[zero;zero;zero;zero])read_tail(n2w 1)
(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)])Hu2(N.le_trans _ _ _ Rz1 Rz)G2 Nz eq_refl eq_refl)as X.
intros r t k E good W;destruct(X r t k E good W)as(X1 & X2);split;[|exact X2].
eapply N.le_trans;[exact X1|apply N.add_le_mono_r].
match goal with |-?l<=_=>assert(Lc:l<=100)by(apply N.leb_le;vm_compute;reflexivity) end;lia.
Qed.
End Read.
Definition rest_quote:=QKP.paid_quote(normal_lookup entry_map) ws_layers read_rest.
Eval vm_compute in rest_quote.
End QdJd.

Module Qcga.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.

Import SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import QaM QOo.
Import QZ QRr QcG QaF QaO.
Import string.
Import mlstring.
Import Ast.
Import QRr QcG QaF QaO QZ0 QT Qyi.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import QZC Qd2 QQ QaF QaO QgF QdG Qhm QcG Qbf Qpw Qaa QJ Qbu Qgz QaA Qcy Qa5 Qao Qbs QgT.
Import Qbof Qbog QbAQ QaL Qci QU QW4.
Import QkS Qgu QOo Qd0 Qyi Q2s QaU5.
Import QuS QM1 QaqI Q5H QXN QalY Qanx QaV0 QamE Q37 Qanb QaMd QUj.
Import QE4 QrX Qsc Qwz.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qaww QQX QxJ Qv3 QauY.
Open Scope N_scope.
Import QgT Q1u QbTq QwW QaDA QaLG QaIj.

Import Q2a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qaod Qaic Q44 QazH QdJd.
Definition read_flat:=(plain_at entry_map(function_body guestFn_ws_storage_root_of),normal_lookup entry_map(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(statement_steps read_rest+(n+100))(m-56*C) in Some(statement_steps read_body+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name) then read_price C else None.
Definition pre_price C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(low_rate C)no_mark 60(function_body guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name) then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(top_rate C)no_mark 60(function_body guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name) then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(plain_at entry_map)(normal_lookup entry_map)(full_rate C)no_mark 60 storage_scan_body.
Local Opaque sharp_low sharp_rows sharp_loops paid_quote normal_lookup entry_map.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:QKP.paid_env witness_rate root start (QKP.rate_of ws_layers).
Hypothesis Dec:given_on root start decoder_fact.
Lemma entry_env:reached_env root start(normal_lookup entry_map).
Proof. exact(storage_env root start[decoder_fact](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->returns_paid C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq (a b:N):Some a=Some b ->a=b.
Proof. intros [=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->returns_paid C root start read_body n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(read_paid root start C a m r _(plain_at_ok root start entry_map entry_env _ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QL2.memeq_lookup Q2).
intros s R M H;refine(rate_at witness_rate C s read_rest r Rc _ M H _);[vm_compute;reflexivity|].
exact(QKP.paid_quote_ok _ _ _ _ _ _ _ entry_env Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->returns_paid C root start p n ->forall ps body rt,FLOOKUP guest_table(strlit f)=Some(ps,(body,rt)) ->returns_paid C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"read_body. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(function_body guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(function_body guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP guest_table f=Some(ps,(body,rt)) ->rate f=Some n ->returns_paid C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(plain_at entry_map)(normal_lookup entry_map)rate no_mark 60 p=Some n ->returns_paid C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(plain_at entry_map)(normal_lookup entry_map)rate no_mark root start(plain_at_ok root start entry_map entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->returns_paid C root start storage_scan_body n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition small_rate:N:=87000000000000.
Eval vm_compute in entry_rate small_rate.
End Qcga.

Module QbiI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.

Import SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import QaM QOo.
Import QZ QRr QcG QaF QaO.
Import string.
Import mlstring.
Import Ast.
Import QRr QcG QaF QaO QZ0 QT Qyi.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import QZC Qd2 QQ QaF QaO QgF QdG Qhm QcG Qbf Qpw Qaa QJ Qbu Qgz QaA Qcy Qa5 Qao Qbs QgT.
Import Qbof Qbog QbAQ QaL Qci QU QW4.
Import QkS Qgu QOo Qd0 Qyi Q2s QaU5.
Import QuS QM1 QaqI Q5H QXN QalY Qanx QaV0 QamE Q37 Qanb QaMd QUj.
Import QE4 QrX Qsc Qwz.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qaww QQX QxJ Qv3 QauY.
Open Scope N_scope.
Import QgT Q1u QbTq QwW QaDA QaLG QaIj.

Import Q2a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Q44.
Import Qcga Qaod Qaic.

Definition economical_price:N:=2058489716136612.
Lemma storage_row_checked:match entry_rate witness_rate with Some n=>n=?economical_price|None=>false end=true.
Proof. vm_cast_no_check (eq_refl true). Qed.

 
Theorem economical_rate:covered_starts(fun _ _ s0 k=>returns_paid witness_rate QG.entry_call(set_clock k s0)storage_scan_body economical_price).
Proof.
refine(covered_map _ _ _ (covered_both _ _ decoder_capped ws_environment));intros input ctxt s0 k (D & Env).
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)witness_rate (N.le_refl _) Env _ _ Q).
intros ps p sh E;change(fst decoder_fact)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "decode_witness_to_mpt"))=Some QDy.decoder_body) by (vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End QbiI.

Module QbZF.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QbA3 QxJ Q44 QaV3.
Import QbiI.
 
Definition scan_byte:N:=30000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:statement_steps outer_loop+row_cost economical_price 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost economical_price n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof (N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(statement_steps outer_loop+row_cost 0 0).
revert H;generalize((statement_steps outer_loop+row_cost economical_price 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F) d:
mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->
room sys<=room z+d ->
returns_paid C storage_outer_tail z storage_scan_body economical_price ->
paid_at C z storage_outer_tail(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound) D Pay.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite (proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite (proj2 Cell)in Y;injection Y as <-.
refine(at_mono C z _ _ _(tail_paid C z economical_price tx out m 1747626 M H Pay Ts Slot Cell _) _).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QbZF.

Module Qcgb.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV3 Qa5e QbY QbA QaYG.
Import HostMemory.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QrX Qsc Qvz QVW Qao Qaf QazH Qblo QbeM QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa2y QbA4 QbZF QbiI Qaic QxJ.
Definition tx_rate:N:=7000000000000000000.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid tx_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at tx_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qcgb.

Module QcHS.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QbA3 QxJ Q44 QaV3.
 
Definition scan_byte:N:=30000000000000000000.
Definition scan_base:N:=Eval vm_compute in tail_cost 0 0 0.
Lemma scan_unit:statement_steps outer_loop+row_cost storage_row_price 1747626<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:tail_cost storage_row_price n 1747626<=scan_base+scan_byte*(120*n).
Proof.
pose proof (N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(tail_cost 0 0 0).
rewrite N.mul_assoc;unfold tail_cost.
generalize(statement_steps outer_loop+row_cost 0 0).
revert H;generalize((statement_steps outer_loop+row_cost storage_row_price 1747626)*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F) d:
mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->
room sys<=room z+d ->
returns_paid C storage_outer_tail z storage_scan_body storage_row_price ->
paid_at C z storage_outer_tail(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound) D Pay.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite (proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite (proj2 Cell)in Y;injection Y as <-.
refine(at_mono C z _ _ _(tail_paid C z storage_row_price tx out m 1747626 M H Pay Ts Slot Cell _) _).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QcHS.

Module Qc42.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.

Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaV3 Qa5e QbY QbA QaYG.
Import HostMemory.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QrX Qsc Qvz QVW Qao Qaf QazH Qblo QbeM QbiF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa2y QbA4 QcHS QxJ.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid transaction_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) storage_row_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at transaction_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at storage_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta storage_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qc42.

Module Qb6T.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import Qblm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QPx Qa1f QaT8 QaYF Qa1h QbcQ Qbll QYe QY8 QaM.
Import Qv3 QKP QaK1 QaRd QQX QUj Q4N Qwz QDy QarX QaSi Qa6u Qao Qb4 QdG.
Import Qaqr QaXi QaIk QbgJ Qbxk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbN1 QcHR.

Import QbZE Qc42 QcHS QauY.
Definition pivot(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None)) f _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Section Surcharge.
Variables (flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge (p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(statement_steps p))(surcharge b)
|DecCall key sh f args b=>plus(Some(statement_steps p))(plus(match callee_price prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))
|panLang.Call(Some(None,None)) f _=>if bool_decide(f=strlit "incorporate_tx_into_block") then Some(statement_steps p+flat) else None
|_=>None end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis plain_ok:forall p n,plain p=Some n ->returns_paid C root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Hypothesis body_ok:returns_paid C root start (function_body guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->returns_paid C root start p (n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply plus_some in Q as(x & y & [= <-] & Q & ->).
eapply paid_mono;[exact(paid_dec C _ _ _ _ _ _ _ (IH _ _ Q))|lia].
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
destruct(has_loop pivot p1).
+ eapply paid_mono;[exact(paid_seq C _ _ _ _ _ _ (IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+ eapply paid_mono;[exact(paid_seq C _ _ _ _ _ _ (plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as <-;apply bool_decide_spec in D;subst.
eapply paid_mono;[apply (paid_call C root start _ _ _ (flat+extra) 0)|lia].
+ intros ps body rt H;rewrite incorporated_lookup in H;injection H as <- <- <-;exact body_ok.
+ vm_compute;reflexivity.
+ intros;discriminate.
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
rewrite <-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|] eqn:Ca end.
+ injection Qa as <-;exact(paid_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
refine(QauY.paid_bind_flat C root start _ _ _ _ _ a (b+extra) _ Fl (IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qb6T.

Module QbA5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao QbA QbY Qph Qh2 QwW Qid QHh QagV QvU QU Qck QaV Qac.
Import Qapg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaYG QxJ Qv3.
Import Lia.
Definition absent:=excludes_site tail_mark below_prep.
Fixpoint follows_scan (p:prog 64):bool:=
if absent p then true else
match p with
| Seq a b => (absent a || floor_ok b) && follows_scan a && follows_scan b
| Dec _ _ _ a => follows_scan a
| DecCall _ _ f _ a => below_prep f && follows_scan a
| panLang.Call (Some(None,None)) f _ =>
bool_decide(f=strlit "incorporate_tx_into_block") || bool_decide(f=strlit "update_builder_from_tx")
| _=>false end.
Lemma suffix_tests:follows_scan tx_body=true /\
follows_scan(function_body guestFn_incorporate_tx_into_block)=true /\
follows_scan(function_body guestFn_update_builder_from_tx)=true /\
floor_ok storage_outer_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition finishes {F} n p(s:state 64 F):Prop:=exists r t,evaluate(p,s)=(r,t) /\resumes r=true /\(has_heap t ->n<=room t).
Lemma suffix_step {F} n p(s:state 64 F) q u:
mapped s ->child_run p s q u ->absent q=false -> follows_scan p=true ->finishes n p s ->
follows_scan q=true /\finishes n q u.
Proof.
intros M Run A.
assert(B:absent p=false).
{ destruct(absent p)eqn:E;[|reflexivity].
pose proof(exclusion_step tail_mark below_prep (proj1 tail_scope) p s q u (proj1 M) Run E)as D.
unfold absent in A;congruence. }
destruct Run;cbn [follows_scan];rewrite B;intro Ch;try discriminate Ch;intros (r & t & E & R & K);
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- rewrite H,H0 in E;destruct(bool_decide _)eqn:D in E;[|injection E as <- <-;discriminate R].
split;[exact Ch|]. lazymatch type of E with context[evaluate(?b,?u)]=>destruct(evaluate(b,u))as[a w]eqn:Ex end;injection E as <- <-.
exists a,w;split;[exact Ex|split;[exact R|exact K]].
- rewrite A in Ch;cbn [orb] in Ch;apply Bool.andb_true_iff in Ch as[D _];apply Bool.andb_true_iff in D as[Fl P].
split;[exact P|]. destruct(evaluate(p,s))as[[a|] w]eqn:L.
+ injection E as <- <-;exists(Some a),w;auto.
+ exists None,w;split;[exact L|split;[reflexivity|]].
intro H;destruct(floor_room q w t r Fl (mapped_preserved _ _ _ _ L M) H E R)as[Lt Ht];exact(N.le_trans _ _ _ (K Ht) Lt).
- apply Bool.andb_true_iff in Ch as[_ Q];rewrite H in E;split;[exact Q|exists r,t;auto].
- destruct kind as[[[d|][h|]]|];try discriminate Ch.
destruct H as(vs & V & L & T).
split.
+ apply Bool.orb_true_iff in Ch;unfold lookup_code in L;rewrite (proj1 M)in L.
destruct Ch as[C|C];apply bool_decide_spec in C;subst f.
* rewrite incorporated_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact(proj1(proj2 suffix_tests))|discriminate].
* rewrite builder_decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact(proj1(proj2(proj2 suffix_tests)))|discriminate].
+ rewrite V,L,(proj2(N.eqb_neq _ _) T) in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[a|]w]eqn:X;[destruct a|];cbn beta iota in E;
repeat match type of E with context[if ?b then _ else _]=>destruct b end;
injection E as <- <-;try discriminate R;
solve[eexists;exists w;split;[exact X|split;[reflexivity|exact K]]].
- apply Bool.andb_true_iff in Ch as[D _].
pose proof(excluded_body tail_mark below_prep (proj1 tail_scope) s f args body ls rt (proj1 M) H D)as X.
unfold absent in A;congruence.
- destruct dst;discriminate Ch.
- apply Bool.andb_true_iff in Ch as[_ Q];split;[exact Q|].
destruct H as(vs & V & L & T).
rewrite V,L,(proj2(N.eqb_neq _ _) T) in E;rewrite ?fix_clock_evaluate,H0 in E.
destruct(_ && _)%bool in E;[|injection E as <- <-;discriminate R].
lazymatch type of E with context[evaluate(?b,?u)]=>destruct(evaluate(b,u))as[a w]eqn:Ex end;injection E as <- <-.
exists a,w;split;[exact Ex|split;[exact R|exact K]].
Qed.

Import Qab QeU QKP QaN Qae.

Theorem tx_suffix {F} (s z t:state 64 F) r:
mapped s ->reached tx_body s storage_outer_tail z ->evaluate(tx_body,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,heap_credit;change(w2n heap_limit)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached tx_body s p u ->absent p=false ->follows_scan p=true /\finishes (room t) p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 suffix_tests)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(exclusion_step tail_mark below_prep(proj1 tail_scope) a x b y (path_code _ _ (proj1 M) _ _ Seen) Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(suffix_step _ _ _ _ _ (path_mapped _ _ _ _ M Seen) Run Bad H J). }
destruct(P _ _ R eq_refl)as[_ (a & w & Ev & G & K)].

destruct(floor_room _ _ _ _ (proj2(proj2(proj2 suffix_tests))) (path_mapped _ _ _ _ M R) Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _ (K Hw) L).
Qed.
End QbA5.

Module Qcgc.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import Qblm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QPx Qa1f QaT8 QaYF Qa1h QbcQ Qbll QYe QY8 QaM.
Import Qv3 QKP QaK1 QaRd QQX QUj Q4N Qwz QDy QarX QaSi Qa6u Qao Qb4 QdG.
Import Qaqr QaXi QaIk QbgJ Qbxk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbN1 QcHR.

Import QbZE Qc42 QcHS QauY.
Import Qb6T QbA5 QxJ Qa2y QazH Q44.
Definition merge_exit:prog 64:=Seq merge_incorporation_call (panLang.Return(panLang.Const(words.n2w 0))).
Definition merge_exit_flat:N:=Eval vm_compute in match row_price [] (full_over tx_list) [] merge_exit with Some n=>n|None=>0 end.


Definition entry_flat:N:=Eval vm_compute in 1+(statement_steps builder_incorporation_call+(fixed_builder+0)+merge_exit_flat).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::message_rows).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over tx_list) pre_seed chain_names with Some l=>l|None=>[] end.
Lemma pre_rows_are:row_table [] (full_over tx_list) pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Definition pre_plain:=deep_quote del_mark del_paid_price (marked_quote tx_loops (full_over tx_list)) (full_over tx_list) (rate_of pre_rows) 400%nat.
Definition pre_quote:=surcharge entry_flat pre_plain (full_over tx_list) (rate_of pre_rows).




Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque full_over message_list message_rows row_table row_price row_quote marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price del_paid_price deep_quote.


End Transaction.

Example tx_floor_ok:floor_ok tx_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qcgc.

Module Qcgd.
Import Qsh QabZ Qant QPe Qrc.
Import QRi Qalu.
Import QHU QGz QoO Qis Qh5 QuA.
Import Qxr.
Import QgL.
Import QuE.
Import QwH.
Import Qq9.
Import QY QZ Qam.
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









Import QQQ.






Import Qiq Qah Qaf Qaa QBR.
Import Qw4.











Import QPG QRO.
Import QiB.
Import QJc QOM QP2 Qds Qn6 QdI Qdn.






Import QzZ Qbj Qmn Qcw Qd7 QfF QiP Qdu QrE QpC QCl.
Import QHU QoO.
Import Qxr.
Import QgL.

Import QwH.

Import QZ.
Import QbF Qn8 Qdh Qcb Qo1 QkB QJt QJr QqC QvN QoC QbY QbA.
Import QRp QIg.
Import Ql2.
Import Qq6.
Import QFV QlW Qua QcA QnJ Qre Qio Qdf QlH QHw Qwh QnG QvD.
Import QQe QO3 Qus QpN Qvh Qhy QyJ Qsb Qby QHE QbE.
Import Qq9 QPu Qgy.
Import QRf QRg Qtf Qtx QaX Qyl QbW.
Import QGz Qj7.
Import QGy QNk QON.
Import QuA Qis QDU QPV QjX QQG QPk.
Import QLx QLT QPF QMW QOV Qh5.
Import QuE.
Import Qaw Ql9 QMq QCP Qd4 Qas QQP QuH Qid QT Qbl Qap QBT Qep Qrt QvJ Qtn Qa7 Qkz Qai Qac Qzh Qt4 QQ7 QAi QaQ QN Qam QG Qaz Qp0 QqW Qpp Qsu QdJ.
Import QK7 QEZ QFY Qa3 Qbe QbK Qar QY QaJ QaH QU Qad.
Import QOW.
Import QSk Qbi Qiz QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp QUi.
Import QY1 QKy QcJ.
Import Qbev QajW Qgo QaH0 Qak QQ QJ Qde.
Import Qxw Qfm.
Import QabB QQR QbSK Qbgz QbgA.
Open Scope N_scope.
Import QaAd.
Import Qa7D QcfM QcqX.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import QY QaX Qam QaD Qsu Qad Qef QcE QaH QaG.
Lemma count_kept {F}(x y:state 64 F) hp row:
reusable_instance_ready x hp row ->owns_kept(instance_segments row)x y ->
gas_cell y (table_address row) 24=gas_cell x (table_address row) 24.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((A & B & _) & _) & _) Keep.
apply(Keep _ 88 _ (or_introl(conj eq_refl eq_refl))).
pose proof(w2n_lt hp);unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
Definition scan_link (b s:S) tx:Prop:=exists mid tab,
reached builder_incorporation_call b storage_outer_tail mid /\
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) /\
gas_cell mid tx 32=panSem.Word tab /\gas_cell s tx 32=panSem.Word tab /\
gas_cell s tab 24=gas_cell mid tab 24.
Theorem scan_result_linked Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX (Q:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->witness_cache_after_workspaces start ws ->message_warm_order b msg ->
state_frame b=state_frame en ->
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q) ->
builder_cache_layout en dir ->live_cache en ws item ->
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits en dir tx ->96<=w2n stop-w2n packet ->
iterator_publication tailfin en tx packet ->
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first ->
live_cache sys v prev ->
(forall w0 i w q,live_cache sys w0 i ->live_cache en w q ->cache_separation_step tx i q) ->
named_builder_indices_apart b ->
storage_index_origin sys b ->(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix) /\apart_from(instance_segments ix)prev) ->
transaction_fields_after_record b tx ->named_storage_index_covered b initialX ->
account_scan_workspace b bs tx buf arr msg owns initialX ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
(exists origin registry regions,
xgroup_inv initialX origin b hp registry regions packet /\accounts_inv b hp dir registry regions initialX /\
private_storage_apart registry regions records zones /\
(forall c k,regions c k ->(c=packet /\ k=96) \/ (earlier_region tx prev c k /\(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k))) /\
forall ad r,registry ad r ->
(forall c k,instance_segments r c k ->earlier_region tx prev c k /\(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)) /\earlier_region tx prev ad 24 /\(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 ad 24)) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
has_word out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
evaluate(builder_incorporation_call,b)=(None,final) ->
let High:=scan_high_arrays (history_cut arr) item in

input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bs<=w2n dir ->
(forall a,system_early_catalog_cells pl bo a ->index_scan_word owns lo bs arr buf a) ->
(forall c len,Q c len ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\instance_segments q c len) ->
history_reads_within b dir (away_all Q) ->
(forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)) ->
(forall c len,Q c len ->source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)) ->
w2n bs+80<=w2n bo ->merge_registry sys bs arr (upper_cache bs prev) Inner ->
memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx ->
(forall q,Inner q ->target_clear sys bs tx arr q ->
owns_kept(instance_segments q)sys b /\(forall c k,instance_segments q c k ->Q c k)) ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
forall s,reached system_incorporate_call en (function_body guestFn_merge_tx_into_block)s ->
state_frame s=state_frame final ->
scan_link b s tx.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros InputOrder Sponge DirFloor Words Each Limit0 End0 Carry BsBo Registry Dom Byte Snap Targets CellName LogName BufferName.
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
pose proof OldCache as(h & Ptr & _).
pose proof(ordinary_set_builder_finished input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
InputOrder Sponge DirFloor Words Each Limit0 End0 Carry)as(Finished & EarlyB).
intros s Site Fe.

destruct Finished as(mid & last & rv & hp0 & outer & sources & _ & Seen & _ &
(Ts & Slot & (Ready & _) & _) & _ & _ & _ & _ & Eq & _ & _ & _ & _ & _ & _ & Keep).
assert(Fin:state_frame s=state_frame last)by exact(eq_trans Fe Eq).
exists mid,(table_address outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_ & _ & Tx & Wouter).
split.
- change(gas_cell(state_frame s) tx 32=panSem.Word(table_address outer));rewrite Fin;exact(eq_trans Tx (proj2 Slot)).
- change(gas_cell(state_frame s)(table_address outer)24=gas_cell mid (table_address outer)24);rewrite Fin.
exact(count_kept mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
Qed.
End Qcgd.

Module QcHT.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc.
Import QRi Qalu.
Import QHU QGz QoO Qis Qh5 QuA.
Import Qxr.
Import QgL.
Import QuE.
Import QwH.
Import Qq9.
Import QY QZ Qam.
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









Import QQQ.






Import Qiq Qah.
Import Qw4.











Import QPG QRO.
Import QiB.
Import QJc QOM QP2 Qds Qn6 QdI Qdn.






Import QzZ Qbj Qcw Qd7 QfF QiP Qdu QrE QpC QCl.







Import QbF Qn8 Qdh Qcb Qde Qo1 QkB QJt QJr QqC QvN QoC.
Import QRp QIg.
Import Ql2.
Import Qq6.
Import QFV QlW Qua QcA QnJ Qre Qio Qdf QlH QHw Qwh QnG QvD.
Import QQe QO3 Qus QpN Qvh Qhy QyJ Qsb Qby QHE QbE.
Import QPu Qgy.
Import QRf QRg Qtf Qtx QaX Qyl QbW.

Import QGy QNk QON.
Import QDU QPV QjX QQG QPk.
Import QLx QLT QPF QMW QOV.

Import Qaw Ql9 QMq QCP Qd4 Qas QQP QuH Qid Qbl Qap QBT Qgo Qep Qrt QvJ Qtn Qa7 Qkz Qai Qzh Qt4 QQ7 QAi QaQ QG Qaz Qp0 QqW Qpp Qsu QdJ.
Import QK7 QEZ QFY Qa3 Qbe QbK Qar QaJ QaH QU Qad.
Import QOW.
Import QSk Qbi Qiz QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp QUi.
Import QY1 QcJ.
Import QN QT Qaf QJ Qbo QbG QaG QaV Qmx QbY QbA Qau Qaq Qaa.
Import Qac Qdg.
Import Qcz.
Import QvI QeF.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR QZ Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc QgL QoO.
Import QRi Qalu.
Import QHU QGz Qis Qh5 QuA.
Import Qxr.
Import QuE.
Import QwH.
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
Import Qaw QcA Ql9 QbF Qby Qd4 Qas QuH Qid QT QU QnG Qbl Qn8 Qap QBT Qgo Qep Qrt QvJ Qtn Qdh Qa7 Qkz Qcb Qai Ql2 QJ Qde Qac Qo1 QkB QpN QJt QIg Qua Qzh QJr QqC QFV Qus Qt4 QvN QAi QnJ QEZ Qhy QN Qar QG Qaz Qp0 Qsb Qtx Qtf QqW Qpp Qsu QoC QbY QbA Qyl Qad Qgy QdJ QyJ.
Import QJK QFK QGe QaV Qay QBV Qa0 Qab8.
Import extra.
Import QRp.
Import Qq6.
Import QlW Qre Qio Qdf QlH QHw Qwh QvD.
Import QQe QO3 Qvh QHE QbE.
Import QK7 QPu.
Import QRf QRg QaX QbW.
Import QGy.
Import QOW QQQ.
Import Qiq QPF.
Import Qw4.
Import Qcw QbK.
Import QJc QpC QOM QP2 Qds Qdu Qdn.

Import QzZ Qbj QrE Qd7 QiP QCl.
Import QDU QPV QQG QPk.
Import QPG QNk QRO QON.
Import QLx Qiz.
Import QLT QMW QOV.
Import QMq QCP QQP QQ7.
Import QFY Qa3 Qbe QaJ.
Import QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp.
Import QSk QUi.
Import QY1 QcJ.
Import QUJ Qs0 Qmd Qh6 QpN.
Import QH3 Qak8 Qml Qah Qbc QbN Qaf Qaa.
Import Qac.
Import Qasp QgX QrN QaQ QjX Qad.
Import Qbi QiB QX4 QaH Qar QacR Qby.
Import QdI Qn6 QfF Qhh.
Import Quj Qhy Ql2 QnG.
Import QE2.
Import QvI QeF QRz QNy Qae5 QabB QaAd.
Open Scope N_scope.
Import Qaf6.
Import Qa7D Qc3G.

Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import Qcgd.
Theorem scan_sites_linked packet input ctxt s0 fuel (sys en b final s:S) bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->state_frame b=state_frame en ->
evaluate(builder_incorporation_call,b)=(None,final) ->lower<=clock final ->
reached system_incorporate_call en (function_body guestFn_merge_tx_into_block)s ->state_frame s=state_frame final ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
packet_scan_entry packet sys out en b bs pl rows n bo arr) ->
entry_cache start en bs arr ->
exists tx,scan_link b s tx /\exists extra H Old,seeded_merge s bs tx arr extra H Old.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Run Late Site Fe NibOrder Sponge PL Key BO Bound BA Prior Sites Cached.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n sponge_frontier)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(incorporation_after_output start en (proj1 M) R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(entry_scan_seed start en ws bs arr ltac:(lia) ltac:(lia) ltac:(lia) Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:heap_ptr_at b hp)by(change(heap_ptr_at(state_frame b)hp);rewrite Frame;exact PtE).
assert(WC:witness_storage_cache b hp ws item)by(change(witness_storage_cache(state_frame b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(path_clock_bound _ _ _ _ ToEn);pose proof(path_clock_bound _ _ _ _ Build);pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(transaction_setup_tables start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key setup_keys ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(setup_key_frame _ _ _ Code Route key J).
exact(setup_key_frame _ _ _ Code (reached_trans _ _ _ _ _ _ Route ToEn) key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _ (or_introl eq_refl)).
change(FLOOKUP(globals(state_frame en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(prior_directory_frame sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) DirKeep)
as(KeyDir & DirFrame).
destruct(transaction_setup_order start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)builder_key=Some(ValWord buf)).
{ rewrite(Keys _ (or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)builder_key=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf (Limit hcat Hcat)).
pose proof(scan_storage_origin sys b hcat Hcat (StRow hcat Hcat)
(Keys _ (or_intror(or_intror(or_introl eq_refl)))) Header)as Origin.
assert(IndexLow:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->w2n dir<=w2n(table_address ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,scan_archive_segments Inner c l ->
forall p k,Private p k ->segment_apart c l p k).
{ intros c l (q & Iq & Seg) p k Part.
destruct(Installed q Iq)as((_ & Sep & _) & _).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(restore_scan_registry sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX (scan_archive_segments Inner)
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:storage_key_order bs tx)by(unfold storage_key_order;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:iterator_publication tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(publish_history_iterator tailfin en bs tx msg fence first _ packet (w2n stop-w2n packet)
RunTabs (or_intror(conj eq_refl eq_refl)) Size FitPacket ltac:(lia) SameD SameB Words0 Keys0). }
assert(Bands:forall w q,live_cache en w q ->history_bands bs arr tx packet q /\cache_buffer_order bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:segment_apart bs (w2n buf+64-w2n bs) p k).
{ refine(Move v prev w q OldCache Live bs (w2n buf+64-w2n bs) ltac:(lia) ltac:(lia) ltac:(lia) _ p k Seg).
intros a l J;destruct(Buffer a l J);unfold segment_apart;lia. }
unfold segment_apart in Gap;lia. }
set(Q:=scan_archive_segments Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c /\exists q,target_clear sys bs tx arr q /\instance_segments q c l).
{ intros c l (q & Iq & Seg).
destruct(Installed q Iq)as((Pos & _) & Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(scan_storage_protected sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet) msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold heap_ptr_at in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:heap_ptr_at en top).
{ change(heap_ptr_at(state_frame en)top);rewrite <-Frame;exact Htop. }
destruct(scan_directory_transport sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(builder_pair_from_origins sys b
(builder_index_origin_trans sys en b AcOrigin (builder_index_origin_frame en b Frame)) Origin Pair0)as Pair.
destruct(scan_entry_layout sys en b dir tx top accIndex v prev Frame Htop IName IReady (Transfer _ PrevReads) OldCache (fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->history_reads_within b dir (away_from c l)).
{ intros c l (q & Iq & Seg).
destruct(Installed q Iq)as((Pos & _) & _).
apply(area_reads_same en b dir (away_from c l) Frame).
exact(area_reads_head en dir (away_from c l) tx (Transfer _ (proj2(proj2(Pos c l Seg))))). }
assert(Limit0:history_reads_within b dir (away_all Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(reads_meet b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,heap_ptr_at sys h ->FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys h ix ->forall c k,instance_segments ix c k ->(forall p0 k0,Q p0 k0 ->segment_apart p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0 (q & Iq & Seg).
destruct(Installed q Iq)as((_ & _ & Away) & _).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
assert(Carry:forall c len,Q c len ->source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)).
{ intros c len J;exact(prior_scan_seed_apart b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len Tabs (Watch c len J)(ReadsB c len J)). }
assert(Targets:forall q,Inner q ->target_clear sys bs tx arr q ->
owns_kept(instance_segments q)sys b /\(forall c k,instance_segments q c k ->Q c k)).
{ intros q Iq _;split.
- intros c k a Seg Cell;exact(Keep c k a (ex_intro _ q(conj Iq Seg))Cell).
- intros c k Seg;exists q;auto. }
pose (Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:index_message_separation b msg).
{ pose proof(history_limit_same en b dir (w2n tx) Frame (proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold heap_ptr_at in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(warm_header_after_message b msg warm WarmRows (proj1 Warm)(proj2 Warm) r In).
pose proof(reusable_table_start b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
assert(Words:forall a,system_early_catalog_cells pl bo a ->index_scan_word region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n sponge_frontier)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(registry_rows_at_builder sys b bs tx arr _ Inner Registry ltac:(lia) Snap)as Rb.
assert(LiveEntry:live_cache en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(live_cache_same en b w0 i0 Live (f_equal(@memory_globals _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold heap_ptr_at in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:live_cache b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }
exists tx.
split.
exact(scan_result_linked Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia) PL BO ltac:(lia) Msg KB Nib L ltac:(lia) ltac:(lia) Before Hi Align Stable U P ltac:(lia) Cb Rb BA ArrBuf ArrFloor
ltac:(lia) Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
NibOrder Sponge ltac:(lia) Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
exact(scan_result_seeded Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia) PL BO ltac:(lia) Msg KB Nib L ltac:(lia) ltac:(lia) Before Hi Align Stable U P ltac:(lia) Cb Rb BA ArrBuf ArrFloor
ltac:(lia) Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator
OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run
NibOrder Sponge ltac:(lia) Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys s Site Fe).
Qed.
End QcHT.

Module Qc43.
Import QQA QaT Qat Qag Qbp Qgt Qba QsB QcR Qbt Qau QaY Qaug QEQ Qcz Qa0 Qoc QaI Quw QBz Qos QaDc QbX QaV Qck Qao4 Qah QnX Qa4l Qbm.



Import Qhm Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt QdG QvK QFB QQ3.
Import Q5g Qase QaXg QiL Qa4m QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qbx QaD QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam Qad Qaf Qaa.
Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG Qa9 QgS Qare.
Import Qarf Qakh Qdw.
Import Qacr QalB Qef.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA QXP Qj1 QkO.
Import Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.
Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
Import QCc QPw Qak0 QavM.
Import QnN Quc Qip Qq8 QiN QtT QMl Qb3 QOf Qpr QqY Qae QB6 Qsz QHN.
Import QbM Qs7 QEE Qdm Qaq Qqp Qbf QaS QbB Qa6t.
Import QnZ QcE Qb0 Qrh QoG Qht QafB Qv0 Qtc QadR.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.

Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdt Qdw.
Import Qacr QalB Qef QcE.
Import lemmas.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import Qtc QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.

Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
 
Import QzC QHh QW4 Qbc0 QaHM QakC Q4O QadR QPx.
Import Qa1p.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Import Qbp QLg QoC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK.
Import Qkg Qkh.
Import QY QaD.

Import Qbx Qg4 QaZ.
Import Qlk Qam QbH QqN.
Import Qqh.
Import QQi QPZ QaRv Qib QiS Qh9 Qaj Qe6.
Import QRr.
Import QaSN Qbe QuF QCM QaR Qah Qbb Qdd Qauj Qbj QaX Qar Qa3 QaJ Qa0 QJ.

Import Qlw QdR Qbxi Q7C Qarf Qakh Qa5L QbHM QbpJ Qaoj Qaay QaWx QaeY QqH Qnn QajC Qdv QjN Qbu7 Qaad Qalf QadR QarX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QatO QY QbbW QCn QqN Qbn QTL Qqh QbTn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_code:=(function_body guestFn_htab_union_into).
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Import Qcgd QaSi Qaoj.
Lemma carry_count {F}(initial:state 64 F)owns bs ts arr others Src bw ow m:mapped initial ->forall off s t,List.In off direct_union_order ->
reached QG.entry_call initial(direct_union off)s ->
seeded owns bs ts arr others Src bw ow s /\gas_cell s ow 24=panSem.Word m ->
evaluate(direct_union off,s)=(None,t) ->
seeded owns bs ts arr others Src bw ow t /\gas_cell t ow 24=panSem.Word m.
Proof.
intros M off s t I At [Seed Cell] Run;split;[exact(seeded_step initial owns bs ts arr others Src bw ow M off s t I At Seed Run)|].
destruct Seed as(hp & old & T & _ & Co & _).
destruct(union_specs off I)as(b & x & Ib & Ob & Ix & Ox & Wd & Ne).
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off b x M At Ib Ob Ix Ox Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
destruct(tx_outer_member s hp owns bs ts arr old others ow T Co)as(q & J & Eq & Ready).
rewrite <-Eq in Cell|-*;rewrite <-Cell;apply(count_kept s t hp q Ready).
intros p k addr Segment W;refine(Keep p k addr _ W).
right;exists q;split;[rewrite !List.in_app_iff;tauto|exact Segment].
Qed.
Theorem merge_outer_count {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow m:
mapped initial ->reached QG.entry_call initial merge_program x ->top_state x hp owns bs ts arr old others ->seed_facts x hp old others Src bs ts bw ow ->
gas_cell x ow 24=panSem.Word m ->outer_entries x (w2n m).
Proof.
intros M At T S Count;pose proof(path_code _ _ (proj1 M) _ _ At)as Cx.
intros u v Ru Ev.
assert(Ps:count_point merge_stage=true)by(vm_compute;reflexivity).
destruct(merge_points x merge_stage u Cx Ps Ru)as[L|(site & c & args & ls & rt & _ & _ & _ & _ & E)];[|vm_compute in E;discriminate E].
change merge_program with(function_body guestFn_merge_tx_into_block)in At,L.
rewrite installed_union_order in At,L.
destruct(direct_scan(fun z=>seeded owns bs ts arr others Src bw ow z /\gas_cell z ow 24=panSem.Word m)initial
(carry_count initial owns bs ts arr others Src bw ow m M)after_direct_unions direct_union_order x merge_stage u
(fun _ I=>I)At(conj(ex_intro _ hp(ex_intro _ old(conj T S))) Count) eq_refl L)
as[(off & I & E & _)|(y & Ry & (Sy & Cy) & Ly)];[unfold direct_union in E;rewrite merge_stage_shape in E;discriminate E|].
destruct(tail_entry y merge_stage u eq_refl(or_introl eq_refl)Ly)as(o & b & Eo & _ & Eb & Re & Which).
destruct(seeded_words y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(-> & -> & _).
assert(Eu:u=set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y)).
{ destruct Which as[(_ & E)|(v2 & _ & Lw)];[exact E|exfalso].
pose proof(no_stage_reach _ _ _ _ Lw ltac:(vm_compute;reflexivity))as X;rewrite(proj1(proj2 stage_rest_clean))in X;discriminate X. }
destruct Sy as(h & old2 & Ty & _ & Co & _).
destruct(tx_outer_member y h owns bs ts arr old2 others ow Ty Co)as(q & Iq & Aq & Rq).
destruct(ready_entries y h q Rq)as(n & Cell & Le);rewrite Aq in Cell.
rewrite Cy in Cell;injection Cell as <-;exists m;split;[|apply N.le_refl].
subst u;pose proof(ready_key_slots y h q Rq)as _.
destruct(QbbW.load_word _ _ v Ev)as(n2 & ->).
assert(gas_cell y ow 24=panSem.Word n2).
{ refine(read_cell_word(set_var(strlit "bouter")(ValWord bw)(set_var(strlit "outer")(ValWord ow)y))_(ow+n2w 24)%w n2 _ Ev).
refine(increment_eval _ _ ow(n2w 24)_);unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
congruence.
Qed.
End Qc43.

Module Qc44.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QEV QaO QaF Qag Qga Qax Qdy Qce.
Import QaiK QUc QWx QbB.
Import QGE QSw Qa0 Qbm.
Import Qail Q9j Qb7 Qan.
Import Qbc Qcj QcV Qb4 Qqu QtO QEO QmF QdW Qay.
Import QkP QH7 QQt QHa.
Import QMj QbI Qas QdH Qbx Qat Q0f Qcy.
Import QF3 QcI.
Import QbN QjK QiQ QSo Qf0 Qih Qfb QG2 Qgc Qdg QSN.
Import Qh2 Qe9 Qcr QcF Qib QZ QS2 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Import Qyr QTW.
Import Qsm QmJ QT QU QbZ Qap Qsp QlZ Qp3 Qai QcC QtA QeF Qdi Qi8 Qad Qau.
Import Qrj QLg.
Import Qku QaD QaX Qam QaG QXc Qph QeC Qbu Qjp QaY QbY Qac QbA Qi4.
Import Qae.
Import Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
Import QaA QkI QY Qub QaL QQ QcZ Qbh Qab Q7h QJ Que Qtg Qeu Qa5 QN QG Qo3 Qkp Qao QvU Q7P.
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh Qaa QcL.
Import Q74 QQ2 QPe Qdn QbF.
Import QuK Qkv QDj QbJ QaP Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qfm.
Import QBV QAq Qxw.
Import QkB QkL QbW Qky QvI Qiq QpN QoI.
Import QQR.
Import Q8l QKl QZH QnA QRz QNy QOw QabB QasA QaAd.
Import QJD.
Import QwW Qid QHh QagV Qasf QakC QaQ QaR Qa2 Qbe QaJ Qar QaH Qaym.
Import QR8 Qapg Qa5b.
Import QavR QvP Qamk QawY Qsu Qpp QqW Qa5c QavN Q8L.
Import Qaf6 Qa7D QarX Qbt2 QaSi Qbxj QqH Qaoj Qlw Qvj QXr.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls merge_program merge_heap_price.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcHT Qcgd QbA3 QbA4 Qa6u QxJ QbA5 QY QwW Qid.
Import finite_map.
Import mlstring.
Definition outer_receipt (sys s:S) tx:Prop:=exists z tab,
reached tx_body sys storage_outer_tail z /\
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
gas_cell z tx 32=panSem.Word tab /\gas_cell s tx 32=panSem.Word tab /\
gas_cell s tab 24=gas_cell z tab 24.
Theorem merge_link_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
merge_scan_inputs start lower ->
forall sys (s:S),reached QG.entry_call start tx_body sys ->reached tx_body sys merge_program s ->lower+1<=clock s ->
exists bs tx arr extra H Old,seeded_merge s bs tx arr extra H Old /\outer_receipt sys s tx.
Proof.
intros D start U P Scans sys s Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(merge_entry_origin sys s (path_code _ _ (proj1 M) _ _ Root) At)as(inc & b & final & Route & Build & Frame & Run & Site & Fe & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(path_clock_bound _ _ _ _ Build)as T3.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
pose proof(path_clock_bound _ _ _ _ Route)as T4.
destruct(count_initial_order input ctxt s0 k (lower+1) sys bo arr pl rows n bs cell D U P Places Root ltac:(lia) State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:entry_cache start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(count_owner_cache start sys o inc inc bs pl rows n bo arr M Root Route (ex_intro _ cell Cat) Cache _).
destruct(packet_scan_entry_from_work out start sys o inc inc bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(scan_sites_linked out input ctxt s0 k sys inc b final s bs pl rows n bo arr (lower+1) D M Base U P Root Route Build Frame Run ltac:(lia) Site Fe
Nib Sponge PL Key BO Bound BA (ex_intro _ cell Cat))as(tx & Link & extra & H & Old & Seed);[|exact Before|].
2:{ exists bs,tx,arr,extra,H,Old;split;[exact Seed|].
destruct Link as(z & outerTab & Rz & Info);exists z,outerTab;split;[|exact Info].
exact(reached_trans _ _ _ _ _ _ Route(reached_trans _ _ _ _ _ _ Build Rz)). }
intros o Init To;exact(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work)).
Qed.

Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
 
Theorem transaction_merge_link:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0) tx_body sys ->reached tx_body sys merge_program s ->
exists bs tx arr extra H Old,seeded_merge s bs tx arr extra H Old /\outer_receipt (more_clock 1 sys) s tx).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys s Root At.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
destruct(merge_link_from_scans input ctxt s0 (k+1) 0 D U1 P1 Scans (more_clock 1 sys) (more_clock 1 s)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ At) (N.le_add_l _ _))as(bs & tx & arr & extra & H & Old & Seed & Link).
exists bs,tx,arr,extra,H,Old;split;[exact(seeded_clock 1 s _ _ _ _ _ _ Seed)|exact Link].
Qed.
End Facts.
End Qc44.

Module QcHU.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Import Qbp QLg QoC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK.
Import Qkg Qkh.
Import QY QaD.

Import Qbx Qg4 QaZ.
Import Qlk Qam QbH QqN.
Import Qqh.
Import QQi QPZ QaRv QjN Qib QiS Qh9 Qaj Qe6.
Import QRr.
Import QaSN Qnn Qbe QuF QCM QaR Qah Qbb Qdd Qauj Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import Qlw QdR Qbxi Q7C Qarf Qakh Qa5L QbHM QbpJ Qaoj Qaay QaWx QaeY QqH Qnn QajC Qdv QjN Qbu7 Qaad Qalf QadR QarX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation union_code:=(function_body guestFn_htab_union_into).
Import Qa9 Qaa Qan QbZC QbTn Qf4.

Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:
mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock s)) ->
code s=guest_table ->top_state s hp owns bs ts arr old others ->
List.In off direct_union_order ->calls_here(direct_union off)(strlit "htab_union_into")args ->
QJ.entry_call s(strlit "htab_union_into")args union_code ls rt ->
Qf4.work_at (set_locals ls(dec_clock s)) union_code(union_allowance inner_limit).
Proof.
intros M Root C T Off(_ & <-)En.
destruct(union_specs off Off)as(bspec & tspec & Ib & Ob & It & Ot & Wd & _).
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT).
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ bs off (table_address dst) Bs (conj Dd Sd)),(record_table_loaded s _ ts off (table_address src) Ts (conj Ds Ss)) in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st) in * end.
assert(Fen:state_frame en=state_frame s)by reflexivity.
assert(Dst:has_word en(strlit "dst")(table_address dst))by reflexivity.
assert(Src:has_word en(strlit "src")(table_address src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst).
{ change(instance_ready(state_frame en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:table_bytes src=table_bytes dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }

destruct(member_entries s hp owns bs ts arr _ others src T Isrc)as(n & Cell & Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F) hp owns bs ts arr old o1 dst o2 src n:
mapped initial ->reached QG.entry_call initial union_body en ->
state_frame en=state_frame s ->
has_word en(strlit "src")(table_address src) ->has_word en(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp owns bs ts arr old(o1++dst::o2) ->
gas_cell en (table_address src) 24=panSem.Word n ->w2n n<=inner_limit ->
Qf4.work_at en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst)by(change(instance_ready(state_frame en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:
mapped initial ->reached QG.entry_call initial merge_program x ->top_state x hp owns bs ts arr old others ->
not_seq q=true ->lreach merge_program x q c ->
(exists off,List.In off direct_union_order /\q=direct_union off /\
forall args ls rt,calls_here q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->
reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->
Qf4.work_at (set_locals ls(dec_clock c)) union_code(union_allowance inner_limit)) \/
exists y,reached merge_program x after_direct_unions y /\some_top owns bs ts arr others y /\lreach after_direct_unions y q c.
Proof.
intros M At T N L.
pose proof(path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L)))as Cc.
change merge_program with(function_body guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(direct_scan(some_top owns bs ts arr others)initial(some_top_step initial owns bs ts arr others M)after_direct_unions direct_union_order x q c
(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off & I & -> & h & old2 & Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QcHU.

Module QdJe.
Import QQA QaT Qat Qag Qbp Qgt Qba QsB QcR Qbt Qau QaY Qaug QEQ Qcz Qa0 Qoc QaI Quw QBz Qos QaDc QbX QaV Qck Qao4 Qah QnX Qa4l Qbm.



Import Qhm Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt QdG QvK QFB QQ3.
Import Q5g Qase QaXg QiL Qa4m QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qbx QaD QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam Qad Qaf Qaa.
Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG Qa9 QgS Qare.
Import Qarf Qakh Qdw.
Import Qacr QalB Qef.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA QXP Qj1 QkO.
Import Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.
Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
Import QCc QPw Qak0 QavM.
Import QnN Quc Qip Qq8 QiN QtT QMl Qb3 QOf Qpr QqY Qae QB6 Qsz QHN.
Import QbM Qs7 QEE Qdm Qaq Qqp Qbf QaS QbB Qa6t.
Import QnZ QcE Qb0 Qrh QoG Qht QafB Qv0 Qtc QadR.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.

Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdt Qdw.
Import Qacr QalB Qef QcE.
Import lemmas.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import Qtc QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.

Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
 
Import QzC QHh QW4 Qbc0 QaHM QakC Q4O QadR QPx.
Import Qa1p.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Import Qbp QLg QoC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK.
Import Qkg Qkh.
Import QY QaD.

Import Qbx Qg4 QaZ.
Import Qlk Qam QbH QqN.
Import Qqh.
Import QQi QPZ QaRv Qib QiS Qh9 Qaj Qe6.
Import QRr.
Import QaSN Qbe QuF QCM QaR Qah Qbb Qdd Qauj Qbj QaX Qar Qa3 QaJ Qa0 QJ.

Import Qlw QdR Qbxi Q7C Qarf Qakh Qa5L QbHM QbpJ Qaoj Qaay QaWx QaeY QqH Qnn QajC Qdv QjN Qbu7 Qaad Qalf QadR QarX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QatO QY QbbW QCn QqN Qbn QTL Qqh QbTn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_code:=(function_body guestFn_htab_union_into).
Local Abbreviation set_body:=(function_body guestFn_htab_set).
Import QbZC QcHU.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
typed_arm_inv owns bs ts arr o b key src(state_frame u2) ->evaluate(miss_arm,u2)=(None,w2) ->
forall locals2 dw,mapped initial ->
reached QG.entry_call initial union_code(set_locals locals2(dec_clock w2)) ->
FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->
FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->
FLOOKUP locals2(strlit "src")=Some(ValWord src) ->
Qf4.work_at (set_locals locals2(dec_clock w2)) union_code(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(allocate_merge_inner,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:state_frame x0=state_frame u2)by(rewrite Fx;reflexivity).
destruct(frame_memory x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(top_state_same_frame x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(reusable_table_contents_segments x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia. }
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:reusable_instance_ready x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(mapped_preserved _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=guest_table)by exact(proj1 Mw1).
unfold publish_merge_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(set_arguments w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>resident_member w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:owned_terminal_table w1(table_address rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(owned_terminal_segment_frame x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:indexed_row_key w1(table_address qt)key)by(apply(indexed_row_key_frame x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:linked_or_empty w1 rb)by exact(linked_segment_frame x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(publish_step w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold has_word;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).


intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
set(old':=pre++replace_arrays rb new::post).
assert(ReadyD:instance_ready fs stop dst).
{ apply(ready_member_kept w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(member_entries fs stop owns bs ts arr old' (dst::others) qs T2 (or_intror Iqs))as(n & Cell & Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' [] dst others qs n Mi Ren eq_refl
ltac:(unfold has_word;rewrite Aqs;exact Lsr)ltac:(unfold has_word;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdJe.

Module QdJf.
Import QQA QaT Qat Qag Qbp Qgt Qba QsB QcR Qbt Qau QaY Qaug QEQ Qcz Qa0 Qoc QaI Quw QBz Qos QaDc QbX QaV Qck Qao4 Qah QnX Qa4l Qbm.



Import Qhm Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt QdG QvK QFB QQ3.
Import Q5g Qase QaXg QiL Qa4m QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qbx QaD QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam Qad Qaf Qaa.
Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG Qa9 QgS Qare.
Import Qarf Qakh Qdw.
Import Qacr QalB Qef.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA QXP Qj1 QkO.
Import Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.
Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
Import QCc QPw Qak0 QavM.
Import QnN Quc Qip Qq8 QiN QtT QMl Qb3 QOf Qpr QqY Qae QB6 Qsz QHN.
Import QbM Qs7 QEE Qdm Qaq Qqp Qbf QaS QbB Qa6t.
Import QnZ QcE Qb0 Qrh QoG Qht QafB Qv0 Qtc QadR.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.

Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdt Qdw.
Import Qacr QalB Qef QcE.
Import lemmas.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import Qtc QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.

Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
 
Import QzC QHh QW4 Qbc0 QaHM QakC Q4O QadR QPx.
Import Qa1p.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Import Qbp QLg QoC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK.
Import Qkg Qkh.
Import QY QaD.

Import Qbx Qg4 QaZ.
Import Qlk Qam QbH QqN.
Import Qqh.
Import QQi QPZ QaRv Qib QiS Qh9 Qaj Qe6.
Import QRr.
Import QaSN Qbe QuF QCM QaR Qah Qbb Qdd Qauj Qbj QaX Qar Qa3 QaJ Qa0 QJ.

Import Qlw QdR Qbxi Q7C Qarf Qakh Qa5L QbHM QbpJ Qaoj Qaay QaWx QaeY QqH Qnn QajC Qdv QjN Qbu7 Qaad Qalf QadR QarX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QatO QY QbbW QCn QqN Qbn QTL Qqh QbTn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_code:=(function_body guestFn_htab_union_into).
Local Abbreviation set_body:=(function_body guestFn_htab_set).
Import QbZC QcHU.
Import QbQ QdJe QaSi.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->typed_frame_inv owns bs ts arr o b(state_frame s) ->
lreach merge_iteration s site c ->calls_here site(strlit "htab_union_into")args ->
QJ.entry_call c(strlit "htab_union_into")args union_code ls rt ->
mapped initial ->reached QG.entry_call initial union_code(set_locals ls(dec_clock c)) ->
Qf4.work_at (set_locals ls(dec_clock c)) union_code(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold merge_iteration in At.
destruct(QdR.lreach_first _ _ _ _ At)as[(-> & _)|(q & u & Edge & Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(merge_item_arguments s _ _ _ C A)as(-> & aw & idx & Ho & Lt & Li)end.
destruct(union_iteration_reaches_lookup _ _ _ _ Tail Call)as((w & G & Nz) & Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:state_frame u0=state_frame en)
by exact(read_only_observation(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ QaWw.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:state_frame u=state_frame s)by(change(state_frame u0=state_frame s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold has_word in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(frame_memory x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(tx_outer_member x0 h owns bs ts arr old others ow Tx Co)as(q1 & _ & Aq & Rq).
destruct(ready_key_slots x0 h q1 Rq)as(keys & stride & K & S0);rewrite Aq in K,S0.
assert(Ien:item_values en ow Src)by exact(item_values_frame x0 en ow Src Dm Mm Iv).
destruct(item_result_key en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)
as[Ev|(key & src & Ev & Psrc & Krow)].
{ exfalso;apply Nz;cbn[merge_item_guard eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as <-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))
by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:typed_arm_inv owns bs ts arr o b key src(state_frame u)).
{ destruct(frame_memory en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(row_key_same en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold get_outer_entry in Reach.
destruct(QdR.lreach_first _ _ _ _ Reach)as[(-> & _)|(q2 & u1 & Edge2 & Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(get_arguments u _ _ _ (proj1 Mu) A)as(-> & bw' & key' & Lbw & Ek & Lt2 & Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:state_frame g0=state_frame eg)by exact(get_return_frame eg g0 _ (proj1 Mu) Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(shaped_pair m H)as(f & val & Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in *.
unfold get_inner_cont in Rest.
destruct(QdR.lreach_first _ _ _ _ Rest)as[(-> & _)|(q3 & u2 & Edge3 & Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _ (set_var _ ?z _) _ _|-_=>set(z2:=set_var(strlit "binner")z z1)in * end.
assert(M2:mapped z2)by exact(mapped_preserved _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:state_frame z2=state_frame u)by(change(state_frame g0=state_frame u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite flookup_set_other by congruence;rewrite flookup_set_other by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite flookup_set_other by discriminate;rewrite flookup_set_same;reflexivity. }
clearbody z2.
destruct(QdR.lreach_first _ _ _ _ Rest3)as[(-> & _)|(q4 & w2 & Edge4 & Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(no_union_site _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(QdR.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5 & w5 & Edge5 & _)];[|inversion Edge5].
destruct Call as(_ & <-).
pose proof(mapped_preserved _ _ _ _ Br M2)as Mw.
destruct(union_arguments w2 _ _ _ (proj1 Mw) Into)as(_ & dw & sw & Ldw & Es & Ld & Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(framed_sound(strlit "s")(If select_inner miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as <-;reflexivity);subst sw.

intros Mi Ren.
change(evaluate(If select_inner miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 select_inner=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold select_inner;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _ (n2w 1) key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(assignment_state _ _ _ _ Br)as(zv & EvalZ & ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as <-.
assert(Edw:dw=val)by(rewrite flookup_set_same in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>table_address q1)in Ov.
destruct(bouter_row x0 h owns bs ts arr old others bw Tx Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Values:outer_values x0 bw P).
{ pose proof(owned_outer_values x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:outer_values eg bw P)by(apply(outer_values_same_frame x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(lookup_return_value eg g0 _ Run2)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(outer_hit_owned eg g0 bw key' val P (proj1 Mu) Lt2 Lk2 Oven Run2)as((q & Iq & Aq2 & Bq & Rq2) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(member_entries x0 h owns bs ts arr old others qs Tx Iqs)as(n & Cell & Le).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite <-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st) in * end.
assert(Fx0:state_frame en2=state_frame x0)by(change(state_frame z2=state_frame x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(inner_credit initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity) Rq2 Tx _ Le).
+ unfold has_word;rewrite Aqs;exact Lsrc.
+ unfold has_word;rewrite Aq2;exact Ld.
+ change(gas_cell (state_frame en2) (table_address qs) 24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdJf.

Module Qc45.
Import QQA QaT Qat Qag Qbp Qgt Qba QsB QcR Qbt Qau QaY Qaug QEQ Qcz Qa0 Qoc QaI Quw QBz Qos QaDc QbX QaV Qck Qao4 Qah QnX Qa4l Qbm.



Import Qhm Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt QdG QvK QFB QQ3.
Import Q5g Qase QaXg QiL Qa4m QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qbx QaD QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam Qad Qaf Qaa.
Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG Qa9 QgS Qare.
Import Qarf Qakh Qdw.
Import Qacr QalB Qef.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA QXP Qj1 QkO.
Import Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.
Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
Import QCc QPw Qak0 QavM.
Import QnN Quc Qip Qq8 QiN QtT QMl Qb3 QOf Qpr QqY Qae QB6 Qsz QHN.
Import QbM Qs7 QEE Qdm Qaq Qqp Qbf QaS QbB Qa6t.
Import QnZ QcE Qb0 Qrh QoG Qht QafB Qv0 Qtc QadR.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QY QsB QcR Qbt Qac Qau QaY Qaug Qbx QEQ QaL Qcz QaA Qa0 Qoc QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck Qao4 Qah QnX Qa4l Qab Qbm.



Import QN QT Qhm QJ Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaV2 Qvz QDy Qwz Qyj.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.

Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdt Qdw.
Import Qacr QalB Qef QcE.
Import lemmas.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import Qtc QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.

Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
 
Import QzC QHh QW4 Qbc0 QaHM QakC Q4O QadR QPx.
Import Qa1p.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoh QkP QagD Qm9 QJW QbZ Qml Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGE Qb4 Qac Qae QQt QhZ.
Import QF4 Qc4 Qet Qb1 Qku Qaz QeI QfU Qa5 Q0G QN QT.
Import QuK QoI Qsp QMj Qi8 QcC QEO QlZ Qta Qdz Qa0 Qkv Qcz Qtr QG Qbu QaP Qau Qbx QdW.
Import finite_map.
Import string.
Import mlstring.
Import QFG QaY Qbg Qav Qak.
Import QMa Qku QaX Qg5.
Import QvI QbA Qm9 QbY.
Import Qag Qcc QLg.
Import QoC QbW QbK QbH Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagD QfU QU QJ Qau QdK QeT Qdg.
Import alignment.
Import Qauj Q0H QNq QaH.
Import Qbp QLg QoC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK.
Import Qkg Qkh.
Import QY QaD.

Import Qbx Qg4 QaZ.
Import Qlk Qam QbH QqN.
Import Qqh.
Import QQi QPZ QaRv Qib QiS Qh9 Qaj Qe6.
Import QRr.
Import QaSN Qbe QuF QCM QaR Qah Qbb Qdd Qauj Qbj QaX Qar Qa3 QaJ Qa0 QJ.

Import Qlw QdR Qbxi Q7C Qarf Qakh Qa5L QbHM QbpJ Qaoj Qaay QaWx QaeY QqH Qnn QajC Qdv QjN Qbu7 Qaad Qalf QadR QarX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QatO QY QbbW QCn QqN Qbn QTL Qqh QbTn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_code:=(function_body guestFn_htab_union_into).
Local Abbreviation set_body:=(function_body guestFn_htab_set).
Import QbZC QcHU.
Import QdJf QaSi.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial merge_program x ->top_state x hp owns bs ts arr old others ->seed_facts x hp old others Src bs ts bw ow ->
reached_budget merge_program x union_code(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(path_code _ _ (proj1 M) _ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(merge_points x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site & c & args & ls & rt & L & Here & En & -> & _)];[exfalso;exact(union_not_inside x u L)|].
assert(Ns:not_seq site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off & _ & _ & H)|_];[exact(H args ls rt Here En Root)|].
destruct(stage_seeded initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off & I & ->)|(y & Ry & Sy & Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(direct_union off)c M At T Ns L)as[(off2 & _ & _ & H)|(y & Ry & (h & o2 & Ty) & Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o & b & _ & _ & _ & _ & [(E & _)|(v & _ & Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(calls_reach _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o & b & Eo & _ & Eb & Re & [(-> & _)|(v & Ev & Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(seeded_words y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io & Ib & Inv0).
destruct(QbbW.load_word _ _ v Ev)as(v0 & ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in *.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in *.
assert(R2:reached merge_program x storage_loop e2).
{ refine(reached_trans _ _ _ _ _ _ Ry(reached_trans _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|
exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=guest_table)by exact(path_code _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 merge_loop_shape)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st /\typed_frame_inv owns bs ts arr o b(state_frame st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->
reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->
evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra & Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(lchild_child _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(typed_iteration_words merge_program x owns bs ts arr o b Cx
(fun u v r' flag key src Ru=>lookup_arm_words initial owns bs ts arr _ _ M(QaWx.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru))
(dec_clock a)z r(reached_trans _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
* rewrite(storage_body_locals e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
* rewrite(storage_body_locals e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
* destruct Nr as[-> | ->];exact Logic.I. }
destruct(lreach_while_ck _ _ e2 Inv site c I0 Step Lw)as[(-> & _)|(st & w & (Rs & Is) & G & Nz & Ck & Lr)].
+ contradiction.
+ pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(reached_trans _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
* rewrite(storage_body_locals e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
* rewrite(storage_body_locals e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End Qc45.

Module Qc46.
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
Import Qaj QaD Qcf QQA Qaf QaT Qat QZ Qag Qbp Qgt QCn Qba QU QY QsB QcR Qbt Qac QaM Qau QaY Qaug Qbx Qcs QEQ QaL Qcz QaA Qa0 Qoc QaE QaG Qae QaI Quw QBz Qos QaDc Qar QoG Qbj Qa2 QbX QaV Qay Qan Qck QiL Qao4 ProtectedGlobal Qah QnX Qa4l QaOR QaRF QaNV QaF QaO Qab Qbm.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QFB QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaEN QaV2 Qvz QDy Qwz Qyj QHt.
Open Scope N_scope.
Import Qb4 Qhi QaEN QaZ1 QaIi QwY Qbs QHt Qaa QdG QvK QFB QQ3 Qbf QG.
Import QU Qcs QaM QQ Q5g Qase QaXg QiL Qa4m QaE QaNV QaOR QaRF ProtectedGlobal QcG QaF QaO QgT QbV QgF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.

Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdt Qdw.
Import Qacr QalB Qef QcE.
Import lemmas.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG Qof QlK QZI QQN Qjq Qwo Q1A.
Import Qaki Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNc.
Import QbQ QaA Qxg.
Import QaFz Qayr.

Import QaNd.
Import Qauw Q7R Q0I QL1 Qcg QbR QcB Qay QgV QaN QG.
Import Qtc QaFB.
Import QCn Qbn QMQ QqN Qfx QaL Qa9g Qaj QZ.

Import QHr Qxp QtW Qf4 Qi3 QL6 Qd0 Qcs QaM QaOF QdQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Local Abbreviation listing:=(listed(free_layers++free_base)).
Import QzC QHh QW4 Qbc0 QaHM QakC Q4O QadR QPx.
Import Qa1p.
Open Scope N_scope.
Import QarX.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:reached_budget merge_program s counted_union_body n ->@reached_env F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X] in P;[injection P as <-|contradiction].
assert(E:p=counted_union_body).
{ assert(D0:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(counted_union_body,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _ <- _;reflexivity. }
subst p;exact Sites.
- exact(everywhere_reached _ _ _ _(free_env _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Lemma price_round:reached_budget merge_program s counted_union_body n ->reached_budget merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k & Q & Le).
intros u r t j At M E Good W.
pose proof(region_reached merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:reached_budget merge_program s counted_union_body n ->outer_entries s M ->
reached_budget merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:Qf4.work_at u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in *.
assert(Exact:Qf4.work_at u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((statement_steps(While merge_guard merge_round)+(statement_steps(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply dec_work_at;intros v V.
destruct(Outer u v At V)as(c & -> & Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply dec_work_at;intros z Z;cbn[eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in *.
assert(Mx:mapped x)by exact Map.
apply(sequence_work_at _ finish _ 2 x Mx);[|exact(@normal_quote_sound F _ free_env finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(signed_scan_distance_zero c)Le)].
refine(@scan_from_header F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(price_round Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:statement_steps(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->reached_budget merge_program s counted_union_body n ->outer_entries s M ->
Qf4.work_at s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m & Q & Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply listed_regions_sound;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as <- <-;exact(price_stage M Sites Outer). }
pose proof(region_reached merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in *;lia.
Qed.
End Budget.
End Qc46.

Module Qcge.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QEV QaO QaF Qag Qga Qax Qdy Qce.
Import QaiK QUc QWx QbB.
Import QGE QSw Qa0 Qbm.
Import Qail Q9j Qb7 Qan.
Import Qbc Qcj QcV Qb4 Qqu QtO QEO QmF QdW Qay.
Import QkP QH7 QQt QHa.
Import QMj QbI Qas QdH Qbx Qat Q0f Qcy.
Import QF3 QcI.
Import QbN QjK QiQ QSo Qf0 Qih Qfb QG2 Qgc Qdg QSN.
Import Qh2 Qe9 Qcr QcF Qib QZ QS2 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Import Qyr QTW.
Import Qsm QmJ QT QU QbZ Qap Qsp QlZ Qp3 Qai QcC QtA QeF Qdi Qi8 Qad Qau.
Import Qrj QLg.
Import Qku QaD QaX Qam QaG QXc Qph QeC Qbu Qjp QaY QbY Qac QbA Qi4.
Import Qae.
Import Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
Import QaA QkI QY Qub QaL QQ QcZ Qbh Qab Q7h QJ Que Qtg Qeu Qa5 QN QG Qo3 Qkp Qao QvU Q7P.
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh Qaa QcL.
Import Q74 QQ2 QPe Qdn QbF.
Import QuK Qkv QDj QbJ QaP Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qfm.
Import QBV QAq Qxw.
Import QkB QkL QbW Qky QvI Qiq QpN QoI.
Import QQR.
Import Q8l QKl QZH QnA QRz QNy QOw QabB QasA QaAd.
Import QJD.
Import QwW Qid QHh QagV Qasf QakC QaQ QaR Qa2 Qbe QaJ Qar QaH Qaym.
Import QR8 Qapg Qa5b.
Import QavR QvP Qamk QawY Qsu Qpp QqW Qa5c QavN Q8L.
Import Qaf6 Qa7D QarX Qbt2 QaSi Qbxj QqH Qaoj Qlw Qvj QXr.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls merge_program merge_heap_price.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QcHT Qcgd QbA3 QbA4 Qa6u QxJ QbA5 QY QwW Qid.
Import finite_map.
Import mlstring.
Definition outer_receipt (sys s:S) tx:Prop:=exists z tab,
reached tx_body sys storage_outer_tail z /\
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\
gas_cell z tx 32=panSem.Word tab /\gas_cell s tx 32=panSem.Word tab /\
gas_cell s tab 24=gas_cell z tab 24.

Import Qc43 Qc44 Qalf QadR Qab.
Import words.
Import Qc45 QbZC Qc46.
Definition merge_base:N:=Eval vm_compute in priced_merge (union_allowance inner_limit) 0.
Definition merge_byte:N:=875000000000.
Lemma merge_affine m d:120*m<=d ->priced_merge (union_allowance inner_limit) m<=merge_base+merge_byte*d.
Proof.
intros D.
assert(Unit:merge_step+union_allowance inner_limit<=merge_byte*120)by(vm_compute;discriminate).
change merge_base with(priced_merge (union_allowance inner_limit) 0);unfold priced_merge.
rewrite N.mul_0_r,N.add_0_r;apply N.add_le_mono_l.
eapply N.le_trans;[exact(N.mul_le_mono_r _ _ m Unit)|].
rewrite <-N.mul_assoc;apply N.mul_le_mono_l;exact D.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_merge_delta:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0) tx_body sys ->reached tx_body sys merge_program s ->
forall d,(forall z,reached tx_body (more_clock 1 sys) storage_outer_tail z ->room sys<=room z+d) ->
Qf4.work_at s merge_program (merge_base+merge_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ (transaction_merge_link covered_facts covered_histories)
(covered_more 1 _ (transaction_delta covered_facts covered_histories))))).
intros input ctxt s0 k (Facts & Link & Delta)sys s Root At d Bound.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Link sys s Root At)as(bs & tx & arr & extra & H & Old & (hp & old & others & Src & bw & ow & T & Seed & _) & z & tab & Rz & Tz & Oz & Os & Same).
destruct(Delta (more_clock 1 sys) z (more_reached 1 _ _ _ _ Root) Rz)
as(tx0 & tab0 & m & G & (_ & O) & (_ & Count) & Budget).
rewrite Tz in G;injection G as <-;rewrite Oz in O;injection O as <-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as <-.
change(room z+160+120*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof((merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed))as U.
pose proof(merge_outer_count _ s hp _ bs tx arr old others Src bw tab m M Site T Seed (eq_trans Same Count))as Outer.
intros r t j E Good W;refine(N.le_trans _ _ _(priced_merge_work s (union_allowance inner_limit) (w2n m) (path_mapped _ _ _ _ M Site) U Outer r t j E Good W)_).
apply merge_affine;lia.
Qed.
End Facts.
End Qcge.

Module Qcgf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao QbA QbY Qph Qh2 QwW Qid QHh QagV QvU QU Qck QaV Qac.
Import Qapg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaYG QxJ Qv3.
Import Lia.

Import QbA5.
Import QOX.
Lemma exchange_more {F} rate price byte (s:state 64 F):
mapped s ->has_heap s ->floor_ok tx_body=true ->
(forall d,(forall z,reached tx_body (more_clock 1 s) storage_outer_tail z ->room s<=room z+d) ->
paid_at rate s tx_body (price+byte*d)) ->
paid_at (rate+byte) s tx_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(floor_room _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached tx_body (more_clock 1 s) storage_outer_tail z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(tx_suffix (more_clock 1 s) z (more_clock 1 t) r M R (more_evaluate 1 _ _ _ _ E Nt) Good)as X;change(room t<=room z)in X;lia. }
destruct(P D r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia) r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
Qed.
End Qcgf.

Module Qcrz.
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
Import QkS QFq QuS QFA.
Import Qyi Qhx Qhg Qa1 QL2 Q3P Q3D Qjh QadB QJY QaiQ QatE QaD8 QaTj.
Import Q76 QaHE IRBackCapDecoderItems Qa1g Qa6s.
Import QacG QaTk Q5g QaMT.
Import Q4N QacH.
Import QbiC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Definition list_specs:specs:=[(strlit "access_list_payload_len",cost_only 5331109037302060416746);(strlit "auth_list_payload_len",cost_only 34753665834868795242671);(strlit "auth_payload_len",cost_only 2000);
(strlit "tx_put_u256",cost_only 13100);(strlit "rlp_encode_word",cost_only 390);(strlit "rlp_list_header_len",cost_only 200);(strlit "rlp_encode_list_header",cost_only 390);
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) (fun vs v=>string_put vs v /\string_source vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[refine(row_spec F _ _ _ _ _ D1 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D2 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D4 (put_wide F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(string_spec F)|apply specs_nil].
Qed.
Definition grants_price:N:=34753666000000000000000.
Theorem grants_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_authorizations) grants_price.
Proof.
refine(abstract_budget list_specs 30 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 32)%w 120 i /\a<=34753665834868795252671+60000*i)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co);pose proof(chain_top (b+n2w 32)%w 120 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain (_+_+n2w 32)%w |- _=>exact(place_next _ 120 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
Definition access_price:N:=11000000000000000000000.
Theorem access_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) access_price.
Proof.
refine(abstract_budget list_specs 60 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=5331109037302060426746+4000000000000*i)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with |- goes _ _ (While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_) _ ?t _ _ _ _=>
assert(Start:t<=a+3000) by nums;revert Start;generalize t;intros t0 Start;
apply(open_loop (fun l _ e=>exists j p q,l=[(strlit "j",ValWord (n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];
intros l u' e (j & p' & q' & -> & Ch' & Co');pose proof(chain_top keys 32 j eq_refl Ch') as Top';unfold domain_size in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_ /\string_source [_;_;panSem.Val(Word (n2w 32))] _ |- _=>destruct S as [_ S];unfold string_source in S;specialize(S ltac:(vm_compute;discriminate)) end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(place_next _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(inside_place _ _ S _) end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain (_+_+n2w 16)%w |- _=>exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
End Qcrz.

Module QdJg.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp4 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj Qdl QiS Qps Qb8 Qjb QaR Qcx Qne QaP Ql6 QnQ Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QcH Qak Qav QhL QcB Qe8 QgZ Qcg Qb4 Qao Qml Qab QaI Qdy QgV Qax QaY Qdk Qfb QeZ QaT9 QaUl QfY QcG Qbs QaO QaF Qac QgO Qai QbN Qhi Qag.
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
Import QG Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import Qa8 QGC Qat QZ Qau Qaq QaB Qdj Qaj QaC QaI.
Import QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG Qgz Qpw.
Import QG9 Qcs.
Import Qe6 Qac.
Import Qc5 QLk QaZ.
Import QmT.
Import QiO Qaa QbQ Qba.
Import QAR.
Import Qss.
Import QaO QN0 QgT Qq1 QbO QE8 QmR QrG Qfr QaU QhS QbB QfG Qt3.
Import QcG QaF QN QT QU QQ.
Import Qbf QJ Q2s QIW QbV.
Import QuS QM1 QawZ Q5H Qamt QXN QalY Qanx QamE Qarz QUj.
Import Qac7 QE4 QrX Qsc Qwz.
Import QaU5 Qaww Q2a QaXh QaTl.
Import Q07 QgF QdG Q4N Qa9y QatE QbNN Qbbh QaMT QbiC QaIi QbZc QrR QyH Qhm QaqI Q37 Qanb Qv3 QKP.
Import Qcrz QaK1 Qaqr.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step (l:list(mlstring*N)) f:=match FLOOKUP guest_table f with None=>l|Some(_,(p,_))=>
match counted_quote (full_over l) 2 p with Some n=>(f,n)::l|None=>l end end.
Definition signing_plan:=List.map strlit ["tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::message_list.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque guest_table full_prices counted_quote full_over.
Lemma signing_step_ok l f:List.Forall (given_on root start) l ->List.Forall (given_on root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|] eqn:D;[|exact G].
destruct(counted_quote _ 2 p)as[n|] eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn [fst snd] in *;rewrite D in D0;injection D0 as <- <- <-.
exact(reached_counted_quote root start _ 2 (full_over_ok _ _ l G) p n Q).
Qed.
Theorem signed_list_ok:List.Forall (given_on root start) message_list ->List.Forall (given_on root start) signed_list.
Proof.
intros G;rewrite <-signed_list_checked.
apply (fold_property signing_step (List.Forall (given_on root start)) signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|exact G]].
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (grants_work F)).
Qed.
End Over.
Eval vm_compute in List.map snd (List.firstn 15 signed_list).
End QdJg.

Module Qcgg.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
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
Import QN QT Qhm QG QQ QJ Qaa Qak Qav QaF QaO QN0 Qaf Qan Qax QgN.

Import QbTo Qblm QbZs QaYF QbnX Qaqr.
Import QQX Qwz QBu QrX Qsc Qvz QFz QDy QKP QaT8 Qbm QwW Qba QaM QaV QbX Qbc QU QaK1 QaRd QxJ QgT Qaa6 Qv3 QY8 QPx Qab.

Import QcfW Qcrj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import Qbxk QaU9.
Theorem deletions_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>returns_paid tx_rate QG.entry_call (set_clock k s0) QaYF.del_loop del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>deletion_bound (set_clock k s0) deletion_rows_limit)) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ (covered_lists A B) Dels))).
intros input ctxt s0 k (Facts & (L & _) & Count);unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(full_over_ok QG.entry_call (set_clock k s0) message_list L)as E.
rewrite <-del_paid_is;refine(del_loop_paid _ M tx_rate item_price row_flat deletion_rows_limit _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps & rt & D);exact(E _ ps item_program rt item_price D item_price_is).
- exact(marked_quote_ok QG.entry_call _ [] _ E (List.Forall_nil _) _ _ row_flat_is).
Qed.
End Qcgg.

Module Qc47.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qo8 QN QT QJ Qaf QQ Qao Qab Qaa Qac Qat QbC Qa4 QeL Q5l QaG Qan Qae Qad Qhv Qby QP7 QcP QaZ Qah QU QZ QaL Qak.
Open Scope N_scope.
Import QsH QcR Qg7 QfG.
Import Qgb.
Import QaM QaTB Qjp.
Import QG Qq4 QhL QgZ QcX QcB Qay Qbx QaA QbP QhX QbH Qam.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qgb QaM.
Open Scope N_scope.
Import QaL Qab QaaX.
Import QkP Qan Qah ProtectedGlobal Qbh Qbu Qbp Qcc QG Qae QbP Qat QsH QcX QU Qjp Qac QQ Qak Qaf.
Import Ast.
Import QN QT Qao QaW Qes Qaus Qbx QaA Qad QZ Qaa QJ QbP.
Import SourceSemantics Parameters.
Import alignment.
Import QaaX QQw QxJ Qv3.
Local Opaque evaluate guest_table.
 
Lemma authority_output_size {F}(gate last:state 64 F)ret hp:
mapped gate ->heap_ptr_at gate hp ->w2n hp<=w2n heap_limit ->
evaluate(authority_output,gate)=(Some(panSem.Return ret),last) ->
ret=ValWord hp /\heap_ptr_at last(heap_next hp(n2w 24)) /\
w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit.
Proof.
intros Mg H High Out;unfold heap_ptr_at in H.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Out)as(vs & alloc & ls & rt & val & z & fin & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 Mg),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24)val (proj1 Mg)eq_refl Alloc)as(dst & Ptr & Grow & Cap & -> & Mem & G)end.
change(heap_ptr_at gate dst)in Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow High);change(w2n(n2w 24:word 64))with 24 in Grow.
match type of Tail with evaluate(_,?entry)=_=>set(u:=entry)in * end.
destruct(returning_sequence authority_copy authority_return u fin ret eq_refl Tail)as(mid & Copy & Ret).
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Alloc Mg)).
destruct(returning_local_call u mid None _ _ Copy)as(p & ls & rt & rv & v & (xs & Args & Look & _) & Body & Frame & Loc).
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu)Fn Look)as ->.
pose proof(memcpy_globals (set_locals ls(dec_clock u)) v _ (proj1 Mu)Body)as Globals.
assert(Dst:has_word mid(strlit "addr")hp).
{ unfold has_word;rewrite Loc;unfold u;cbn[restored_bindings set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(return_local_state _ _ _ _ Ret)as ->.
unfold authority_return in Ret;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite Dst in Ret;destruct(_<=?_)in Ret;[injection Ret as <-|discriminate Ret].
split;[reflexivity|split].
- unfold heap_ptr_at;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 24))));rewrite(f_equal (@globals _ _)Frame:globals mid=globals v),Globals.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 24))));rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity].
- exact(conj Grow Cap).
Qed.
Theorem successful_authority_size {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(recovery_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
ret=ValWord hp /\heap_ptr_at t(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit.
Proof.
intros M H Cap E NZ.
destruct(checked_nonzero_prefix _ _ _ _ recovery_capture_path recovery_body s s t ret (reached_root _ _)E NZ)
as(gate & last & Path & Visit & _ & Run).
pose proof(prefix_global_binding _ _ (preserves_key_sound _ 4) _ _ _ _ _ Path (proj1 M)authority_capture_globals)as Heap.
assert(Hg:heap_ptr_at gate hp)by(unfold heap_ptr_at;rewrite Heap;exact H).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Run)as(end1 & E1 & Frame1);rewrite E in E1;injection E1 as <-.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Mark & R & Tail & ->).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return (set_locals ls(dec_clock gate)) z (Var Global(strlit "heap_ptr")) hp val Hg Mark)as(-> & ->).
match type of Tail with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Slot:has_word entry(strlit "mark")hp)by(unfold has_word,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_nonzero_prefix _ _ _ _ recovery_release_path recovery_body s entry fin ret R Tail NZ)
as(release & end2 & Path2 & At2 & Keep & Run2).
assert(Slot2:has_word release(strlit "mark")hp)by(unfold has_word;rewrite(Keep _ (or_introl eq_refl));exact Slot).
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Run2)as(end3 & E3 & Frame2);rewrite Tail in E3;injection E3 as <-.
destruct(returning_sequence release_authority authority_output release end2 ret eq_refl Run2)as(alloc & Release & Out).
destruct(release_mark_call release alloc hp (path_code _ _ (proj1 M) _ _ At2) Slot2 Release)as(Ptr & _).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Release))as Site.
destruct(authority_output_size alloc end2 ret hp (path_mapped _ _ _ _ M Site)Ptr Cap Out)as(Val & Top & Size).
split;[exact Val|split;[|exact Size]].
unfold heap_ptr_at;rewrite(f_equal (@globals _ _)Frame1:globals t=globals fin),(f_equal (@globals _ _)Frame2:globals fin=globals end2);exact Top.
Qed.
Theorem recovery_keeps {F}(s t:state 64 F)ret:mapped s ->has_heap s ->
evaluate(recovery_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->room t+24<=room s.
Proof.
intros M(low & hp & H & _ & Cap)E NZ.
destruct(successful_authority_size s t hp ret M H Cap E NZ)as(_ & Top & Lo & Hi).
rewrite(room_at s hp H Cap),(room_at t _ Top Hi);lia.
Qed.
End Qc47.

Module QdJh.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Open Scope N_scope.
Import Qd0 QQw Qc47 QxJ Qv3.
Local Opaque evaluate guest_table.
 
Example recovery_floor:floor_ok recovery_body=true.
Proof. vm_compute;reflexivity. Qed.
Example recovery_entry:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)).
Proof. vm_compute;reflexivity. Qed.
Section Split.
Context {F:Type}.
Variables C hi:N.
Variable slot:mlstring.
Variable root:prog 64.
Variable start:state 64 F.
Definition zero_paid p b:=forall s,reached root start p s ->mapped s ->has_heap s ->has_word s slot(n2w 0) ->paid_at C s p b.
Definition banked(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
k+owed C r t<=b+C*room s /\(resumes r=true ->has_heap t) /\(r=None ->has_word t slot(n2w 0) \/k+hi+C*room t<=b+C*room s).
Definition bank p b:=forall s,reached root start p s ->mapped s ->has_heap s ->has_word s slot(n2w 0) ->banked s p b.
Lemma zero_other (s:state 64 F) key v:key<>slot ->has_word s slot(n2w 0) ->has_word(set_var key v s)slot(n2w 0).
Proof. intros Ne Z;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[contradiction(Ne Bad)|exact Z]. Qed.
Lemma kept_zero (u:state 64 F):has_word u slot(n2w 0+n2w 0)%w ->has_word u slot(n2w 0).
Proof. rewrite(proj1 WORD_ADD_0);auto. Qed.
Lemma restored_zero (x:state 64 F) key o:key<>slot ->has_word x slot(n2w 0) ->has_word(set_locals(res_var(locals x)(key,o))x)slot(n2w 0).
Proof. intros Ne Z;unfold has_word;cbn[set_locals locals];destruct o;cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _)as[Bad|_];try exact Z;contradiction(Ne Bad). Qed.
Lemma bank_skip:bank panLang.Skip 1.
Proof.
intros s Re M H Z r t k E Nt W;rewrite evaluate_eqn in E;injection E as <- <-;rewrite source_work_unfold in W;injection W as <-.
split;[cbn[owed resumes];change(statement_steps panLang.Skip)with 1;lia|split;[intros _;exact H|intros _;left;exact Z]].
Qed.
Lemma zero_bound (s:state 64 F) v:eval s(panLang.Const(n2w 0))=Some v ->has_word(set_var slot v s)slot(n2w 0).
Proof. intro V;injection V as <-;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]. Qed.
Lemma zero_of_paid p a:returns_paid C root start p a ->zero_paid p a.
Proof. intros P s Re M H _;exact(P s Re M H). Qed.
Lemma zero_guard p a:let g:=Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)) in zero_paid(If g p panLang.Skip)(statement_steps(If g p panLang.Skip)+(1+a)).
Proof.
intros g s Re M H Z r t k E Nt W.
assert(G:eval s g=Some(ValWord(n2w 0)))by(unfold g;cbn[eval];rewrite Z;vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite G in W;rewrite<-?source_work_unfold in W.
change((if negb(bool_decide((n2w 0:word 64)=n2w 0))then evaluate(p,s)else evaluate(panLang.Skip,s))=(r,t))in E.
change(prefix_grade(statement_steps(If g p panLang.Skip))(if negb(bool_decide((n2w 0:word 64)=n2w 0))then source_work statement_steps p s else Some 1)=Some k)in W.
assert(Nb:bool_decide((n2w 0:word 64)=n2w 0)=true)by(vm_compute;reflexivity);rewrite Nb in E,W.
cbn[negb]in E,W;rewrite evaluate_eqn in E;injection E as <- <-.
change(Some(statement_steps(If g p panLang.Skip)+1)=Some k)in W.
assert(Hk:k=statement_steps(If g p panLang.Skip)+1)by(clear -W;congruence);subst k.
split;[cbn[owed resumes];lia|intros _;exact H].
Qed.
Lemma zero_dec key sh e q n:key<>slot ->zero_paid q n ->zero_paid (Dec key sh e q) (statement_steps(Dec key sh e q)+n).
Proof.
intros Ne Q s Re M H Zs r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q (set_var key v s) (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H (zero_other s key v Ne Zs) o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(statement_steps(Dec key sh e q)+j+owed C o z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma zero_open sh e q n:e=panLang.Const(n2w 0) ->zero_paid q n ->returns_paid C root start (Dec slot sh e q) (statement_steps(Dec slot sh e q)+n).
Proof.
intros He Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (slot,v)) s)with(set_var slot v s)in *.
destruct(evaluate(q,set_var slot v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var slot v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q (set_var slot v s) (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H (zero_bound s v (eq_trans(f_equal(eval s)(eq_sym He))V)) o z j B Nt J)as(P & G).
change(room(set_var slot v s))with(room s)in P.
split;[change(statement_steps(Dec slot sh e q)+j+owed C o z<=statement_steps(Dec slot sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma zero_bind key sh f args q a b:key<>slot ->
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->returns_paid C root start body a) ->zero_paid q b ->
zero_paid (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+b)).
Proof.
intros Ne P Q s Re M H Zs r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:returns_paid C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r0]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body (set_locals ls (dec_clock s)) (reached_child _ _ _ _ _ _ Re (bound_run key sh f args q s body ls rt En)) M H)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;cbn [owed resumes] in X;
try solve [injection W as <-;injection E as <- <-;split;[cbn [owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q entry (reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)) Mz (Y eq_refl) (zero_other (set_locals (locals s) z) key v Ne Zs) o2 y h Qe) as (X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as <- <-;injection W as <-;split;[lazymatch goal with |-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y) end;nia|exact Y2].
Qed.
Lemma zero_seq p q a b:nested_stride slot p=Some 0 ->zero_paid p a ->zero_paid q b ->zero_paid (Seq p q) (1+(a+b)).
Proof.
intros Same P Q s Re M H Zs r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H Zs)as Ps.
pose proof(nested_stride_sound slot p 0 Same s _ Zs)as Kept;
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C (Some z) u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
destruct(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) (kept_zero _ Kept) _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma bank_if e p q a b:bank p a ->bank q b ->
bank (If e p q) (statement_steps(If e p q)+N.max a b).
Proof.
intros P Q s Re M H Zs r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[[[w]| |]|] eqn:G;try solve[injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|split;discriminate]].
rewrite <-?source_work_unfold in W.
pose proof(reached_child _ _ _ _ _ _ Re (branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in *.
- destruct(source_work_total statement_steps q s)as[j J];rewrite J in W;injection W as <-.
destruct(Q s Edge M H Zs _ _ _ E Nt J)as(X & Y & Z1);split;[lia|split;[exact Y|intro N0;destruct(Z1 N0)as[Z2|Z2];[left;exact Z2|right;lia]]].
- destruct(source_work_total statement_steps p s)as[j J];rewrite J in W;injection W as <-.
destruct(P s Edge M H Zs _ _ _ E Nt J)as(X & Y & Z1);split;[lia|split;[exact Y|intro N0;destruct(Z1 N0)as[Z2|Z2];[left;exact Z2|right;lia]]].
Qed.
Lemma bank_seq p q a b:bank p a ->zero_paid q b ->returns_paid C root start q hi ->zero_paid (Seq p q) (1+(a+b)).
Proof.
intros P Q Dear s Re M H Zs r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H Zs)as Ps.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y & _);injection W as <-;split;[change(1+j+owed C (Some z) u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y & [Z|Rich]);[exact eq_refl|..];cbn [owed resumes] in X.
+ destruct(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) Z _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
+ destruct(Dear u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) _ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma bank_recover key args rest a y:let f:=strlit "recover_authority" in let test:=Cmp NotEqual(Var Local key)(panLang.Const(n2w 0)) in let q:=If test rest panLang.Skip in
key<>slot ->reached_budget root start recovery_body a ->returns_paid C root start rest y ->y+hi<=C*24 ->
bank (DecCall key One f args q) (statement_steps (DecCall key One f args q)+(a+(statement_steps q+1))).
Proof.
intros f test q Ne P Q Cap s Re M H Zs r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|split;discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|split;discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(body=recovery_body)as ->.
{ unfold lookup_code in L;rewrite(proj1 M)in L;change(FLOOKUP guest_table f)with(FLOOKUP guest_table(strlit "recover_authority"))in L;rewrite recovery_entry in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
set(entry:=set_locals ls(dec_clock s))in *.
pose proof(reached_child _ _ _ _ _ _ Re (bound_run key One f args q s recovery_body ls rt En))as Rb.
pose proof(paid_flat C root start recovery_body a recovery_floor P entry Rb M H)as Bd.
destruct (evaluate(recovery_body,entry)) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps recovery_body entry) as [j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);pose proof(P entry o z j Rb M B Good J)as Flat;change(room entry)with(room s)in X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;cbn [owed resumes] in X;
try solve [injection W as <-;injection E as <- <-;split;[cbn [owed resumes];try change(room(empty_locals z))with(room z);nia|split;[try discriminate;intros _;exact(Y eq_refl)|discriminate]]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|split;discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
match type of W with context [source_work _ q ?e0] =>set(next:=e0)in * end.
assert(Zn:has_word next slot(n2w 0))by exact(zero_other (set_locals (locals s) z) key v Ne Zs).
assert(Kn:FLOOKUP(locals next)key=Some v)by(unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity]).
destruct v as [[w]|fs|nm fs];cbn[shape_of] in S1;try discriminate S1.
assert(Reach:reached root start q next)by exact(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)).
destruct (source_work_total statement_steps q next) as [h Hw];rewrite Hw in W.
destruct (evaluate(q,next)) as [o2 y0] eqn:Qe;injection E as <- <-;injection W as <-.
pose proof(evaluate_eqn q next)as Q1;rewrite Qe in Q1;unfold q in Q1;cbn[evaluate_body]in Q1.
assert(T0:eval next test=Some(ValWord(if bool_decide(w=n2w 0)then n2w 0 else n2w 1))).
{ unfold test;cbn[eval];rewrite Kn;cbn;destruct(bool_decide(w=n2w 0))eqn:Bw;[apply bool_decide_spec in Bw;subst w|];cbn;rewrite ?Bw;reflexivity. }
rewrite T0 in Q1.
unfold q in Hw;rewrite source_work_unfold in Hw;cbn[work_layer]in Hw;rewrite T0 in Hw;rewrite<-?source_work_unfold in Hw.
destruct(bool_decide(w=n2w 0))eqn:Bw.
- cbn in Q1,Hw;rewrite evaluate_eqn in Q1;cbn[evaluate_body]in Q1;injection Q1 as -> ->.
injection Hw as <-.
split;[lazymatch goal with |-_+owed C _ ?w<=_=>change(owed C None w)with(C*room z) end;change(statement_steps q)with 4;lia|split;[intros _;exact(Y eq_refl)|intros _;left]].
exact(restored_zero next key _ Ne Zn).
- assert(N1:bool_decide((n2w 1:word 64)=n2w 0)=false)by(vm_compute;reflexivity).
cbv beta iota in Q1,Hw,T0;try match type of Q1 with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Q1;cbn[negb]in Q1 end;try match type of Hw with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Hw;cbn[negb]in Hw end.
assert(Edge:reached root start rest next).
{ pose proof(branch_run test rest panLang.Skip next(n2w 1)T0)as Br;match type of Br with context[negb ?b]=>let Nb:=fresh in assert(Nb:b=false)by(vm_compute;reflexivity);rewrite Nb in Br;cbn[negb]in Br end;exact(reached_child _ _ _ _ _ _ Reach Br). }
destruct(source_work_total statement_steps rest next)as[j2 J2];rewrite J2 in Hw;assert(Hh:h=4+j2)by(change(Some(4+j2)=Some h)in Hw;clear -Hw;congruence);clear Hw;subst h.
destruct(Q next Edge Mz(Y eq_refl)o2 y0 j2(eq_sym Q1)good J2)as(X2 & Y2).
assert(W0:ValWord w<>ValWord(n2w 0))by(intro Bad;injection Bad as Bad;pose proof(proj2(bool_decide_spec(w=n2w 0))Bad)as Bt;congruence).
pose proof(recovery_keeps entry z(ValWord w)M H B W0)as Took;change(room entry)with(room s)in Took.
assert(Mul:C*room z+C*24<=C*room s)by(rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact Took).
change(room next)with(room z)in X2.
split;[lazymatch goal with |-_+owed C _ ?w0<=_=>change(owed C o2 w0)with(owed C o2 y0) end;try(change(statement_steps q)with 4);lia|split;[exact Y2|intros ->;right]].
cbn[owed resumes]in X2;lazymatch goal with |-_+C*room ?w0<=_=>change(room w0)with(room y0) end;try(change(statement_steps q)with 4);lia.
Qed.
End Split.
End QdJh.

Module QbA6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Import SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import QaM QOo.
Import QZ QRr QcG QaF QaO.
Import string.
Import mlstring.
Import Ast.
Import QRr QcG QaF QaO QZ0 QT Qyi.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import QZC Qd2 QQ QaF QaO QgF QdG Qhm QcG Qbf Qpw Qaa QJ Qbu Qgz QaA Qcy Qa5 Qao Qbs QgT.
Import Qbof Qbog QbAQ QaL Qci QU QW4.
Import QkS Qgu QOo Qd0 Qyi Q2s QaU5.
Import QuS QM1 QaqI Q5H QXN QalY Qanx QaV0 QamE Q37 Qanb QaMd QUj.
Import QE4 QrX Qsc Qwz.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qaww QQX QxJ Qv3 QauY.
Open Scope N_scope.
Import Qd0 QQw QaDA Qc47 QdJh.
Local Opaque evaluate source_work.
 
Local Abbreviation slot:=(strlit "authority").
Definition under(p:prog 64):prog 64:=match p with Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>b|_=>panLang.Skip end.
Definition first_part(p:prog 64):prog 64:=match p with Seq a _=>a|_=>panLang.Skip end.
Definition taken(p:prog 64):prog 64:=match p with If _ a _=>a|_=>panLang.Skip end.
Definition opened:=under auth_item.
Definition checks:=under(under(under(under(under opened)))).
Definition check_one:=first_part checks.
Definition check_two:=first_part(under checks).
Definition recovering:=first_part(under(under checks)).
Definition closing:=under(under(under checks)).
Definition commits:=taken(first_part closing).
Definition advance:=under closing.
Definition recovered:=taken(under(taken(taken recovering))).
Definition bound_at(p:prog 64):exp 64:=match p with Dec _ _ e _|If e _ _=>e|_=>panLang.Const(n2w 0)end.
Definition bound_shape(p:prog 64):shape:=match p with Dec _ sh _ _=>sh|_=>One end.
Definition bound_args(p:prog 64):list(exp 64):=match p with DecCall _ _ _ l _=>l|_=>[]end.
Definition ea:=bound_at auth_item.
Definition eb:=bound_shape(under opened).
Definition ec:=bound_at(under opened).
Definition ed:=bound_args(under(under opened)).
Definition ee:=bound_args(under(under(under opened))).
Definition ei:=bound_at(under(under(under(under opened)))).
Definition eg:=bound_at recovering.
Definition eh:=bound_at(taken recovering).
Definition ej:=bound_args(taken(taken recovering)).
Example item_shape:let q:=Dec(strlit "cid_ok")One ei checks in
auth_item=Dec(strlit "auth")One ea opened /\opened=Dec slot One(panLang.Const(n2w 0))(Dec(strlit "cid")eb ec(DecCall(strlit "cz")One(strlit "u256_is_zero")ed(DecCall(strlit "cfit")One(strlit "u256_fits_word")ee q))) /\
checks=Seq check_one(Seq check_two(Seq recovering closing)) /\
recovering=If eg(If eh(DecCall(strlit "rec")One(strlit "recover_authority")ej(If(Cmp NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)))recovered panLang.Skip))panLang.Skip)panLang.Skip /\
closing=Seq(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)advance.
Proof. repeat split. Qed.
Example item_strides:nested_stride slot check_one=Some 0 /\nested_stride slot check_two=Some 0 /\nested_stride slot(first_part closing)=Some 0.
Proof. repeat split;vm_compute;reflexivity. Qed.
Definition part_rate C m p:option N:=paid_quote C (plain_at m) (normal_lookup m) (commit_rate C m) no_mark 60 p.
Definition cheap_item C m:option N:=
match normal_lookup m(strlit "u256_is_zero"),normal_lookup m(strlit "u256_fits_word"),normal_lookup m(strlit "recover_authority") with Some z,Some w,Some v=>
match part_rate C m check_one,part_rate C m check_two,part_rate C m recovered,part_rate C m closing,part_rate C m advance with Some a,Some b,Some y,Some hi,Some s=>
if y+hi<=?C*24 then Some(60+z+w+v+a+b+s) else None |_,_,_,_,_=>None end|_,_,_=>None end.
Definition low_rate C m:option N:=match cheap_item C m with None=>None|Some n=>
paid_quote C (plain_at m) (normal_lookup m) (commit_rate C m) (loop_mark (statement_steps auth_loop+(statement_steps auth_loop+n)*window_budget 120)) 60 auth_program end.
Local Opaque sharp_low sharp_rows sharp_loops guest_table paid_quote.
Example flat_floors:floor_ok(function_body guestFn_u256_is_zero)=true /\floor_ok(function_body guestFn_u256_fits_word)=true.
Proof. split;vm_compute;reflexivity. Qed.
Example flat_decls:option_map(fun d=>fst(snd d))(FLOOKUP guest_table(strlit "u256_is_zero"))=Some(function_body guestFn_u256_is_zero) /\
option_map(fun d=>fst(snd d))(FLOOKUP guest_table(strlit "u256_fits_word"))=Some(function_body guestFn_u256_fits_word).
Proof. split;vm_compute;reflexivity. Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:summary_map.
Hypothesis Env:reached_env root start (normal_lookup m).
Lemma part_ok p n:part_rate C m p=Some n ->returns_paid C root start p n.
Proof.
intro Q;unfold part_rate in Q.
assert(N0:forall q j,List.In (q,j) (marked_regions no_mark p) ->returns_paid C root start q j) by (intros q j In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C (plain_at m) (normal_lookup m) (commit_rate C m) no_mark root start (plain_at_ok root start m Env) Env (commit_rate_ok root start C m Env) 60%nat p n N0 Q).
Qed.
Lemma flat_callee f body n:option_map(fun d=>fst(snd d))(FLOOKUP guest_table f)=Some body ->floor_ok body=true ->normal_lookup m f=Some n ->
forall ps b rt,FLOOKUP guest_table f=Some(ps,(b,rt)) ->returns_paid C root start b n.
Proof.
intros D Fl Q ps b rt L;pose proof L as L0;rewrite L in D;injection D as ->;exact(paid_flat C root start body n Fl(Env f ps body rt n L0 Q)).
Qed.
Lemma cheap_item_ok n:cheap_item C m=Some n ->returns_paid C root start auth_item n.
Proof.
unfold cheap_item;intro Q.
repeat match type of Q with match ?o with Some _=>_|None=>_ end=_=>let E:=fresh "E" in destruct o eqn:E;[|discriminate Q] end.
destruct(_<=?_)eqn:Cap in Q;[|discriminate Q];apply N.leb_le in Cap.
destruct item_shape as(S1 & S2 & S3 & S4 & S5);destruct item_strides as(T1 & T2 & T3).
set(hi:=n6)in *.
assert(Tail:zero_paid C slot root start closing(1+(statement_steps(If(Cmp NotEqual(Var Local slot)(panLang.Const(n2w 0)))commits panLang.Skip)+(1+0)+n7))).
{ rewrite S5;refine(zero_seq C slot root start _ _ _ _ _ _ _);[rewrite S5 in T3;exact T3|exact(zero_guard C slot root start commits 0)|exact(zero_of_paid C slot root start _ _(part_ok _ _ E6))]. }
pose proof(bank_recover C hi slot root start(strlit "rec")ej recovered n2 n5 ltac:(discriminate)
(Env _ _ _ _ _ recovery_entry E1)(part_ok _ _ E4)Cap)as Rec.
pose proof(bank_if C hi slot root start eh _ _ _ _ Rec(bank_skip C hi slot root start))as Rec2.
pose proof(bank_if C hi slot root start eg _ _ _ _ Rec2(bank_skip C hi slot root start))as Rec3.
rewrite<-S4 in Rec3.
pose proof(bank_seq C hi slot root start _ _ _ _ Rec3 Tail(part_ok _ _ E5))as Q3.
pose proof(zero_seq C slot root start _ _ _ _ T2(zero_of_paid C slot root start _ _(part_ok _ _ E3))Q3)as Q2.
pose proof(zero_seq C slot root start _ _ _ _ T1(zero_of_paid C slot root start _ _(part_ok _ _ E2))Q2)as Q1.
rewrite<-S3 in Q1.
pose proof(zero_dec C slot root start(strlit "cid_ok")One ei _ _ ltac:(discriminate)Q1)as Q0.
pose proof(zero_bind C slot root start(strlit "cfit")One(strlit "u256_fits_word")ee _ _ _ ltac:(discriminate)(flat_callee _ _ _ (proj2 flat_decls)(proj2 flat_floors)E0)Q0)as P3.
pose proof(zero_bind C slot root start(strlit "cz")One(strlit "u256_is_zero")ed _ _ _ ltac:(discriminate)(flat_callee _ _ _ (proj1 flat_decls)(proj1 flat_floors)E)P3)as P2.
pose proof(zero_dec C slot root start(strlit "cid")eb ec _ _ ltac:(discriminate)P2)as P1.
pose proof(zero_open C slot root start One _ _ _ eq_refl P1)as P0;cbv zeta in P0;rewrite<-S2 in P0.
pose proof(paid_dec C root start(strlit "auth")One ea _ _ P0)as Pa;rewrite<-S1 in Pa.
refine(paid_mono C root start _ _ _ Pa _).
match type of Q with Some ?x=Some _=>assert(Qn:x=n)by(clear -Q;congruence)end;rewrite<-Qn;clear.
repeat match goal with |-context[statement_steps ?p]=>let v:=eval vm_compute in(statement_steps p)in change(statement_steps p)with v end.
lia.
Qed.
Local Opaque auth_program auth_loop auth_item.
Theorem low_rate_ok n:low_rate C m=Some n ->returns_paid C root start (function_body guestFn_set_delegation) n.
Proof.
intro Q;unfold low_rate in Q;destruct(cheap_item C m) as [k|] eqn:I;[|discriminate Q].
pose proof(cheap_item_ok k I)as Item.
set(l:=statement_steps auth_loop+(statement_steps auth_loop+k)*window_budget 120) in Q.
assert(N1:forall q j,List.In (q,j) (marked_regions (loop_mark l) auth_program) ->returns_paid C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as [In|[]];apply pair_equal_spec in In as [<- <-];exact(auth_loop_paid C root start k Item). }
exact(paid_quote_ok C (plain_at m) (normal_lookup m) (commit_rate C m) (loop_mark l) root start (plain_at_ok root start m Env) Env (commit_rate_ok root start C m Env) 60%nat auth_program n N1 Q).
Qed.
End Low.
 
Definition low_given d:list(mlstring*N):=(strlit "destroy_storage",d)::List.tl round_given.
Definition low_destroy:N:=10^14.
Definition low_byte:N:=45*10^13.
Definition low_flat:N:=6968872646136526584954.
Lemma low_checked:is_some(low_rate low_byte(auth_map(low_given low_destroy)))low_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.


Local Opaque low_rate auth_map.
 
End QbA6.

Module Qb6U.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp4 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj Qdl QiS Qps Qb8 Qjb QaR Qcx Qne QaP Ql6 QnQ Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QcH Qak Qav QhL QcB Qe8 QgZ Qcg Qb4 Qao Qml Qab QaI Qdy QgV Qax QaY Qdk Qfb QeZ QaT9 QaUl QfY QcG Qbs QaO QaF Qac QgO Qai QbN Qhi Qag.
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
Import QN QT Qhm QG Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import Q07 QyH QdG QaF QQ QJ Qv3 QKP.

Import QaK1 QaRd QQX QUj Q4N QaDA QaDC QbNP QrX Qwz QDy QbV QJ QaqI QgF Q37.
Import QaXh QaTl Q2a Qvz Qsc Qbf Qacj Qal0 Qajp Qany QadR Qalf.
Open Scope N_scope.
Import Qaqr Qaww QUj Qcry QaLI QbN6 Qapi QQX QaDA.
Import QaUa QbA6.
Local Opaque evaluate guest_table guestAst evaluate_decls low_rate.
 
Lemma marked_checked:is_some(low_rate low_byte(auth_map marked_given))low_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma marked_checked_lean:is_some(low_rate lean_rate(auth_map marked_given))low_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque auth_map.
Theorem delegation_at_rate C n:is_some(low_rate C(auth_map marked_given))n=true ->signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid C QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) n).
Proof.
intros Q O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(function_body guestFn_set_delegation)s C(auth_map marked_given)_ n(is_some_eq _ _ Q)s(reached_root _ _)).
exact(with_sign_ok _ _ _(upper_env(function_body guestFn_set_delegation)s marked_given Gm)).
Qed.
Theorem delegation_low_lean:signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid lean_rate QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) low_flat).
Proof. exact(delegation_at_rate _ _ marked_checked_lean). Qed.
Theorem delegation_low_byte:signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid low_byte QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) low_flat).
Proof. exact(delegation_at_rate _ _ marked_checked). Qed.
End Qb6U.

Module QbTH.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp4 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj Qdl QiS Qps Qb8 Qjb QaR Qcx Qne QaP Ql6 QnQ Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QcH Qak Qav QhL QcB Qe8 QgZ Qcg Qb4 Qao Qml Qab QaI Qdy QgV Qax QaY Qdk Qfb QeZ QaT9 QaUl QfY QcG Qbs QaO QaF Qac QgO Qai QbN Qhi Qag.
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
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc QFB QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qaci.
Import QFz QaV1 Qap8 QyH QaLF QPy Q07 Q2a QaU6 QaPn Qael QaEN QaV2 Qvz QDy Qwz Qyj QHt.
Import QbB QgT Qa2w Qb6v QxJ Qv3 QaN QnQ Qax.
Open Scope N_scope.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QKP Qae.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F) C b:mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
returns_paid C QG.entry_call start tx_iteration b ->reached_budget QG.entry_call start tx_loop(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start tx_iteration u ->has_heap u).
{ intros u Ru;destruct(iteration_arenas start u 0 Ms Base U P (N.le_0_l _) Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists (w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(enters_loop tx_guard s)eqn:En.
2:{ change tx_loop with (While tx_guard tx_iteration) in Work;rewrite source_work_unfold in Work;cbn [work_layer] in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as <-;lia. }
assert(Entry:has_heap s /\ room s<=251658241).
{ unfold enters_loop in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start tx_iteration (dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(iteration_arenas start (dec_clock s) 0 Ms Base U P (N.le_0_l _) Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(room_at s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard tx_iteration (fun st j=>j=1+heap_rank st) b Price) with (n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k) as (X & _);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start (dec_clock st) u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(statement_steps (While tx_guard tx_iteration))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:covered_paid C tx_iteration b ->phase_ok Transactions (arena_price C b).
Proof.
intros Price;refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts Price))).
intros input ctxt s0 k (D & Facts & Row).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
exact(arena_priced_loop (set_clock k s0) C b M B U P Row).
Qed.
End QbTH.

Module Qc48.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Import Qblm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QPx Qa1f QaT8 QaYF Qa1h QbcQ Qbll QYe QY8 QaM.
Import Qv3 QKP QaK1 QaRd QQX QUj Q4N Qwz QDy QarX QaSi Qa6u Qao Qb4 QdG.
Import Qaqr QaXi QaIk QbgJ Qbxk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbN1 Qb6S.

Import QbZE Qcgb QbZF QauY.
Import Qb6T QbA5 QxJ Qa2y QazH Q44.

Import Qcgc Qcge Qcgf QOX.
Import QdJg Qcgg QaDA.
Import QbN2 QaLI QbA6 Qb6U Qajp Qany Qaww QbTH.
Theorem tx_frame_seed:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) /\
returns_paid tx_rate QG.entry_call start (function_body guestFn_set_delegation) QbA6.low_flat).
Proof.
intros A C;refine(covered_map _ _ _ (covered_both _ _ (joint_frames_hold A C)(delegation_low_lean(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k (R & D);split.
- intros sys Root;refine(raise_tx _ _ _ _ _ (R sys Root));vm_compute;reflexivity.
- refine(raise_tx _ _ _ _ _ D);vm_compute;reflexivity.
Qed.

Definition sign_tx:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",merge_heap_price)::signed_list).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QbA6.low_flat)]).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over sign_tx) pre_seed chain_names with Some l=>l|None=>[] end.
Lemma pre_rows_are:row_table [] (full_over sign_tx) pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Definition pre_plain:=deep_quote del_mark del_paid_price (marked_quote tx_loops (full_over sign_tx)) (full_over sign_tx) (rate_of pre_rows) 400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:N:=Eval vm_compute in match row_price [] (full_over sign_tx) [] short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:has_value(row_price [] (full_over sign_tx) [] short_exit) exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(statement_steps merge_incorporation_call+(merge_base+0)+exit_fee).
Definition small_entry:N:=Eval vm_compute in 1+(statement_steps builder_incorporation_call+(fixed_builder+0)+small_exit).
Definition both_bytes:=scan_byte+merge_byte.
Definition small_quote:=surcharge small_entry pre_plain (full_over sign_tx) (rate_of pre_rows).
Definition small_flat:N:=Eval vm_compute in match small_quote tx_body with Some n=>n|None=>0 end.
Lemma small_flat_ok:has_value(small_quote tx_body) small_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque full_over message_list message_rows row_table row_price row_quote marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price del_paid_price deep_quote.
Theorem both_local:List.Forall (given_on QG.entry_call start) message_list ->returns_paid tx_rate QG.entry_call start (function_body guestFn_set_delegation) QbA6.low_flat ->
loops_priced QG.entry_call start tx_loops ->reached_budget QG.entry_call start (function_body guestFn_encode_receipt) receipt_price ->
(forall sys s,reached QG.entry_call start tx_body sys ->reached tx_body sys merge_program s ->Qf4.work_at s merge_program merge_heap_price) ->
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) ->
returns_paid tx_rate QG.entry_call start del_loop del_paid_price ->
forall x,reached QG.entry_call start tx_body x ->mapped x ->has_heap x ->
forall d,returns_paid tx_rate tx_body x builder_body (fixed_builder+scan_byte*d) ->
reached_budget tx_body x merge_program (merge_base+merge_byte*d) ->
paid_at tx_rate x tx_body (small_flat+both_bytes*d).
Proof.
intros G Rows Loops Receipt Merge Frames Sweep x Rx Mx Hx d Builder Cheap.
assert(Gl:List.Forall (given_on tx_body x) sign_tx).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ decl_receipt (budget_inner _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ decl_merge _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply signed_list_ok;refine(List.Forall_impl _ _ G);intros a;exact(given_inner _ _ _ _ Rx a). }
pose proof(full_over_ok tx_body x sign_tx Gl)as E.
assert(Seed:paid_env tx_rate tx_body x (rate_of pre_seed)) by exact(put_paid _ _ _ _ _ _ _ decl_frames (Frames x Rx) (put_paid _ _ _ [] _ _ _ delegation_decl (paid_inside _ _ _ _ _ _ _ Rx Rows) (nothing_paid _ _ _))).
pose proof(row_table_ok tx_rate tx_body x [] (full_over sign_tx) _ E (List.Forall_nil _) pre_seed pre_rows Seed pre_rows_are)as Paid.
assert(Marked:forall p,del_mark p=true ->returns_paid tx_rate tx_body x p del_paid_price).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Mk)as In;rewrite sweep_site in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->returns_paid tx_rate tx_body x p n).
{ exact(deep_quote_ok del_mark del_paid_price _ _ (rate_of pre_rows) 400%nat tx_rate tx_body x (marked_quote_ok tx_body x tx_loops (full_over sign_tx) E (loops_inner _ _ _ _ Rx _ Loops)) E Paid Marked). }
assert(Body:returns_paid tx_rate tx_body x (function_body guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:returns_paid tx_rate tx_body x short_exit exit_fee).
{ exact(row_price_ok tx_rate tx_body x [] (full_over sign_tx) [] short_exit exit_fee E (List.Forall_nil _) (nothing_paid _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:returns_paid tx_rate tx_body x merge_exit (small_exit+merge_byte*d)).
{ eapply paid_mono;[refine(paid_seq _ _ _ merge_incorporation_call short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _ (merge_base+merge_byte*d) 0).
+ intros ps body rt H;pose proof decl_merge as D;rewrite H in D;injection D as ->.
exact(paid_flat tx_rate tx_body x merge_program (merge_base+merge_byte*d) ltac:(vm_compute;reflexivity) Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,merge_incorporation_call;lia. }
eapply paid_mono;[refine(paid_seq _ _ _ builder_incorporation_call merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _ (fixed_builder+scan_byte*d) 0).
+ intros ps body rt H;pose proof decl_builder as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(statement_steps builder_incorporation_call+(fixed_builder+0)+small_exit)).
unfold builder_incorporation_call,both_bytes;rewrite N.mul_add_distr_r;lia. }
exact(surcharge_ok small_entry pre_plain _ _ _ _ _ _ Plain E Paid Body tx_body small_flat (some_value _ _ small_flat_ok) x (reached_root _ _) Mx Hx).
Qed.
End Transaction.

Import QbTH.
Definition both_rate:=tx_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:N:=Eval vm_compute in match row_price [] (full_over message_list) both_iteration_rows tx_iteration with Some n=>n|None=>0 end.
Definition both_transactions_price:N:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:has_value (row_price [] (full_over message_list) both_iteration_rows tx_iteration) both_iteration_flat=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall (given_on QG.entry_call start) message_list ->returns_paid both_rate QG.entry_call start tx_body small_flat ->
returns_paid both_rate QG.entry_call start tx_iteration both_iteration_flat.
Proof.
intros G P;refine(row_price_ok both_rate QG.entry_call start [] (full_over message_list) both_iteration_rows tx_iteration both_iteration_flat (full_over_ok _ _ _ G) (List.Forall_nil _) _ (some_value _ _ both_iteration_computed)).
refine(put_paid _ _ _ _ _ _ _ decl_tx P (put_paid _ _ _ [] _ (function_body guestFn_decode_transaction) _ _ _ (nothing_paid _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(rate_at decode_rate both_rate _ _ _ _ _ Ms Hs (QbN2.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Theorem both_transactions_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->phase_ok Transactions both_transactions_price.
Proof.
intros G Bl;
assert(D:deletions_bounded) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).
rewrite <-both_price_is;apply arena_loop_covered.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ (covered_lists G Bl)(covered_both _ _ covered_row_counts(covered_both _ _ covered_receipt(covered_both _ _ (transaction_merge_work covered_facts covered_histories)(covered_both _ _ (transaction_builder_delta covered_facts covered_histories)(covered_both _ _ (covered_both _ _ (transaction_merge_delta covered_facts covered_histories) D)(covered_both _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k (Facts & (L & _) & Counts & Receipt & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(exchange_more tx_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta;refine(both_local _ M L Rows (tx_loops_ok _ M Counts Dels L) Receipt Merge Frames Sweep x Rx Mx Hx d (Bld x Rx d _) _).
- intros z Rz;exact(Delta(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.

Print both_iteration_flat.
End Qc48.

Module QcHV.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaB Qat QaM QaG QaC QZ Qad Qp4 Qaf QaN Qb9 QcE QcS.
Import QY Qdt QaD QfW Qdw Qrb Qbx Qbw QaJ QFh QaA Qaj.
Import Qdl QiS Qps Qb8 Qjb QaR Qcx Qne Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay Qbc Qiu Qkt QhL QcB Qe8 QgZ.
Import Qcg Qml Qab QaI QgV QaY QeZ QaT9 QaUl.
Import QfY QcG Qac QgO QbN Qhi Qag Qaa Qav Qfb Qdk Qai QaP.
Import QdE QCc QMi QzC QwW Qid QYd QVP Q0r QOX.
Import QR8 Q1t QXX QVW Q8L Qael Qaci.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoo QlN QMu Qaah QaO QaF QN0 QN QT QQ QJ Qak Qhg.
Import QNZ QE4 QzI QadC QaaQ Q9r Qb4 QHV QuY Q7s QaaR QQ3.
Import QvK Qob Q8s QuX Q9G QC7 QwY Qbs QbM QaS QHW.
Import Q7r Q92 Qaai Qbf QSD QGP Qxl Qly QcH Qaa7 QgF.
Import QU4 QWK Qacp QeS QDA Q8M QbD QA7 QrV Q9s Qao.
Import Qph QB9 Qr4 QIj QBu QrX Qsc QFB QDy Qvz QaLE Qac7.
Import QyH QdG.
Import string.
Import QPy Q07 Qhm Q2s QbV Qyj QJy QHt QZw Q0g QyT Q2a.
Import Q5g QbI5 QbEC QPx QFA Qap8 Qwz QaEN.

Import QJY QlF QaT Qae Qdy Qax QxJ Qv3 Qa2w QKP QaLF QL2 Q76 Qbln QcfO.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa3I QbeP.
Local Opaque QbeP.receipt_extra counted_quote guest_lookup.
Import Qae Qax QbeI QbeJ Qaqr QxJ Qa3I QbgJ QaXi QQX QUj QbJn.
Theorem system_room {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start system_program u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:guest_arenas u).
{ refine(paired_source_arena system_mark start u system_program 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(room_at u h Ph High);change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia.
Qed.
Theorem requests_room {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start requests_body u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:guest_arenas u).
{ refine(paired_source_arena requests_mark start u requests_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(room_at u h Ph High);change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia.
Qed.
Theorem requests_rated_small C s c t:covered_paid C (function_body guestFn_process_unchecked_system_transaction) s ->checked_rate s=Some c ->tail_rate c=Some t ->
phase_ok Requests (200+QbeP.receipt_extra+t+C*251658241).
Proof.
intros S Qc Qt;refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(covered_both _ _ QaLF.covered_table S))).
intros input ctxt s0 k ((D & Facts) & (Env & Sys)).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(paid_budget _ _ _ _ _ (QbJn.requests_paid C _ _ Env c t (checked_paid C _ _ Env s c Sys Qc) Qt) u r z j At Mu (requests_heap _ u M B U P At) E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ C (requests_room _ u M B U P At));lia.
Qed.
Definition requests_price:N:=Eval vm_compute in 200+QbeP.receipt_extra+QbeJ.requests_tail+heap_rate*251658241.
Lemma requests_price_is:200+QbeP.receipt_extra+QbeJ.requests_tail+heap_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->system_builder_paid ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small heap_rate system_flat QbeJ.requests_checked QbeJ.requests_tail (system_paid G Bl M B) (some_value _ _ (proj1 QbeJ.requests_computed)) (some_value _ _ (proj2 QbeJ.requests_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+heap_rate*251658241.
Lemma small_system_eq:system_flat+heap_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->system_builder_paid ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k ((D & Facts) & Sys).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(paid_budget _ _ _ _ _ Sys u r z j At Mu (system_heap _ u M B U P At) E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ heap_rate (system_room _ u M B U P At));lia.
Qed.
End QcHV.

Module Qbxm.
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
Import QT QN QJ QEV Qb4 QaO QaF Qag Qga Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import QaiK QnA QUc QaY QWx QbB QaP Qah.
Import QGE QSw Qa0 Qbm QkP.
Import Qbu QaV QKl Qail Q9j Qb7 Qa5 QeC QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import Qab Qbc Qcj QaP QcV Qb4 Qqu QlZ QbZ QtO QEO QmF QdW Qay.
Import QkP QH7 QQt QHa.
Import QhZ QMj QbI Qas QdH QeC Qjp Qbx Qat Q0f Qcy QaA QaY.
Import QF3 Qml QcC Qa5 QaL QcI Qao.
Import QG QT QN QJ QQ QbA Qbh Qaf QU Qai QbN QjK QiQ QSo QY QaG Qf0 Qih Qfb QG2 Qgc Qdg QSN QbY.
Import Qh2 Qe9 Qcr QcF Qib Qae QZ Qad QS2 Qaa Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT2 QmD QzO QoP Qh1 Qc7 QeA.
Import QabB QZH Qyr QTW.
Import finite_map alist.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qsp QlZ Qp3 QQ Qai Qaf QcC QJ QtA QeF QN Qar QG Qdi Qi8 Qad Qau.
Import HostMemory.
Import Qrj QLg.
Import Qku QaD QaX Qam QaG QXc Qph QeC Qbu Qjp QaY Qac Qi4.
Import Qae.
Import Qtr QhZ.
Import QTj QKG.
Import QzH.
Import Qaf.
Import QaA QkI QY Qub QaL QQ QcZ Qbh Qab Q7h QJ Que Qtg Qeu Qa5 QN QG Qo3 Qkp Qao QvU Q7P.
Import Qs0 Qby Qaz.
Import Q3h QGZ QOQ Qmn Qo1 Qj7 Qlq QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh Qaa QcL.
Import Q74 QQ2 QPe Qdn QbF.
Import QuK Qkv QDj QbJ QaP Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qfm.
Import QBV QAq Qxw.
Import QkB QkL QbW Qky QvI Qiq QpN QoI.
Import QQR.
Import Q8l QKl QZH QnA QRz QNy QOw QabB QasA QaAd Qaf6.
Import QJD.
Import QwW Qid QHh QagV Qasf QakC QaQ QaR Qa2 Qbe QaJ Qar QaH Qaym.
Import QIp.
Import QR8 Qapg Qa5b.
Import QavR QvP Qamk QawY Qsu Qpp QqW Qa5c QavN Q8L.
Import QhQ Qmd Qai QdE QbY QbA.
Import QXX Qaci Qa7P QbqF QbnY QbiD.
Import Basic Ast HostMemory.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Import QaFi.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.
Import Qhg Qvi Qfn Qly.
Import QJY QPX QyH.
Import QKW QvQ QrA.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC Qd0 QY.
Import QwW QSD QDA QC7 QB9 QA7.
Import Q4O Qf4.
Import QPx QeU QdS QaN Qgh QJ Qaa Qjt QaF QbV Qax QaM QiU QbB QbP Qhn QW4 Q2s Qae Qat Qiv QY8 QadQ.
Import Qah QxJ Qsx Qcg QcB Qcx QbR Qay QgV.
Import Classical.
Import Q1u QL6 QgF QU4 Qy8 QDl QzC QakC QaHM Qasf QaMX QaL QcE QaD QaC QaK3 Qid QHh QRX QagV Qamk QSm Qv3.
Import Qab Qa2x QaMe.
Import QaV3 Qa5e QbY QbA QaYG.
Import QBu QrX Qsc Qwz QDy QVP QaCv Qvz QFz Q44.

Import Qac QVW Qao Qaf QbeM.
Import QbZi QazH Qblo QbiF Qa2y QaV3 Q44 QaPn QaFi QbnY QbqF Qa7P QbiD QOX QXX Qsc QrX QFz Qvz.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
 
Import QbI8 Qcf8 QaMe.
Import Qcf9 QbiI Qaod Qanz Qaic.
Definition system_tail:N:=tail_joint economical_price.
Definition system_builder_literal:N:=Eval vm_compute in builder_paid_price system_tail.
Lemma system_builder_literal_eq:builder_paid_price system_tail=system_builder_literal.
Proof. vm_cast_no_check(eq_refl system_builder_literal). Qed.
Lemma paid_more {F}(C:N)(s:state 64 F)p b c:b<=c ->paid_at C s p b ->paid_at C s p c.
Proof. intros L H r t w Run N W;destruct(H r t w Run N W)as(A & B);split;[lia|exact B]. Qed.
Theorem system_builder_rate:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
returns_paid witness_rate sys_body sys(function_body guestFn_update_builder_from_tx)system_builder_literal).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ joint_system_tables economical_rate))).
intros input ctxt s0 k(Facts & Tables & Rate)sys Root s At Ms Hs.
change(reached sys_body sys builder_program s)in At;change(paid_at witness_rate s builder_program system_builder_literal).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(system_builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-system_builder_literal_eq;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
refine(tail_joint_paid witness_rate z economical_price Mz Hz (Outer z Az) _).
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Az)Rate).
Qed.
Print system_builder_literal.
End Qbxm.

Module QcHW.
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
Import Qrj QLg Qkp Qoh.
Import Qku Qa2 QaD Qar QaX Qam QY QaG QXc Qph QeC QaL Qbu Qjp QaY QbY Qaa QJ Qac Qa5 QbA Qi4.
Import QQ Qab Qao Qae QcL.
Import QaA Qtr QhZ.
Import QTj QKG.
Import QzH.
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
Import Qmd Qs0 Qby Qaz.
Import Q3h QGZ QRz QOQ Qmn Qo1 Qj7 Qlq QpN QnJ QcA Qsj QEh Qrc Qd4 QdJ Qb2 QLq Qho Qml Qde.
Import Qgo Qik Qav Qak Qsh Qrz QlW Qoh QcL.
Import QNy Q74 QQ2 QPe Qdn QbF.
Import QnA QuK QoI Qkv QDj QbJ Q9i Qbr QaV Qcd Qbb QkX Qbv Qah Qb1.
Import Qiq Qfm.
Import QanV QOw QYb Qana QC5 QBV QAq Qxw Qags Qga Qc8 QZ Qn9 QwP QQR.
Import QPo QanW Qaoo Qanv QNl Qr7 Qc4 QRe.
Import Qajn.
Import Qah9.
Import Qsg.
Import QI9.
Import QZi QdE QaP.
Import Qaa.
Import Qacg Qnb.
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
Import QG QN Qai QQ QY QaL Qb1 QbZ Qn9 QhQ Qao Qa5 Qbh QJ Qac Qi4 QbA QeF Qoh QzH QFd Qv1 QNR QFT Qadk QE0 QXj Qabk.
Import Qsj Qr7 Qav Qak Qab Qae7 QalX Q0V QOw QNl QUJ Qmd Qs0 Qfm QYb QwP QC5.
Import Qarx QPo QV5 QqC.
Import Qafy Qaia QadP QahY Qaob Q3O Qaa5 QauI QauJ QakB QIh QBs Qsg QsQ QwT Qxe QakA QoC QcC QcB QJD Qku QfU Qtg QH3 QI9 Qm9.
Import Qnb Q9o QaGs QaDz QaGt Qao2 Qaey Qabl QPw.
Import QaIg Qaup QF7 QA6 Qc8.
Import QaHC QaKa QS7 QVk QabB Qaf6 Qary QaHB QvI Qag8 Qawu QhT QaKb.
Import QaHD QaKc QatX QaIY Qaym Q1O QCc QMi Qavn QhK Qt6.
Import Qax7 QR8.
Import QMP.
Import QIr.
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
Import Q3M QOU Q4Y QLa Qaf3.
Import QZr Qnb Qai8.
Import Qv1 QPd QalK Qamo QeF.
Import QSM.
Import QzH.
Import Q1l Q7K QS7 Q8l.
Import Qbk QIG QPS QPb Qbl QoM Qd9 Qx2 QI4 QyK Qaw Qi4 QaR0 QaCT QAd QEp QaG Qyb QxH QnR QnW Qds Qcw QdH Qd7 Qlr Qfg Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbI QZ QY QaD Qac QU Qae Qab Qb6 QCj QUM QXn Qp5 QKL QU7 QaW ProtectedGlobal QcT Qav QVe Qby QVR Qfy Qbg QbH QT QJ6 Qag Qn7 QVC Qmb QXQ QWP QaL Qkp Qml Qax Qat Qao Qxi QYi QH0 QYh QVB Qo3 QwE QI8 QfU Qqx QaC QkI QBm QlU Qb7 Qck QZa QZb QF3 QhZ Qn9 Qdr QmF Q0k QQ0 QYj QUN QZ1 Qbu QXR QOd Qeu Q0J QGF QbP Qjp QaY Q2Z Q3V QTt Qbp Q2u QgS Qa9 QpH QdK QeT Qkj Qbn QaA QbF Q4W Q6u Qcy Q2v QpA Q48 Qga QS4 QbZ Qa5 Q8m Qah7 Q2O QLl Qah QfL Qbb QcC Qag5 QaKK Qla Qcd QaLp Qtr Qbh QeC QBV QDj Qet QcV Qb1 Qku QNe Qhv QazT QaE2 QaCH QaHf QauA QaJ1 QafX Qamn Qoh Q8n Qamz QGE QkP Qb4 QalS QFG QaO8 QaNn QaOd QJx Qrq QJR QNC QoI QAt QaS3 QaTR QF4 Qr7 Qta Qalb QLg QgM QNs QbS QbY QayG QaOc QaMG QaTS QaUK QbA QLE Q0O QHP QhF QaEx QaNo QtP QaN3 QazR Qc8 QNa QHG QMg QMa QeI QaQZ QaP0 Qapv QaL1 Q6V QagD QfB Qor QaRM Qan QaK QaE QaRN QaGW Qm9 QamS Q99 QMj Qi8 Q8G Qaao QJW QQt Qc4 Q0G Qsp QEO QlZ Qdz Qcz Qau Qbx QdW QaGK Qpx Qcn Qdq QjZ Qazv Qhw Qnn Qdl Qrg QeM Qfk Qhj QaX Qwy QaH Qef Qe9 Qcr Qe2 Qb2 Qkq Qaj Qfq QeB QfV QfN Qdx Qce Qea Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdi QdP Qb9 QdA QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX Qgq Qgj QfP QfI QfJ Qgs Qf9 Qfz QgH Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qgr QdN Qd3 QdC QzK Qej Qgx QaEq QaRZ QaeN Qag3 QdJ Qkf Q7V Qcj Qqu QtO QH7 QHa Q0f QIb QbQ QafK Qaes QamA QaTT Qaln Qam5 Qagm QanT Qam6 Qam7 Qwg QaCC QaFK Qgu QV6 QYG QYF QSU QaQY QaQN QaPR QaPQ QIN QBt QaMw Qdy QaPZ QiC QgZ Qba QaME QaLq QlP Qbo QaTU QaMF QEV QaO QaF QaiK QWx QbB QKl Qail.
Import QaiO QaOb Qay QJ7 QkA Qa0 QaV QbJ QnA QuK Qkv QSw Qbr QcI Q9j QvU Qzj QaIK QTT QahI QUb QUc QCb QaBE Qmd.
Import QrX Qsc Qvz QFz QOX QLW QHD QTS QaWW QaYd QCc QMi Qavn Qaup Qfb Qdk QdE Qax7 QVk QgV Qai QaP.
Import QaXf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QPx Qa1f QaT8 QaYF Qa1h QbcQ Qbll Qaqr QYe QY8 QaM.
Import Qv3 QKP QaK1 QaRd QQX QUj Q4N Qwz QDy QarX QaSi Qa6u Qao Qb4 QdG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaXi Qdy Qax Qfb Qay.
 

Import QaUa QcHV QbeI QbeJ Qa3I Q44 QazH QbI8 Qa2y Qa2w QbeP Qbxm Qaic QaLI.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) system_program sys ->returns_paid lean_rate system_program sys builder_body Qbxm.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(covered_map _ _ _ Qbxm.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(rate_at witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",Qbxm.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over system_list) system_seed [strlit "incorporate_tx_into_block"] with Some l=>l|None=>[] end.
Definition system_flat:N:=Eval vm_compute in match row_price [] (full_over system_list) system_rows system_program with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table [] (full_over system_list) system_seed [strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check (eq_refl (Some system_rows)). Qed.
Lemma system_computed:has_value (row_price [] (full_over system_list) system_rows system_program) system_flat=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context (start:state 64 HostMemory.HostMemory).
Local Opaque full_over message_list low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall (given_on QG.entry_call start) message_list ->paid_env lean_rate QG.entry_call start (rate_of low_rows) ->
(forall sys,reached QG.entry_call start system_program sys ->reached_budget system_program sys merge_program merge_heap_price) ->
(forall sys,reached QG.entry_call start system_program sys ->returns_paid lean_rate system_program sys builder_body Qbxm.system_builder_literal) ->
returns_paid lean_rate QG.entry_call start system_program system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall (given_on system_program x) system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ decl_merge (Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(given_inner _ _ _ _ Rx a). }
pose proof(full_over_ok system_program x system_list Gl)as E.
assert(Seed:paid_env lean_rate system_program x (rate_of system_seed)) by exact(put_paid _ _ _ _ _ _ _ decl_builder (Builder x Rx) (env_inner _ _ _ _ Rx _ _ Rows)).
pose proof(row_table_ok lean_rate system_program x [] (full_over system_list) _ E (List.Forall_nil _) system_seed system_rows Seed system_rows_are)as Paid.
exact(row_price_ok lean_rate system_program x [] (full_over system_list) system_rows system_program system_flat E (List.Forall_nil _) Paid (some_value _ _ system_computed) x (reached_root _ _) Mx Hx).
Qed.
End System.
Theorem system_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->precise_builder ->covered_paid lean_rate system_program system_flat.
Proof.
intros G Bl M B;refine(covered_map _ _ _(covered_both _ _ (low_lists G Bl)(covered_both _ _ M B))).
intros input ctxt s0 k ((L & Rows) & Mg & Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.

Definition checked_small:N:=Eval vm_compute in value_of (checked_rate system_flat).
Definition tail_small:N:=Eval vm_compute in value_of (tail_rate checked_small).
Lemma small_computed:has_value (checked_rate system_flat) checked_small=true /\has_value (tail_rate checked_small) tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QbeP.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QbeP.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small (system_paid G Bl M B) (some_value _ _ (proj1 small_computed)) (some_value _ _ (proj2 small_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->system_merge_priced ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k ((D & Facts) & Sys).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(paid_budget _ _ _ _ _ Sys u r z j At Mu (system_heap _ u M B U P At) E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate (system_room _ u M B U P At));lia.
Qed.
End QcHW.

Module Qc49.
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
Import QasH Qbp QaA QT Q0v QU QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import QaAJ Qbtl QbnI QaQL QaPM QaQG Qatr Qfk Qys Qai QG Qaf QbF Qak Qau QarF QY QZ Qaj Qfw QLP Qtv QaI Qfx.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import QbwJ QaBc Qa8k Qgu Qhc QaZ Qd0 QaL Q5J QcR.
Import Qaa.
Import QUr.
Import QbnJ QbnK.
Import QcfR QPp QJ.
Import Qcq3 Qa9 Qls QdR Qbp Qdb.
Import QbZj QWX Qbxi.
Import Qf4 QcG QaF QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=statement_steps loop+(statement_steps loop+price)*5719505.
Lemma wd_loop_price {F} root (start s:state 64 F) price n:
mapped start ->reached_budget root start body price ->
reached root start loop s ->has_word s(strlit "nwd")(n2w n) ->has_word s(strlit "i")(n2w 0) ->
n<=5719505 ->work_at s loop (wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x /\has_word x(strlit "nwd")(n2w n) /\exists j,has_word x(strlit "i")(n2w j) /\j<=n /\n-j<=d).
assert(Base:I s 5719505)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=5719505)in Cap;lia]]]).
intros r t k Run Good W.
refine(ranked_fine_work statement_steps withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site & Nw & j & Iw & Bound & Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(payload_guard_bound x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here (path_mapped _ _ _ _ M Here) Body Ok)|].
destruct flag0 as[z|].
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End Qc49.

Module QbZG.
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
Import Parameters.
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
Import QoF.
Import asm.
Import list.
Import alist.
Import Qcb Qhe.
Import ffi.


Import QFN.
Import QfL.
Import QCf.

Import QgA.

Import QLP.
Import QUz.
Import QcR.
Import QVH.
Import QVq.
Import Qn3.
Import QPj.
Import QWn.
Import QSe Qd4.
Import QIb QWo.
Import Qpv QVZ.
Import QUX.
Import QMI.

Import QWS.


Import QK3 QVr QRJ QRC QVT QHg.
Import QXe QWR Qhe Qfm QXG.
Import QS3 QdY QtO Qqu Qb4 Qao Qcj Qab QaP QaY QdW Qdr Qdu Qcw Qnz Qac QMb Qbx Qcz Qbc QcV QdN Qc4.
Import Qku QfU Qbe Qlg Qho QaG.
Import Qsm QT Qah QU QbZ Qap QlZ QQ Qaf QcC QJ QN Qdi Qi8 Qau.
Import Qfk Qys Qar Qam Qcq QbW QbI QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx QeF Qm9 QaX Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QcA QmJ QbT Qbd QhY Qae Qlf Qrj QtA Qsx QaN Qcx QxD Qp3 Qsp QXH QXV QjM Qbr.
Import HostMemory.
Import QLK QWG QMo.

Import QdH QoF Qds QK3.
Import QXz QUr QWX Qgo Qd1 Qh3 Qbi.


Import QRh Qapg.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).


Import QaF1 Qcq4 QbZj Qa9 Qls QdR Qdb Qgo QaBc.
Import Qc4g QcHt QaRh QbTx Qf4 Q4O QaF.
Import Qc49.
Definition withdrawal_cost:=1+(3706+((1+operand_steps (panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps (panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps (panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start wb s ->
has_word s(strlit "pl")pl ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
reached_budget wb s (function_body guestFn_create_ether) wd_credit_price ->
reached_budget wb s (function_body guestFn_incorporate_tx_into_block) wd_inc_price ->
work_at s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter & EndWork & FreshWork).
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).

rewrite wb_shape;unfold withdrawal_cost;apply seq_work_after.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(fresh_passive_withdrawal_state start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).

destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(reached_decl_work _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
eapply(reached_decl_work _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(reached_decl_work _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as <-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in * end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Lp:reached wb s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(seq_work_after _ _ b _ _ (wd_loop_price wb s b wd_iter_rate (w2n n) Ms Iter Lp Nw ltac:(unfold b;apply bind_same) Nlim) _ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QbZG.

Module QcHX.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qph Qao QIj QHt QuY QrV Qr4 QaP QdE QCc QMi QzC QwW Qid.
Import QBu QrX Qsc Qwz QFB QDy QYd QVP Q0r QOX QR8 Q1t QXX QVW.
Import Q8L Qael Qaci.
Open Scope N_scope.
Import QhQ Qmd Qai QdE QbY QbA.
Import QaFi.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPp QaPq QaMf QaPr QavN Qapg QaF1 QaV Qay Qck QbX Qbr QHh QagV QatL Qaf QbY QbA.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRf QaRg Qw4 QarX Qac QGs QbI Qf4 QQ.
Import QaTm QaSl QaRh QaSm QaOw QaMc Qaqq QRh QbZ Qgo Qab Qa9 Qqu QaBc Qbb Qan.
Import QbZG.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Import Qc4e QcHr QcHs Qcrc QbTx QbZG.
Theorem withdrawal_phase:phase_ok Withdrawals QbZG.withdrawal_cost.
Proof.
change(covered_budget wb withdrawal_cost).
refine(covered_map _ _ _ (covered_both _ _
(covered_both _ _ (covered_both _ _ covered_setup covered_facts)(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))
(covered_both _ _ (covered_both _ _ (withdrawal_counts covered_facts covered_histories)(withdrawal_account_count covered_facts covered_histories))
(covered_both _ _ (withdrawal_create_price covered_facts covered_histories)(withdrawal_merge_price covered_facts covered_histories))))).
intros input ctxt s0 k (((D & Un) & Facts & Meter & Runs & _) & (Counts & Accounts) & Price & Merge) sys r t j Root Ms.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+2) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
assert(Seeds:payment_seeds(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts (N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0 (N.le_0_l _) U1 P1)as(Txs & _).
pose proof(more_reached 2 _ _ _ _ Root)as R.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.

destruct(wd_shifted input ctxt s0 (k+2) (0+1) _ D U1 P1 Seeds Txs R (N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold start_facts in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites0))as(U0 & P0).
destruct(Counts sys Root)as(Out & Inn).
pose proof(wd_inc_work wb sys (Accounts sys Root) Out Inn (Merge sys Root))as Inc.
assert(Budget:reached_budget wb sys (function_body guestFn_incorporate_tx_into_block) wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj (conj At (merge_arenas (set_clock k s0) x 0 M0 B U0 P0
(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _))) H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl
(prior_withdrawal_catalog_frame (more_clock 2 sys) sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root) Budget r t j).
Qed.
End Facts.

Eval vm_compute in QbZG.withdrawal_cost.
End QcHX.

Module Qc5a.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QblA QMu QoZ Qwz QBu Qbm9 QbMo QbI9 QbJb QbTs QbTw QbJa QbTy QbgJ QbNX QbEH QbN0 Qajp Qaqr QQX Qbf QJ QrX Qsc Qvz QFz.
Open Scope N_scope.

Import QNZ QbZr QbZt QbZu Qbt5 QbcT QbZv QbEN QbqI.
Import QbZz Qamg QbJn QbeJ QbeI Qa3I QbNS.
Import Qb6J Qaoc.
Import Qcf5 Qaos.

Import Qc4J Qc48.
Import QcHW QbZG QcHX.
Definition both_phases:=replaced account_phases Transactions both_transactions_price.
Lemma both_phases_ok:phases_ok both_phases.
Proof. exact(replace_phase _ _ _ account_phases_ok (both_transactions_phase (destroy_everywhere all_launches outside_done) sharp_blob_price)). Qed.
Definition union_phases:=replaced (replaced (replaced both_phases
SystemCall small_system) Requests QcHW.requests_price) Withdrawals QbZG.withdrawal_cost.
Lemma union_phases_ok:phases_ok union_phases.
Proof.
refine(replace_phase _ _ _ _ (QcHX.withdrawal_phase covered_facts covered_histories)).
refine(replace_phase _ _ _ _ (QcHW.requests_phase (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_delivered precise_builder_ok)).
exact(replace_phase _ _ _ both_phases_ok (small_system_phase (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_delivered precise_builder_ok)).
Qed.
Definition union_quote:=Qbm9.clock_quote(charged_ticks(work_total union_phases)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(with_budget baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;exact(adjusted_certificate _ union_phases_ok). Qed.
Print lowered_bound.

Import List.
Import ListNotations.
Open Scope N_scope.
Definition named_prices (p:prices):=List.map(fun ph:phase=>(ph,p ph)) [Oversized;Main;Merkle;Attempt;Init;Header;Block;Transactions;PayloadTrie;SystemCall;Withdrawals;Requests;AccessList;AccessCheck;StateRoot].
Eval vm_compute in named_prices union_phases.

Eval vm_compute in (work_total union_phases,both_iteration_flat,small_flat,small_entry,Qb6S.joint_frames_total,system_flat).
End Qc5a.

Module QbEO.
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
Import QkS QFq QuS QFA.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.
Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.
Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.
Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.

Import QZI.
Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.
Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.
Import Ql2.
Import QYI Qajs QakD QCW.
Import QvD.
Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.
Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.
Import QaeH Qei.
Import list.
Import QadF.
Open Scope N_scope.

Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.
Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.
Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.
Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.
Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.

Import Qa6p QGn QMl Qf3 Qfx.
Import Qa7N QjD.
Import Qa9u Qbbg.
Import Qbw9 Qcg QbR Qcx Qay Qgh QgV QT.

Import QbAF QaOv QbEx QGG Qah QJ Qa6o.

Import QL2 Q5g QacG QaKf Qawy QaPo Q76 QaRe QaSj Qa1i Qa6x QbcR Qa6y.
Import QakC Qxp QtW QcG QaF QaO QgT.

Import QtV Qb9 Qe4 QawY QbiE QbeL QaYH.
Import Qbn2 QaC4 Qre QHw.
Import QbJj QaZ0 QaYD QkO Qe7 Qb0 Qd1 Qht QfW Qba Qdt QakC Qcw Qdf Qg5.
Local Opaque evaluate guest_table.
Local Opaque source_work.
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Definition sourceBase:N:=2701131776.
 
Lemma cell_place (a w:word 64) c k:w2n a+(k+1)*c<=18446744073709551616 ->w2n w<=k ->0<c ->c<=4096 ->w2n (a+w*n2w c)%w=w2n a+w2n w*c.
Proof.
intros B L Z C.
assert(M:w2n w*c<=k*c) by (apply N.mul_le_mono_r;exact L).
assert(E:w2n (w*n2w c)%w=w2n w*c).
{ unfold word_mul;rewrite w2n_n2w,(w2n_n2w c);change(dimword 64)with 18446744073709551616;rewrite(N.mod_small c)by lia;apply N.mod_small;pose proof(w2n_lt a);lia. }
unfold word_add;rewrite w2n_n2w,E;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma routed_value {F}(s:state 64 F)tab ks ns ord size stride cap pos next owns (o:word 64):
ready_routed_table s tab ks ns ord size stride cap pos next ->w2n next<=cap ->allocated_terminals s ns(n2w size*n2w 8)%w next owns ->w2n o<w2n pos ->
exists i v,memory s(order_slot ord o)=panSem.Word i /\w2n i<=cap /\memory s(node_field_word ns i(n2w 8))=panSem.Word v /\(w2n v<=cap \/owns v).
Proof.
intros(_ & root & live & tag & (Index & _) & Bound) Nx Rows Lt.
destruct Index as(_ & _ & _ & _ & _ & _ & _ & (Tree & _ & Le & _) & Order).
destruct(Order o Lt)as(i & Oi & Li);exists i.
destruct(memory s(node_field_word ns i(n2w 8)))as[v]eqn:Vi;exists v.
split;[exact Oi|split;[exact(Le i Li)|split;[reflexivity|]]].
pose proof(Tree i Li)as((Tag & _) & _ & Kids).
destruct(classic(tag i=(n2w size*n2w 8)%w))as[Leaf|Inner].
- right;apply(Rows i v(Bound i Li));[rewrite <-Leaf;exact Tag|exact Vi].
- left;destruct(Kids Inner)as(l & h & (Fl & _) & _ & Ll & _).
assert(l=v)as <- by(unfold node_link in Fl;rewrite Vi in Fl;injection Fl as Fl;exact(eq_sym Fl));exact(Le l Ll).
Qed.
Lemma same_slot {F}(s:state 64 F)tab off a b:leaf_table_slot s tab off a ->leaf_table_slot s tab off b ->a=b.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as B;exact B. Qed.
 
Lemma account_names {F}(s:state 64 F)hp acc owns vals parts records:mapped s ->
accounts_state s hp acc owns vals ->builder_index s hp acc 20 24 parts(fun _ ad=>records ad) ->
exists ns ord cap pos,leaf_table_slot s acc 24 pos /\leaf_table_slot s acc 40 ns /\leaf_table_slot s acc 48 ord /\w2n pos<=cap /\cap<100000000 /\
w2n acc+88<=w2n ns /\w2n ns+(cap+1)*32<=w2n ord /\w2n ord+(cap+1)*8<=w2n hp /\
directory_table_piece s hp acc 20 24 parts ns((cap+1)*32) /\directory_table_piece s hp acc 20 24 parts ord((cap+1)*8) /\
forall o,w2n o<w2n pos ->exists i v,memory s(order_slot ord o)=panSem.Word i /\w2n i<=cap /\memory s(node_field_word ns i(n2w 8))=panSem.Word v /\(w2n v<100000000 \/(vals v /\records v)).
Proof.
intros M Accs Index.
destruct(index_layout s hp acc parts _ Index)as(ks & ns & ord & pos & cap & Lay & End & Min & Cap & Sep).
pose proof(layout_capacity_bound _ _ _ _ _ _ _ _ _ M Lay)as(Small & _).
assert(Small2:cap<100000000)by(refine(N.le_lt_trans _ _ _ Small _);vm_compute;reflexivity);clear Small.
pose proof Lay as((TN & NO & _) & _ & _ & Ps & _ & _ & _ & _ & Sn & Sp & So).
exists ns,ord,cap,pos.
assert(Piece:forall b n,table_segment acc ks ns ord cap 24 b n ->directory_table_piece s hp acc 20 24 parts b n).
{ intros b n Seg;exists ks,ns,ord,pos,cap;exact(conj Lay(conj End(conj Min(conj Cap(conj Sep Seg))))). }
split;[exact Sp|split;[exact Sn|split;[exact So|split;[exact Ps|split;[exact Small2|split;[exact TN|split;[exact NO|split;[exact End|]]]]]]]].
split;[apply Piece;right;right;left;split;reflexivity|split;[apply Piece;right;right;right;split;reflexivity|]].
intros o Lt.
assert(Get:forall owns' vals',owned_heap_table s hp acc 20 24 owns' ->owned_terminal_table s acc(n2w 20*n2w 8)%w vals' ->
exists i v,memory s(order_slot ord o)=panSem.Word i /\w2n i<=cap /\memory s(node_field_word ns i(n2w 8))=panSem.Word v /\(w2n v<100000000 \/vals' v)).
{ intros owns' vals'(ks' & ns' & ord' & half & pos' & next & _ & Ready & Nx & _ & _ & _ & _ & _ & End')(nodes & nx & S40 & S64 & Rows).
pose proof Ready as((Lay' & Head) & _).
pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & Sn' & Sp' & So').
pose proof(Head 64 next ltac:(auto))as Hn.
pose proof(same_slot s acc 40 _ _ Sn' S40)as E1;pose proof(same_slot s acc 64 _ _ Hn S64)as E2;subst nodes nx.
pose proof(same_slot s acc 40 _ _ Sn' Sn)as E3;pose proof(same_slot s acc 48 _ _ So' So)as E4;pose proof(same_slot s acc 24 _ _ Sp' Sp)as E5;subst ns' ord' pos'.
pose proof(layout_capacity_bound _ _ _ _ _ _ _ _ _ M Lay')as(Small & _).
assert(Small3:2*half<100000000)by(refine(N.le_lt_trans _ _ _ Small _);vm_compute;reflexivity);clear Small.
assert(Same:2*half=cap).
{ pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Q;rewrite Cap in Q.
assert(W:w2n(n2w cap:word 64)=w2n(n2w(2*half):word 64))by(exact(f_equal(fun x=>match x with panSem.Word a=>w2n a end)Q)).
rewrite !w2n_n2w in W;change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;lia. }
destruct(routed_value s acc ks' ns ord 20 24(2*half)pos next vals' o Ready(proj2 Nx)Rows Lt)as(i & v & Oi & Ii & Vi & Alt).
exists i,v;split;[exact Oi|split;[lia|split;[exact Vi|]]];destruct Alt as[A|A];[left;lia|right;exact A]. }
destruct Accs as[Empty|(H1 & T1)].
{ destruct Empty as(ks' & ns' & ord' & half & Lay' & _);pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Sp' & _).
pose proof(same_slot s acc 24 _ _ Sp' Sp)as E;subst pos;change(w2n o<0)in Lt;lia. }
destruct Index as[Empty|(H2 & T2)].
{ destruct Empty as(ks' & ns' & ord' & half & Lay' & _);pose proof Lay' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Sp' & _).
pose proof(same_slot s acc 24 _ _ Sp' Sp)as E;subst pos;change(w2n o<0)in Lt;lia. }
destruct(Get _ _ H1 T1)as(i & v & Oi & Ii & Vi & A1);destruct(Get _ _ H2 T2)as(i2 & v2 & Oi2 & _ & Vi2 & A2).
rewrite Oi in Oi2;injection Oi2 as <-;rewrite Vi in Vi2;injection Vi2 as <-.
exists i,v;split;[exact Oi|split;[exact Ii|split;[exact Vi|]]].
destruct A1 as[A1|A1];[left;exact A1|destruct A2 as[A2|A2];[left;exact A2|right;split;[exact A1|exact(A2 s ltac:(intros b n a _ _;reflexivity))]]].
Qed.
 
Definition record_tables {F}(z:state 64 F)hp (ad:word 64):Prop:=exists r q,
gas_cell z ad 0=panSem.Word(Qar.table_address r) /\gas_cell z ad 8=panSem.Word(Qar.table_address q) /\
truncate_row z hp r /\table_bytes r=32 /\truncate_row z hp q /\table_bytes q=32.
Definition named_records {F}(z:state 64 F)hp (tab:word 64):Prop:=exists ns ord pos,
leaf_table_slot z tab 24 pos /\leaf_table_slot z tab 40 ns /\leaf_table_slot z tab 48 ord /\
forall o,w2n o<w2n pos ->exists i v,memory z(order_slot ord o)=panSem.Word i /\memory z(node_field_word ns i(n2w 8))=panSem.Word v /\(w2n v<100000000 \/record_tables z hp v).
Section Exit.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Lemma encoded_record z ad r:encoding s1 hp R out records zones z ->rows ad r ->records ad ->record_tables z hp ad.
Proof.
intros E Hr Rec.
pose proof(proj1(proj1(proj1(proj1 Rd)))ad r Hr)as(Cell & _ & (B32 & Row & _ & _) & _).
pose proof(proj2(proj2 Rd))as Reads.
destruct(read_total _ _ _ _ _ Reads ad r Hr)as(q & Hq).
pose proof(read_ready _ _ _ _ _ Reads ad q Hq)as(Q32 & Rq & _ & _).
pose proof(proj1(read_named _ _ _ _ _ Reads ad q Hq))as Cq.
assert(Keep:forall r0,truncate_row s1 hp r0 ->(forall c k,instance_segments r0 c k ->away s1 R out records zones c k) ->truncate_row z hp r0).
{ intros r0 Row0 Aw;refine(truncate_row_segments s1 z hp r0 Row0(encoding_domain s1 hp R out records zones M1 z E)(proj1(proj2 E))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones z c k a E(Aw c k Seg)(row_segments_below s1 hp r0 c k Row0 Seg)C). }
assert(Fit:forall off,off+8<=40 ->gas_cell z ad off=gas_cell s1 ad off).
{ intros off Off.
assert(P:directory_read_piece s1 hp acc parts records zones ad 40)by(right;left;split;[exact Rec|reflexivity]).
refine(kept_cell s1 hp R out records zones z ad 40 off E(piece_away X Y s1 hp acc rows R out Q parts records zones Rd Wc ad 40 P)_ Off).
pose proof(proj1 Wc)as(_ & _ & _ & Bd & _ & Al);destruct(catalog_records _ _ _ _ _ Al ad Rec)as(b & n & Pb & L1 & L2);destruct(Bd b n Pb)as(_ & _ & B3);lia. }
exists r,q;rewrite(Fit 0)by lia;rewrite(Fit 8)by lia.
split;[unfold gas_cell;change(memory s1(ad+n2w 0)%w=panSem.Word(Qar.table_address r));rewrite(proj1 WORD_ADD_0);exact Cell|split;[exact Cq|]].
split;[exact(Keep r Row(fun c k=>row_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc ad r c k Hr))|split;[exact B32|]].
split;[exact(Keep q Rq(fun c k=>read_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc ad q c k Hq))|exact Q32].
Qed.
Theorem encoded_names z:encoding s1 hp R out records zones z ->named_records z hp acc.
Proof.
intros E.
pose proof(proj1(proj2 Rd))as(_ & _ & Accs);pose proof(proj1 Wc)as(_ & _ & _ & _ & Index & _).
destruct(account_names s1 hp acc _ _ parts records M1 Accs Index)as(ns & ord & cap & pos & (Dp & Sp) & (Dn & Sn) & (Do & So) & Ps & Small & TN & NO & End & Pn & Po & Each).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
pose proof(encoding_domain s1 hp R out records zones M1 z E)as Dom.
assert(Kept:forall c k a,directory_table_piece s1 hp acc 20 24 parts c k ->w2n c+k<=w2n hp ->contained_word c k a ->memory z a=memory s1 a).
{ intros c k a P Le C;exact(kept_region s1 hp R out records zones z c k a E(piece_away X Y s1 hp acc rows R out Q parts records zones Rd Wc c k(or_introl P))Le C). }
assert(Hd:forall off,off+8<=88 ->gas_cell z acc off=gas_cell s1 acc off).
{ intros off Off;refine(kept_cell s1 hp R out records zones z acc 88 off E(piece_away X Y s1 hp acc rows R out Q parts records zones Rd Wc acc 88(or_introl(index_piece s1 hp acc parts _ Index)))_ Off);lia. }
exists ns,ord,pos;unfold leaf_table_slot;rewrite Dom,!Hd by lia.
split;[exact(conj Dp Sp)|split;[exact(conj Dn Sn)|split;[exact(conj Do So)|]]].
intros o Lt;destruct(Each o Lt)as(i & v & Oi & Ii & Vi & Alt);exists i,v.
rewrite(Kept ord((cap+1)*8)(order_slot ord o)Po End).
2:{ unfold contained_word,order_slot;rewrite(cell_place ord o 8 cap)by lia;lia. }
rewrite(Kept ns((cap+1)*32)(node_field_word ns i(n2w 8))Pn ltac:(lia)).
2:{ unfold contained_word,node_field_word.
assert(Ei:w2n(i*n2w 32+n2w 8)%w=w2n i*32+8).
{ rewrite <-(N.add_comm 8);transitivity(w2n(n2w 8+i*n2w 32)%w);[f_equal;apply WORD_ADD_COMM|exact(cell_place(n2w 8)i 32 cap ltac:(change(w2n(n2w 8:word 64))with 8;lia)Ii eq_refl ltac:(lia))]. }
unfold word_add at 1 3;rewrite !w2n_n2w,Ei;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
split;[exact Oi|split;[exact Vi|]].
destruct Alt as[A|((r & Hr) & Rec)];[left;exact A|right;exact(encoded_record z v r E Hr Rec)].
Qed.
End Exit.
End QbEO.

Module QbZH.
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
Import QkS QFq QuS QFA.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.
Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.
Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.
Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.

Import QZI.
Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.
Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.
Import Ql2.
Import QYI Qajs QakD QCW.
Import QvD.
Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.
Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.
Import QaeH Qei.
Import list.
Import QadF.
Open Scope N_scope.

Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.
Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.
Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.
Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.
Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.

Import Qa6p QGn QMl Qf3 Qfx.
Import Qa7N QjD.
Import Qa9u Qbbg.
Import Qbw9 Qcg QbR Qcx Qay Qgh QgV QT.

Import QbAF QaOv QbEx QGG Qah QJ Qa6o.

Import QL2 Q5g QacG QaKf Qawy QaPo Q76 QaRe QaSj Qa1i Qa6x QbcR Qa6y.
Import QakC Qxp QtW QcG QaF QaO QgT.

Import Qcw QtV Qb9 Qe4 QawY QbiE QbeL QaYH.
Import Qbn2 QaC4 Qre QHw Qdf QaYD QaZ0.
Import QbJj QbEO Qb0.
Local Opaque evaluate guest_table.
Local Opaque source_work.
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Definition sourceBase:N:=2701131776.
 
Lemma named_same {F}(s t:state 64 F)h tab:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->named_records s h tab ->named_records t h tab.
Proof.
intros M D B(ns & ord & pos & A1 & A2 & A3 & Each);exists ns,ord,pos;unfold leaf_table_slot,gas_cell in *;rewrite D,M.
split;[exact A1|split;[exact A2|split;[exact A3|]]];intros o L;destruct(Each o L)as(i & v & Oi & Vi & Alt);exists i,v.
split;[exact Oi|split;[exact Vi|]];destruct Alt as[Al|(r & q & C0 & C8 & Rr & Br & Rq & Bq)];[left;exact Al|right].
exists r,q;unfold gas_cell in *;rewrite M;split;[exact C0|split;[exact C8|]].
split;[exact(truncate_row_data s t h r M D B Rr)|split;[exact Br|split;[exact(truncate_row_data s t h q M D B Rq)|exact Bq]]].
Qed.
Theorem list_exit_records {F}(X Y:word 64->N->Prop)(start en z:state 64 F)v hp acc rows R out Q parts records zones bs r8 r24:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
builder_ready X en hp acc rows R out Q ->with_catalog X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
gas_cell en bs 8=Word(table_address r8) ->gas_cell en bs 24=Word(table_address r24) ->
instance_ready en hp r8 ->instance_ready en hp r24 ->table_bytes r8=20 ->table_bytes r24=52 ->
(forall b n,instance_segments r8 b n ->X b n /\Y b n) ->(forall b n,instance_segments r24 b n ->X b n /\Y b n) ->
evaluate(listbody,en)=(Some(panSem.Return v),z) ->
exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\table_count z tab(layout_capacity 24) /\exists h,named_records z h tab.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 Run.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaC4.access_list_shape in At,Run;unfold QaC4.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr & u1 & E1 & Run1 & Z1);clear Run.
pose proof(QaC4.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(table_address r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaC4.one_shape _ _ _ E1)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(cp & u2 & E2 & Run2 & Z2);clear Run1.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaC4.one_shape _ _ _ E2)))as At2.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(iv & u3 & E3 & Run3 & Z3);clear Run2.
assert(Siv:One=shape_of iv)by(cbn[eval]in E3;injection E3 as <-;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 Siv))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")iv _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(cataloging_frame X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:has_word s3(strlit "sr")(table_address r24))by(unfold s3,has_word;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3 Siv.
destruct(seq_split _ _ s3 u3 _ Run3 ltac:(vm_compute;reflexivity)(or_intror(ex_intro _ v eq_refl)))as(s4 & Lp1 & Run4);clear Run3.
pose proof(catalog_read_loop X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(run_keeps_key _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaC4.second_part in *;destruct(returned_decl _ _ _ _ _ _ _ Run4)as(ar & u5 & E5 & Run5 & Z5);clear Run4.
pose proof(QaC4.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:gas_cell s4 bs 8=gas_cell en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as (Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(table_address r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaC4.one_shape _ _ _ E5)))as At5;clear At4.
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(cataloging_frame X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:has_word s5(strlit "ar")(table_address r8))by(unfold s5,has_word;looks;reflexivity).
clearbody s5;assert(Ok:Some(panSem.Return v)=None \/exists w,Some(panSem.Return v)=Some(panSem.Return w))by(right;exists v;reflexivity).
destruct(seq_split _ _ s5 u5 _ Run5 eq_refl Ok)as(s6 & A6 & Run6);destruct(seq_split _ _ s6 u5 _ Run6 eq_refl Ok)as(s7 & A7 & Run7).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))(seq_right_run _ _ _ _ A7))as At7.
destruct(assign_none _ _ _ _ A6)as(c6 & _ & ->);destruct(assign_none _ _ _ _ A7)as(c7 & _ & ->).
set(s7:=set_var(strlit "i")c7 _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(cataloging_frame X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:has_word s7(strlit "ar")(table_address r8))by(unfold s7,has_word;looks;exact L5).
clearbody s7;destruct(seq_split _ _ s7 u5 _ Run7 ltac:(vm_compute;reflexivity)Ok)as(s8 & Lp2 & Run8).
pose proof(catalog_touched_loop X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
pose proof Cat8 as(M8 & _ & (hp' & rows' & Q' & parts' & records' & zones' & _ & Rd' & Wc') & Keep8).
destruct(tail_encoded X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8(n2w 0))as(E' & T).
assert(S0:sem s8 hp' rows' R out Q' records' zones'(n2w 0)[]s8).
{ pose proof(encoding_start X s8 hp' acc rows' R out Q' records' zones' Rd' M8)as E0;pose proof E0 as(_ & _ & _ & (h & H & _) & _);split;[exact E0|exists h;split;[exact H|intros x c[]]]. }
destruct(proj2(T s8 u5 _ S0 Run8)v eq_refl)as(Enc & _).
pose proof Wc' as(Dir & _);pose proof Dir as(_ & Name & _ & _ & Index & _).
pose proof(index_piece s8 hp' acc parts' _ Index)as Piece.
pose proof(piece_away X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' _ _(or_introl Piece))as Away.
assert(Room:w2n acc+88<=w2n hp')by exact(index_room s8 hp' acc parts' _ Index).
pose proof(kept_cell s8 hp' R out records' zones' u5 acc 88 24 Enc Away Room ltac:(vm_compute;discriminate))as Cell.
destruct(directory_count s8 hp' acc parts' records' zones' M8 Dir)as(_ & pos & (Dom & Slot) & Le).
pose proof Enc as(Mu & _ & Gl & _).
exists acc;split;[rewrite Z1,Z2,Z3,Z5;change(FLOOKUP(globals u5)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gl by discriminate;exact Name|].
split;[|exists hp';rewrite Z1,Z2,Z3,Z5;apply(named_same u5);[reflexivity|reflexivity|reflexivity|];exact(encoded_names X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8 u5 Enc)].
exists pos;split;[|exact Le].
rewrite Z1,Z2,Z3,Z5;split;[change(memaddrs u5(acc+n2w 24)%w);rewrite(proj2 Mu),<-(proj2 M8);exact Dom|change(gas_cell u5 acc 24=panSem.Word pos);rewrite Cell;exact Slot].
Qed.
End QbZH.

Module QbTI.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG QdG QcG QyH Qyj QaKf Q76 QaRe Qawy QaPo QaSj Qa1i Qa6x QbcR QaTk.
Import QbbQ QJ QdK Q4N.

Import QBu QrX Qsc Qwz.
Open Scope N_scope.
Import QbAR.
Local Opaque evaluate guest_table source_work.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition named_value (w:world) (t o:word 64):word 64:=word_at w (word_at w (t+n2w 40)+(word_at w (word_at w (t+n2w 48)+o*n2w 8)*n2w 32+n2w 8))%w.
Definition names (w:world) (vs:list (panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with
| [panSem.Val (Word t);panSem.Val (Word o)],panSem.RStruct [panSem.Val (Word a);_;panSem.Val (Word c)]=>a<>n2w 0 ->w2n o<w2n (word_at w (t+n2w 24)%w) /\c=named_value w t o
| _,_=>True end.
Definition item_named:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with [panSem.Val (Word t);panSem.Val (Word o)]=>row_read t o w|_=>True end) ->names w vs v ->kr v w k.
Theorem item_named_ok F:@spec_ok F (strlit "htab_item") item_named.
Proof.
eapply(body_ok F [] 20 _ _ _ (function_body guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity| |].
- left;match goal with H:_<>_ |- _=>apply word_test in H;cbn [word_cmp] in H;rewrite lower_iff in H end.
destruct(N.ltb_spec (w2n o) (w2n (word_at w (t+n2w 24)%w)));[discriminate|assumption].
- intro Bad;contradiction(Bad eq_refl).
- right;assumption.
- intros _;split;[|reflexivity].
destruct(N.ltb_spec (w2n o) (w2n (word_at w (t+n2w 24)%w))) as [L|G];[exact L|exfalso].
assert(T:word_cmp NotLower o (word_at w (t+n2w 24)%w)=true) by(cbn [word_cmp];rewrite lower_iff;destruct(N.ltb_spec (w2n o) (w2n (word_at w (t+n2w 24)%w)));[lia|reflexivity]).
match goal with H:(if word_cmp NotLower _ _ then _ else _)=_ |-_=>rewrite T in H;discriminate H end.
Qed.
Definition check_table:specs:=[(strlit "htab_item",item_named);(strlit "htab_has",quiet has_cost);(strlit "udiv",cost_only divide_cost)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In (f,n) sharp_rows.
Proof. exact(sharp_listed_in sharp_rows f n). Qed.
Lemma check_table_ok F:@QuS.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(item_named_ok F).
- assert(D:exists ps sh,FLOOKUP guest_table (strlit "htab_has")=Some(ps,(function_body guestFn_htab_has,sh))) by (vm_compute;do 2 eexists;reflexivity).
destruct D as (ps & sh & D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as <- _;reflexivity| |vm_compute;reflexivity].
exact(QacH.sharp_row_sound F _ _ (price_in (strlit "htab_has") has_cost ltac:(vm_compute;reflexivity)) _ _ _ D).
- assert(D:exists ps sh,FLOOKUP guest_table (strlit "udiv")=Some(ps,(function_body guestFn_udiv,sh))) by (vm_compute;do 2 eexists;reflexivity).
destruct D as (ps & sh & D);refine(cost_only_ok F _ _ _ _ _ D _).
exact(QacH.sharp_row_sound F _ _ (price_in (strlit "udiv") divide_cost ltac:(vm_compute;reflexivity)) _ _ _ D).
Qed.
 
Definition rowed (d:word 64) (k:N):Prop:=k=0 \/domain_low<=w2n d /\w2n d+8*(k-1)+8<=domain_top.
Lemma rowed_step (d c:word 64):rowed d (w2n c) ->w2n c<1000000000000 ->ordinaryDomain (d+c*n2w 8)%w ->rowed d (w2n c+1).
Proof.
intros L Small A;apply cell_in in A.
assert(Ec:w2n (c*n2w 8)%w=w2n c*8) by (unfold word_mul;rewrite w2n_n2w;change (w2n (n2w 8:word 64)) with 8;apply N.mod_small;change (dimword 64) with wrap;unfold wrap;lia).
right;destruct L as [Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0) by (apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0) in A;rewrite Z;lia.
- assert(Es:w2n (d+c*n2w 8)%w=w2n d+w2n c*8) by (rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,domain_top in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,domain_low,domain_top,rows_cap;lia. Qed.
 
Definition short (lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t (i:word 64) lim:lim<=rows_cap ->rowed (word_at w (t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim (word_at w (t+n2w 24)%w) ->
w2n i<w2n (word_at w (t+n2w 24)%w) ->row_read t i w ->rowed (word_at w (t+n2w 48)%w) (w2n (i+n2w 1)%w) /\w2n (i+n2w 1)%w<=lim /\w2n (i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G [Bad|A];[lia|].
assert(Ei:w2n (i+n2w 1)%w=w2n i+1) by (apply step_word;unfold rows_cap,half in *;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in *;lia) A) as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as [->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first [match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota | |- item_named _ _ _ _=>unfold item_named;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k (function_body guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta [check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit function_body panLang.body].
Definition slot_env (j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim (sr:word 64) sc ad s i cap (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->short lim (word_at w (sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+check_round*(lim+1) ->kx k) ->
(forall (j it':word 64) k,k<=h+10+check_round*(lim+1) ->kn (slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it') g) w k) ->
goes check_table (Nat.add 20 n) (inner 0 (check_loop 0)) (slot_env (ValWord (n2w 0)) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) sc ad s i cap (ValWord it') g /\
rowed (word_at w (sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in *;lia|split;intro G].
+ destruct(Qawy.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,has_cost in *;lia].
all:try reflexivity.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R) as (N1 & N2 & N3) end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,has_cost in *;lia]]].
+ apply Hn;unfold after,check_round in *;lia.
Qed.

 
Definition account_check (sub:N):N:=200+check_round*(sub+1).
Definition accounts_env (i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
 
Definition reads_short (w:world) (t:word 64) (sub:N):Prop:=forall o,w2n o<w2n (word_at w (t+n2w 24)%w) ->ordinaryDomain (named_value w t o+n2w 0)%w ->ordinaryDomain (named_value w t o+n2w 8)%w ->short sub (word_at w (word_at w (named_value w t o+n2w 8)+n2w 24)%w).
Theorem accounts_check n lim sub (t:word 64) (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w (strlit "bal_accounts")=Some (ValWord t) ->
short lim (word_at w (t+n2w 24)%w) ->reads_short w t sub ->a<=h ->
(forall k,k<=h+10+account_check sub*(lim+1) ->kx k) ->
(forall (i it':word 64) k,k<=h+10+account_check sub*(lim+1) ->kn (accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g) w k) ->
goes check_table (Nat.add 60 n) (check_loop 0) (accounts_env (ValWord (n2w 0)) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g /\
rowed (word_at w (t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub) by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim) by (apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(Qawy.signed_true i _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub) by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R) as (N1 & N2 & N3) end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with (lim:=sub) (h:=a1);[exact CapS|(match goal with N:names w [panSem.Val (Word t);panSem.Val (Word i)] (panSem.RStruct [panSem.Val (Word ?x);_;_]),Z:(if word_cmp NotEqual ?x (n2w 0) then _ else _)<>_ |- _=>
let Nz:=fresh "Nz" in assert(Nz:x<>n2w 0) by(let Q:=fresh in intro Q;rewrite Q in Z;apply Z;reflexivity);destruct(N Nz) as [Lt ->];apply(ShS i Lt);assumption end)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in *;lia|] end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
 
Definition check_cap (lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short (w:world) (lim:N):Prop:=forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->short lim (word_at w (t+n2w 24)%w).
Theorem check_goes lim sub g w (kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->(forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->reads_short w t sub) ->(forall k,k<=check_cap lim sub ->kx k) ->
goes check_table 100 (function_body guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in *;lia].
match goal with E:wg w _=Some (panSem.Val (Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply accounts_check with (lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact(ShS t E)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in *;lia|] end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,divide_cost in *;lia].
Qed.
End QbTI.

Module QbEP.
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
Import QJg Qb1 QT QbZ Qai QJ QeF Qaa QN QG Qkv.
Import words.
Import Q0G QG Q4G Qns Qoj Qbb Qah QQ Qaf QJ QN QT QU.
Import Qkv Qakf Qaak QqA.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY Qat QdZ Qap Qdd.
Import QcN QeK QdV Qex Qfj Qc9 Qfl Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import Qgp Qgi Qc2 QfX QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb4.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import QeI.
Import QbZ Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqO QqB Qr2 Qb6.
Import QYZ QYJ Qfy QsV.
Import QZx QLs QGr QJT QKY Qvx QcU.
Import Qk3 QFk Q83 Q2e Qr5 QmD QuB.
Import Qaaj Q0w QeA Qeq QoP QH5.
Import QrO QYs QzF Qh0 Qd2 QGq Qe0 Qbz.
Import QPI.
Import Q9L QiI QtC Qca QhF Qa7.
Import QAh Qpj QgC Qbg QaW QaK.
Import Q6e.
Import QaiX QajE QgK Qct.
Import Q7w Qaau Qabt QdM QN3 Qd6.
Import Qajd.
Import Qaij.
Import Q9M.
Import QakK.
Import QGR Qcu.
Import Qaje Qm8.
Import QajF.
Import Qaq QRH.
Import Qad3.

Import QEQ Q2I.

Import Qmz QaiH QRS Qco Qjp Q2d QfC QUv.
Import Qakd.
Import QsI Qai2 Qk4 QbL QbS.
Import Qakj QB4.
Import Qakk QkY.
Import QadG.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import QaG QbG Qbo.
Import Q7x Qcn Qbl Q4v QRK QbZ QdH Qas Qh1 Qeu Qpx.
Import QoF.
Import QZ6 Q6t Qact.
Import QadZ Qxb Qcf.
Import QadH.
Import Qa9 QaI QgN QhD Q8y QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsN Qfd QrT QWJ.
Import Qaal Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1B.
Import Q55 QadI Q0Z.

Import Q5m.
Import QagB.
Import QrJ Qri.
Import QajT.
Import Q1a.
Import QbX QeW.
Import Qck.
Import QgG QeP.
Import QkN.
Import QaM QbD Qa6 Qfe QgO Qlo Qm2 Qa8 Qna.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn1.
Import Qei.
Import Qaju.
Import QaiU Qoc Qgc.
Import QNm.

Import QoS Qdk Qfb.
Import Q6O.

Import QaB QbQ QaT QfG Qci QgY.
Import QnC.
Import Qkk Qih.
Import Qgb QSu.
Import QSC Qcc.
Import Qem Qer.
Import QwI Qcs.
Import Qac9.
Import Qu0 QUl Qv5 QRZ Qjn Qyr Qev.
Import Qg8.
Import QbE Qi6 QdT.
Import QajR.
Import Qft.
Import Qbs QpO.
Import Q1n Q8w.

Import Qvw.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QQf QdG QgF.
Import QoK.
Import Qu1 Qns.
Import QagT Qajt QsU.
Import QakF Qajb QNU QN4.
Import QMp QWY.
Import Qpc.
Import Qc6 Q7u.

Import Qafa.
Import QAl QTV.
Import QEj QadD.
Import QhT.
Import Qaig Qoj.
Import Qakl QIO QaiW QakL QakM QakN QFo.
Import QsO QhN.
Import QrY Qrv Qnq QkX.
Import QJa Qcb QhY Qhe.
Import QLr.
Import QWC.
Import Q7i.
Import QaeD.
Import QEt QaZ Qnt.
Import QIt Qahd QagS.
Import Qf0 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajc.
Import Q81 QcC QJ0 Qaat.
Import Qe4.
Import QabR.
Import Qaa8.
Import Qado.
Import Qs2 Qqk.
Import Qahe Q3S.
Import QaiF Qad2 QIN.
Import Qw0 Qaag Qlx QafO.
Import Qh8 QjB.
Import QaiV.
Import Qakc QU6.
Import QakE.
Import QXl.
Import QeU QkT QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkm Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 QeC.
Import Qj5.
Import QiY QlD Qkn QeR QdQ.
Import QkU.
Import Ql4 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlY QlS.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Import QlO Qmm QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QjY Qmq.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qiu Qkt.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe8 QgZ.
Import Qne Ql6 QnQ.
Import Qrs QhO Qgh QuT Qn0.
Import QmK.
Import Qq4 QrI.

Import Qj6 QcX Qes.
Import QEB Qy8 QiU QpE.
Import QGd QDl QvW.
Import QFQ QE9 Qkd.
Import QF0.

Import Qi8.
Import QvR.
Import QWL.
Import QfY Qdg.
Import Qjc.

Import QjC Qj9 Qka QhE Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfp.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK QjN.
Import Qkg Qkh.
Import QjS Qej.
Import QcQ Qdt.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qi7.


Import Qnn.
Import QzK.
Import QFj.
Import Qil Qe3 Qfg Qia.
Import Qajw Qaka.
Import Qakb.

Import QaP QK0 QFN.
Import Qaw QkG QmJ QhR Qas QY QHz QGr QbZ QbJ Qay Qbg QaE QI1 QCj Qde QkB Qano QeF Qam8 QLs Qam Qar Qlf Qaz QJT QKY Qbk QbW Qxb Qdn.
Import QcA.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdd.
Import Qac.
Import Qcd.
Import QaR.
Import Qbd.
Import QbI.
Import Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqB Qr2 Qb6.
Import Qfy QsV.
Import Qvx QcU.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import Qbn QU.
Import Qa0.

Import Qbq.
Import Qi8 Qaz.
Import QcU.
Import Qhk QcC.
Import QbI Qcd QaY QvR QqB.
Import Qb6.
Import Qfy.
Import Qou.
Import Qbx.
Import Ql5.
Import Qx5 Qhw.
Import QaP QK0 Qanp Qaj5.
Import Qaaw Q1i Qalj Qan7.
Import Qaw Qky QkG QhR Qxk QY QiI QrO Qbg QAh QaD QQ QaS Qd2 Qeq Qk3 Qab Qbz Qh0 Qe0 QJ Qac Qag QVV Q34 Qcn QeA Qaa QN Qad Qbk Qdn.
Import Base.
Import Qav Q34 Qarv QhF.
Import QkG Qb7 Qxk Qas Qjp QY QiI Qap Qbg QAh QaL Qu0 Qa7 QRH Qeq Qk3 Qaf Qde QeA Qar Qaz Qbs Qae.
Import QU QaC Qaj QaI QaO QaF QgC QtC Qca Qbz QaY QVV Qbk QgG Qd2 QrO Qh0 QgN QRS Qar9 QarT QarU QasK.
Import Qaw Qky QhR QT QZ QbL QaK Qak Qmz QbS QUv QQ QaS Qul Qab Qai Qar7 QfC QWA QJ Qac Qapx Qcn Qapd Qco Qaa QN QG Qjy Qad Qdn.
Import HostMemory.
Import pan_commonProps.
Import Qky QhR QFm Qasw Qcn.
Import Qbx Qeu Qasv Qasa.
Import QbX.
Import QUh Qaty QN8.
Import QWC QK0.
Import Q1a.
Import Qcw Qby Qio QiB.
Import QdC QjV QJg QJS Qet Qkv QcV Qahi Qdd QJh.
Import Ql9 QKO QJ8 Qds Qbj.
Import QJc QpC QhU.


Import QahK.
Import QahL.
Import QHT Qrx.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import QbK.
Import Q8I.
Import Q1k.
Import Qgy.
Import QP3 QoO Qh6 QbW QFP.
Import QXv.
Import Q8J.
Import Q8p Qag6 Q70 Q7n.
Import QgL.
Import Qsh.
Import QnJ Qaet.
Import Qahq QMD.
Import Qag7.
Import Qago.
Import Q9m QaN.
Import QagN.
Import Q9b.
Import QagM.
Import Q9a QagL.
Import Q6X.
Import Qace Qahr Q3F.
Import Qus.
Import Qua.
Import QvN.
Import QqC.
Import Q0T Qd4.
Import Qo1.
Import QlW.
Import Qaw Qdc Qiz Q17 QbF Qas Qd9 QbZ QkB QeF QNL QXL Qadi QN9 Quf Qm0 QIK QhQ Qqm QrU QqS QdB QdE QeA Qkf QbA Qdp.
Import Q0o QrQ QXh QR5 QMs Qbl QdJ.
Import QDc QaH.
Import Qqs.
Import QRw.
Import Qae2 Qrz Qis.
Import Qaev QaeO QafL Qaeu.
Import Qdf Qsi Qkz QcQ.
Import Qac5 Qagp.
Import Qw9.

Import Q3L.
Import QHq.
Import Q90 QYo QqY.
Import QabY Q4m Qam.
Import Qaab.
Import Qahs QaaJ.
Import Qaei.
Import Qaew.
Import Qagq.
Import QHp Qac4 QNx QOg.
Import Qacf Qdn.
Import Q4L.
Import Qlq Qj7 Qae3.
Import QO2 QMA Qpr QKo QFn Qaht.
Import Qaeh.
Import QpN QcA.
Import QauH QSs Qmn QTz Qady QDU QQp Qabg.
Import Q2o QNB Qalp Q4l QC4 QIx Qvy Qsd.

Import Qwa.

Import QGR QqV QGm Qwv Qu0 QgC QgN QKw.
Import QpP QEs.
Import Qbp QmR.
Import Q4K.
Import QnL QFC QpQ.
Import QGT.
Import QgG.

Import QI6.
Import Q3u.
Import Q3Z QYy QhF QSx.
Import Qrw QCk.

Import QHY Qym Q1h Q28 Qrf QaE Qa7 Q0j Qhr Qaz Qbv QUF.
Import Qp6 Q3g QOu QQU Qb6.
Import QKU QWa.




Import QQY QLN.
Import QeL Q6w Q3q Q5O QoU QeJ Q5y Qco Qoe.

Import Qo9 Qa9.
Import QUE QSz QrK.
Import QsT Qcj.
Import QeX QN1.
Import QqP Q1C.
Import Q6z.
Import QEy.
Import Q0K Qjx QiV QtU Qq3 QTQ Q0y Q3r Q3s Q3t Q3f Q4g Qr3 QqF Qlv Qg9 Qdb QaG Qa4 Qki SiteEm.
Import QKu QGY Q5B Q5S Q59 Q6k Q6y.
Import Qyc.
Import QHy QHS QMm QL8 Qpm QoS QpK.
Import QFy.
Import QXo Qmz QLd.

Import Qx9.
Import QT3.
Import QUd.
Import QNF.

Import QcZ.
Import Q8B QOO.


Import QB3.
Import Qok QsI.
Import QrZ QfH Qlu QwD.
Import QCT.
Import QHM Qv7.
Import QqU Qjy QFx.

Import QCU QJB.
Import QWy Qj4 QE5 QYu QNT Q2G QPq Qv4 QRY QhV QPz.
Import Q62 QjF QrS Qks.
Import QTo Q2m Q63 Q6x Q6S QLS Q6T Q64.

Import Q0N.

Import Q9S QH9.
Import QVS.
Import QOe.
Import Q3v Q0O Q7k.

Import QB8 QzB QnN Qxx QxB QjI QUp QaaB Qaam Qaan QAz Qqi Q9T QlN Qoo Qow QoB QyO QgS Qdk.
Import QaaC.
Import Qjz QEA Qxq.

Import QQO Qeq QPL QRV QPg QdO QhK Qev QkW Qe0 QCG Qvn Qp2 Qn2 Qpf QPM Q2M QBN QtR QBM QIy QnT QuN QBy QmH QF1 QGk.
Import Q2A QCx Qff.
Import QkC.

Import Ql1 Qfb Qtw Qec QX6 QdL QAJ Qqz.
Import Qy3.
Import Qpk QuQ.
Import QFr QvL Qs5 Qj8 Qnw.
Import QEw.
Import Qlm Qng QBi QyT Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi.
Import QvQ QrL QrR.



Import Qmy.


Import QgO.


Import QlX Qcm.
Import QwA QjA QbG Qnd.
Import Qc1.
Import QId QI0 QdM Qt8 QjJ QaK QeO.
Import QED QNX Qvv Q3d QMM Qmt QjL Qfr.
Import QqX Qg1 Qd8 QdU QbC Qmc Qyn.
Import QK9.
Import QNE QtN QsD Qny Q3U Ql7.
Import QIL Qnu QZl.
Import Q5N QK4 Q5p QP9 QLQ Qwe QMT Q5w Qvg Qug.
Import QgK QRE.
Import QpV QPC Q5x Qf1 QZy.

Import QEv.
Import Qm8.
Import Qqj Qg0.
Import QhG Qq2 QuC.
Import Qkd Qhf.
Import Qo2 Qrr QmZ QrD.
Import Qll Qr1 Qb7 Qcc QuJ Qk1 Qbz Qa5 Qbs Qcv Qem QlT.
Import Qth.
Import Qu7 Qvu QvH Qft Qg8 Qjn QbL Qqe QbS.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qca.
Import Qqv Qko Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.

Import Qzq QmY Qjo.
Import Qur Qp7 QmM Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import QJp.
Import Quz.
Import QgQ Qb3.

Import QxI.
Import QeW QoA.
Import Qab.
Import QoZ QS8 Qxl QE4 QzI QKW.
Import QGP QwY Qb4 QEJ QtM QWv QJz.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Import QYE Qyj.
Import QZw Q0g QJy QPy Qao.
Import QgF QZC Q0E QOy QIW.
Import QpO QrM QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeP Qob QL9 QKQ.
Import Qdm Qf4 Qxp QIs QtW.
Import Qx7 Q0h.
Import QeS.


Import Q8u Qh8 Ql6 Qd6 QsG.
Import Qbo QOb QcM Q1z.

Import QeU QkT QdS QbV.

Import Qhn QjG Qiv.
Import Qkm Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 QeC.
Import Qgb Qj5.
Import QiY QlD Qkn QeR QdQ.
Import QkU.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlY QlS Qld.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import QkZ Qlz QmC QlV QaL QjY Qmq.
Import Qbc Qap Qie QbU Qiu Qkt QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe8 QnX Qiy QlR Qtt QlA Qih QbP QnS Qah.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Import QbM.
Import QsZ Qsl QbN.
Import QtG Quh QuP.
Import QgR Qbn Qda.
Import Qn4.
Import QlF QaM QcY.
Import QkH Qhz QoD Qfn QhX.
Import Qvw Qe5 QxR.
Import MessageFields QgP.
Import QFZ Qi3.
Import Qzn QqD.

Import QOI.
Import Qaf.
Import Qay Qbm.
Import QFK QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJK.
Import Qd2 QaS.
Import QOk Qck.
Import QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QjU Q8P QSd QiC.
Import QG9 Qcs.
Import Qe6 Qac.
Import Qc5 QLk QaZ.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAR.
Import Qai QaY Qax.
Import QFI QXI Qdy QeD QiO.
Import QB4.
Import QkF QLm.
Import QLu QGa QEl QsJ QrG.
Import QMe QJi Qct.
Import QuL QCm QAa.
Import QKv QkY QbE QdT.
Import QIz QFE Qjw Qm1 QEx.
Import Q88 QE1 QH1 Qxu QMU QyC Qwi QNh.

Import Q9U Qmj Qss.
Import Qcu Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w.
Import QJ1 Qaj QNH Qt3 Q5M Q5v.
Import Qsw.
Import QaQ QeH Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9l QJQ QiN Qnk Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDm QE6 Qm7 QcX Qa8 QES Qa6 Qj6.
Import Qa1 QhS QPY QSc QSv.
Import Q84 QLc Quq.

Import BBPc QwG Quq QpI QiE.
Import QOO Qxu Qdy QeD.

Import QPm QaaD.
Import BBJump Qabf QxP.
Import BBSwap Qaby.
Import QP1 QabW Qsw.
Import QQb QacW.
Import QQc.
Import Qacy Qrn.
Import QIJ QacX QacY QacZ QQa QuL QyC QCm QLn.
Import QHc.
Import QUR.

Import QE5.
Import Q4c.
Import QacP QpQ.
Import QadE Q9h Qab6.
Import Q9F.



Import QI5 QOh.
Import QNz QAv QAM Qwm Qqj QHs QBe.
Import QsF Qsv.

Import QDD.
Import QFL QcB QhL Qiu QgZ QcH.
Import QAb QRd Qaec.
Import QNB Qaed.
Import Qdk.
Import QNu Qxx Qpk Qqo QyL QtJ QcU QbJ Qa0 QaP Qxm QyZ.
Import Qabq QR2 QSE QfE Qwv Qmz Qwa QoS.
Import QGw QkF.

Import QP5 Qk1 QJj Qzn.
Import Qg8.

Import QSV Qj8.

Import QUn.
Import QSa QIX QT1.
Import QHe QUO QTh QbV QQh QP6.


Import QvA QrM.
Import Qpo QsY.
Import QB1 Qqz QeP.
Import QpO.
Import QvS.
Import QvT.
Import QzN QBj Qob Qtz QiW.
Import Qe6.

Import QBL.
Import QDN Qvd QsN.
Import QoA.
Import QeW.


Import QeS QrK Qoe Qck Qx7 QmT.
Import QoU QRP QFs.
Import QTU.
Import QB6 QCN QUx QK8 Qkc.
Import QVg QaN Qlp.
Import QQu QUZ Qsz QRF.
Import QVu QQj QFC QLO Qwk QFH Qfu.
Import QTl.

Import Qeg QID QKh.
Import QmQ.
Import QMR QM8.
Import QKs QNd QKk QuQ Qv7.
Import QqU Qks QrS.
Import QwD.
Import Ql3 QhB Qnk.
Import QKD QvL.
Import Q0s.


Import QC4 QIx Qvy Qsd QeD.
Import QnN.
Import QO8 QQm Quz Qi0 Qj4 Qnw.
Import Q0n QNi QHA.
Import QLi.
Import QabF Qaj9 QNG QRE.
Import QNE QaaU QLQ.
Import QI3 Qy7 QLp QKz QxA QzM.
Import QMC Q2l QMT Qh4.
Import Qqa Qrl.

Import QRt Qs5 Qaft.
Import Qagl QpX Q42.
Import QajL Q43 QajK QP9 QPC QK4.
Import Qwj.
Import QajM QtN Qwe Q1c.
Import QakS.

Import Q0U Q18.
Import Qw8 QagE QahW QsS QtT Q4Z QJE QTk QKt QtK Qo6 Qqb Q4f QYl Qug Qait QEP Qbs.
Import QnY QH1 QlL QsK QgQ QAK QA5 Qfr QvV Qb3 Qrx QNt Qwi QvG QtL.
Import Qm0.
Import Qpw QOD Qup.
Import Q41 QJf Qnp QqJ.
Import QZ8 Q6C Qsf Qy9.
Import QsJ QNK QXs QRu QhS QiE QkY Qql QcW Qt3.
Import QV1 Qts.
Import Q1K BBCopy.
Import QVm Qy2 QGJ QYg QRQ Qty Qjw.

Import Qm8 QpB QdT Qja Q6l Qvm Qtk QxC QhW Qg6 QaH QBZ Qqc Qar.
Import QVi QlI Qk6 Qij.
Import QmG QpU Qdo Qpe QgU Q0S QEz.
Import QOv QWg QMy Q1N.
Import QnI QFc.
Import Qss BBPc Q6F Q6W QKp QrG QH9 QMB QZ9 QwG QeH Qzg QKe QqT Qol QHQ Qs7 QSj QM0 QWq Q68.
Import Qaiv.
Import QGi QBK.
Import Q08 QQv QqR Qais QacK Qalm QsH QTA.
Import QKA QalF Qff Qdm QjF.
Import QG9 QBd QAE.

Import QbA Qbh Qai QbN QjK QSo Qf0 Qih Qfb QG2 Qgc QSN QbY.
Import Qh2 Qe9 Qcr QcF Qib QS2 Qcz.
Import Qv5 QqL Qkk Qcv QuB Qak Qav.
Import QT2 QmD Qh1 QeA.
Import Qp9.
Import QfC Qk3 QH5 QFk Qs6 QkW QTW QV7 Qev Qd2 Qnh.
Import QNm Qbw QJ0 Qpc.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import Q3m QiQ Qbn Qbc.
Import QGq Ql5 Qhk.
Import Qfx.
Import QOx.
Import QQ5 Qo8 QuI Qbx QlC QcP.
Import Q4F Qcf.
Import Qeb QNO Qb9 QmU Qi2 QhG.
Import QgW QcO QaX QaR QbH Qam.
Import Qul Q3n.
Import Qb0 Qf7 QafB Qd1 Qbi QqZ QAc QfH QAj QxK.
Import QaI Ql7 Q2N QJs QOa Qdg QLH QaC.

Import Qals Qaim QalU QIB Qafe Qakt QmZ Q1V.
Import QYz QDH QU1 Qap.
Import Q7W QadN QabM QabN QpP.

Import Qmy QEv Qcs.

Import Qaj3 Qajj Q5U Q1j Q6E QNw Q2z Qby Qip Qct Qmc QED Qafh QId QafD QMO QalH QalI Qhl QbD QhV QgK.
Import Qalr Q7Z.
Import Qnu QqX.
Import Qny QsD QK9 QpV Qcu QrZ QMv Qacc QakT Qajk.
Import QalJ QajJ Qafx QcZ.
Import Q8F Q0Q Q0B Qdc QF5 QmN Qc6 QcY Qakx Qaaa QiZ.
Import Q1r Qaef Q9X Q29 Qafi QWi.
Import Qaz Qdp QjJ QLb QzT QaJ.
Import Q1d Qh8.
Import QMd Q1f QZA.
Import QeL QgS QdK QeT Qqy QK5 Qcm Qru.
Import Qg9 Qk9.
Import QIP QZU QeX.
Import Qmf Qvk.
Import Qr0 QLR QKd QBr QPA Qlj QaE QiL Qas QaD.
Import QJO Q3G Q2L QG4 Qft QPH QW8 QbE Q2k Q3H Q3I Qvg QIw.
Import Qci QaL Q3X Qdb.
Import QXq Q1e QlX QjA QaM QXp Qui.
Import QhD QhP.
Import Qcn ProtectedGlobal.
Import QeO Qfd.
Import Qiw QiD Qei.
Import Qel Qa7.
Import Qee Qjf.
Import Qii QdM.
Import QpR Qg0 Qim QiR QiH QaW Qir Qmu Qd6 QpM RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnV Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm4 QlP HandlerFam3 Qnf QoE QnP CoreSites2 Qon QoL Qm6 QlM QiG Qox Qov QeJ Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qod QhI Qez QhH Qbp QoJ QoH Qf3 Qog QnF QgR Qe5 QnU QoN Qc0 Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeE QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qki CoreSites3 Qnc Qbo Qdv Qom.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QbS Q20 QZc QRL QJm Qb5 QbG Qf1 Qkx QkK QdO QGB QW0 Q1U QIo Qqn Qab Qan Qbt QbC QqV Qbg.

Import QIw Q23 Q4i QZJ QZp Qvg.
Import Q25 QZV.
Import Q1H QGB Qmf.
Import QK5.

Import Q4j QKz QJm.


Import QMC QzM Qwe QgK.
Import Ql0.
Import QLp.
Import Qya Qjr QhL QgV Qcg QaN QA4.

Import QiH.
Import Qcn QeO Qjf.
Import Qfd Qim.
Import Qd8.
Import Qir Qii QiR QdM Qhp.
Import QpR Qmu QpM RunInvCont.
Import QmA QpW Qic.
Import Qpa.




Import QxO Qu6 QbA Qyt QcK Qce Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea.
Import QaP QpG Qbc Qpf QcF.
Import Qg4 Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qnq QfE QcL QeG Qxa.
Import QwC Qbm QgG Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qdj QhS Qn4 QlF QlO.
Import QkH Qca QnT Qff QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QqD.
Import Quu QvP QxF Qy0 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QyE QzP QyF Qh1 QuD QAn QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 QbI Qaz Qik Qeu QkA Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qhj.
Import QvF Qrl Qwy QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa Qcz Qew Qfc Qa5 QcH.
Import Qbw Qdi QdP QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import QfX Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import Qe3 Qfg Qia Qfy QjM QcJ QqA QAU Qla.
Import QAs QqO.
Import Qlb.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QCE QC1 QCF QDe.
Import QkX QDq QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QeR QdQ QkU Ql4 Qmv.
Import Qd0 Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs Qtt.
Import Qih Qsa Qsr QgZ QsZ Qsl QtG Quh QuP.
Import QBx QBD QBP QlT QBF QCe QDb QhT QCJ QDo.
Import Qco QgN QeP Qcy Qcv QkN Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp QCi QBH Qmg QDg.
Import Qly Qso Qux.
Import QDL.
Import QCK QCa QBf QAZ QAu Qzo QAL Qo7 Qlx.
Import Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QhN QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import QkR QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc.
Import Qt7 Qwu QwJ QwK QwO Qwq Qwl QDP.

Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ QDr.
Import Qyp Qzi QDh.
Import QD7 Qr3 QBg Qlv.
Import Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qui QD3 QEa QCL QEk Qyd QEo QEb.
Import Qo4.
Import QcE QlB QnZ QjP QcS Qi1 Qdw Qdt.
Import Qmx.

Import Quw Qha QcP QlQ.

Import QbU QlG Qap.
Import QnM.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 Qbh QBI Qa7 Qbv QaE.
Import QBQ Qwj Qzw QDi Qzm Qvq Qpg Qof Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qlp Qas QgW.
Import QFF QBc QFa QzG QcR QCh QB5 QCq Qht QAN Qrh.
Import QxG.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb QuF QFb QqG Qws.
Import QE7.
Import Qs3 QzD QsA Qj3 Qam.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import QAC Qtc QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos.
Import QGS QiX Qlw Qh4.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QvM QCM Qn8 Qdh.
Import QIv Qv0 Qw6 Qwp QIA QkV QFM QiL.
Import Qr0 QLR QZn QKI QKd Qbt.
Import QdO QeX Qel QIP.
Import Qbk.
Import Qf1 QAM Qwm QiD.
Import QWB.
Import Qiw Qg0 QdU QBr.
Import Qei.
Import Qb5 QbO Qc7 QhD QhP.


Import Qfi Qi3 QaW QaI.
Import QgT Q2g Qo2 Qji QG1 Qpz.
Import QZ3 Qgz QEI Q54 Qpw.
Import Q4P Qcs Qci.
Import QxA.
Import Q26.
Import QNG Q5Q Q5e Qpy.
Import SiteEm QnV Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm4 HandlerFam3 Qnf QoE QnP CoreSites2 Qon QoL Qkx Qm6 QlM QiG Qox Qov QeJ Qax Qat Qbq QoV Ql1 Qlc Qod QhI Qez QhH Qbp QoJ QoH Qf3 Qog QnF QgR Qe5 QnU QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeE QdD Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qki CoreSites3 QaT QaA Qnc Qdv Qom QkK Qs9 Qte Qcj QlP Qk9 Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwR Qx1 LinDom LinRel Qxh Qes Qtu Qyv.
Import Q5D Quv.
Import QI3 QJO QqX Qmy Qa9 Q6U QdT Qc0 ProtectedGlobal.
Import QaG.
Import QRd QDD Qct.
Import Q6B Q8i Q7D Q7E.
Import Q6A Q7S Q7F QHO Qy7.
Import Q5T Q7T QAj Qny.
Import QbP Q4x Q4y Qnu QtK QKt.
Import Q8j QHA Q5C QAb.
Import QDQ Qeg QgU QDn Qok Qrk QpI QaH.
Import Qkr.
Import QbX QaV Qck QbN.
Import Qtw.
Import Qay QKi QeW.
Import QKT Qf7 Qu9.

Import QAc QdK QeT Qdg.

Import Qfb Qdk Qoa Qav.



Import Q1X Qbg QbC QIB.
Import QDH Qad QW1 QYn Q8h Q5d Q8U.
Import QSE Q8V QaY.
Import Q7G Q7U QTX.
Import QZ4 QyL Qab QaU QcU QbJ Qak QHI QIm Qah Qcm QqZ.
Import QKQ Qxx Q6d.
Import QtJ.
Import QU.
Import QpL.

Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi.
Import Qda QEL Qao.
Import QrH Qhb Qag.
Import QyZ QGI QbL.

Import QlX Qbo QbG Qnd.
Import Qxm.
Import Qj4 QKF QwA.
Import Q9N Qa4 Qsd QbS.
Import Qau Qe6 Qac QaB QbQ Qee Qg1 QmT QiO Qec Qmj Qug Qc5 QaF QaO.
Import Qmt.
Import QF8 QaZ Qa0 Qqo QGK Qu4 QpT QjL QC6.
Import QT QQz Qjg.
Import Qm1.
Import Qp8 Qjw QxK.
Import Qaf Q9t QsD.
Import Q98 QJs QRt QQ Qbs QaM Qaj QaC Qng QtN QjA.
Import Qdb QuG Qc1 QUG Qq2 Qn5 Qa1.
Import Q30 Qwv Qd6 Q3w QbE Qvy QUR QeD QdL QiW QKD.
Import QC4 QUo.
Import Qaeb Qh8 QLH.
Import Q18 Qalt Qamc.
Import Qbz.
Import Qi0 QZ QcW QrS QjF QhV Qks.
Import QalR QD0 QrB QcY QGw.
Import Qama QmN Qaq Qae Qdo Qnk Qcu.
Import QoT QgQ QY QhB Qfr Qbf QbM Qdm QaK Qb3 QbB QaS QJ QbD.
Import QalE QQd.
Import Q0U Q0q QGi QZX.
Import QkC Qxq QJF QSA Qai Qjz QjI QhK Qaa QN QRM QAQ QMt Qun QG QqT Qnb.

Import QOe Qah Qca Qd6 Qdb QeW Qff Qcm Qo9 QsG QpK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ Qyc Qd2 QqV Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS QgK Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QQ1 QW2 Qun Q7m Q1M QKe QqT QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QT QHQ QV2.

Import QWT.

Import QU.
Import Qas.
Import QG QN QaS QJ.
Import Qbf.
Import QbO.
Import QbM.
Import QzA Qct Qax Qdy QeD Qaa.
Import QGN QFR QmG Qt8 Qeg QaK Qdo Qqr QfH QY QaU QZ Qac Qab.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 QdL Qfr QaF QaO QbB Qc5 Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM Qak Qav QQ Qai QgQ.
Import QCO QFc QD0 QrB Qt9.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi QBK Q9Y Q9Z.
Import QtL.
Import QMt QV4.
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
Import QzU QkF QkI Qxq QzB Qoo QAK QA5 QagX QJF QJ7 QgS QvV Qdk QoB Qow Que QAz QlN QAQ Qun QB8 QvG Qy3 QoZ Qzg QqT Q1O QMr Qo3.
Import Qagr QJR QyK.
Import QHP.



Import Qakv QakV Qald Qae4.
Import QH3.


Import QtL QYT QV4 QPc QvK.
Import QGi Q6n QahX Qaix QajN QalV QacC QajO Qakz QBK.
Import Qaj6 QZX Qamr Q1D Q35.

Import QagJ Qct QF6 QNt.
Import Qiz.
Import Qaw QkC QnI QtH Qc6 QjL Qd9 QpT QaU Qbf QbM QCx QbB QdL QeH Qjz QjI QhK QUB QZN QDc Qpr QPT QKX QZW Q1Y QrU QeS QaQ Qdp.
Import QUI Qol QQJ.
Import QMD.
Import QOf.
Import QOm QoT Q6a Q00 Quc QHZ QQx QmG Q7J QYP Qm0 QiW QjF QgQ QiZ QaO Qum Ql3 QcW QbD Qss QaF Qfr.
Import Q5X QWH Q2Q.
Import QR5.
Import Q9B QhQ QXL Quf QMs QahJ QRw QXh QHT QrQ QdJ QIK QHq Qbl Qg1 QagK Qdm.
Import Q7Y QSI QY2 Qhl Qvy Qc1 Qqo Qmt.
Import Q9A.
Import Qsi QOg Qw9 Qqs QNx.
Import BBCopy.
Import QnY.
Import QO1.
Import QKo Q1q QNL QCO QrB Qt9 Qb3.
Import QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2.
Import QQd Q4M QeD.
Import Qrx.
Import QFn QaaK Q9C.
Import Qabi.
Import QZe QX2 QXM QXU.
Import QBV QatK QYO Q0D QqY Qqm QqS QdB Qkf QJh QaaE Qga Qabg.


Import QMP.
Import QIr.
Import Qast QarQ QaqV Q8k Qaa1 QF4 Qn9 Qr7 Qcd QarR QWx Qoh QoI QS4 Qaz Qac2 Q6G QMa Qkv.
Import Q3M Q4Y Qaf3.
Import QZr QEp QaiO Qnb Qai8 QhZ QHG.
Import Qv1 QalK Qamo.
Import QSM QdE.
Import QabE Q1l Qar8 QPd.

Import QayM Qrc Q0T QaAX.
Import QaKZ.

Import QLM QQp QalW QZY Q1s.
Import Qazo QawV Qav4.
Import Qqp.
Import QbA QbY Qh2 QyI Qid QWb QPK QdK QVX Qw4 QvI QGs Qqw QU8 QWc QNp QWd QIF QfF QSp QWe Qdg QuM QeM Qb8 Qrg Qnn QMN QbH Qhj Qdq QEm Qou QjZ QTF Qlr QPJ QTO Qhw Qb6 Qe3 Qfg QSQ QT4 QTP Qrm QFW QVY Qqg Qag QOG QHh QVA QSq QiB Qxy QP0 QRl Qfq QeB QfV QfN QaL Qdx Qce Qea Qeo Qch QcL Qbh Qc8 QcK Qcl ProtectedGlobal Qfa Qbm QbN QeG Qaj QbJ Qew Qfc QcI QdX Qbq Qa0 Qa5 Qan QbR QcH QdF Qdl QcF Qcr QdP Qb9 QdA Qat QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qax Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qgs Qf9 Qfz QgH Qb1 Qgv Qgk QgD QfQ QgE QgI Qgw QeQ Qgr QeI Qet Qd3 QdC Qe2 QcO Qey Qgx Qil Qe8 QcB QcX Qia Qi9 Qa8 QfB QiP Qk8 QWl QWW QXy QYp QBA Ql9 QKO QJ8 Qlq QzZ Qtb Qpx Qio Qby Qfu QX7 QaB Qcc QaM QbP QaC QfY QeZ QcD QaI Qbs Qjc Qf0 Qgc QfE QjC Qj9 Qka QhE Qe7 Qcf QcE QcS QjE Qg4 Qib Qfp QhO Qg3 QeN Qkb Qg2 QdS QjQ Qke Qeb Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5 Qlk QmO QkO Qj1 Qva Qi7 QtV Qo0 Qre QYx Qht.

Import Qbv.
Import Qa1.
Import QaV.
Import Qak.
Import Qav.
Import QaA.


Import Qfx.

Import Qcb.

Import QfL.
Import QCf.



Import QLP.
Import QUz.
Import QcR.
Import QVH.
Import QVq.
Import Qn3.
Import QPj.
Import QWn.
Import QSe.
Import QIb QWo.
Import Qpv QVZ.
Import QUX.
Import QMI.

Import QWS.

Import QRJ QRC QVT QHg.
Import QXe QWR Qhe QXG.
Import QS3 QdY QtO Qao Qcj Qab QaP QaY QdW Qdr Qcw Qnz Qac QMb Qbx Qcz Qbc QcV.
Import Qku QfU Qbe QaG.
Import Qsm QT Qah QU QbZ Qap QQ Qaf QJ QN Qdi Qi8 Qau.
Import Qys Qar Qam Qcq QbI QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx Qm9 Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QmJ QbT Qbd QhY Qae Qlf QtA Qsx QaN Qcx QxD Qsp QXH QXV QjM Qbr.
Import QWG.
Import QdH QoF QK3.
Import QUr QWX Qd1 Qh3 Qbi.
Import QcM QTq QqH QbW Qis QjX Qj7 Qdf Qd7 QgA Qds QbK Qgy QXD Qfk QLK QMo QXz QRh.
Import Qgo QKf QLL QCl QVO QZt QZO Q0m.
Import QEh Qrj Q0C QpC QhU QrE QeF QcA Qlg QiM Qdu QaX Qp3 Qho.
Import QTf.
Import Qayi Qmn Qo1 QHp QlW Qd4 QVr QaS QaK.

Import Qsj Qaa3.
Import QacA.
Import Qmd QRe QNJ QJW QuK QdN QIf Qc4 QFG QH7 QnA QJC QcC Qb4 Qqu QlZ Qdz QOU.
Import Qta Qaq1 QaoE QDj Qfm QLa Qam9 Q2R QP4 Qanu Qs0 Qah8.

Import QTf Qax3 QauW QaE Qb2.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb4 Qqu QlZ QcC QbZ QtO QEO QmF QY Qad Qae QdW Qay.
Import Qta QhZ Qarw Qax2 QHa.


Import Qi8 QEO QtO Qsm QH7.
Import QZs Qale.
Import Qdx Qea Qeo Qch QcL Qc8.
Import Qbb Qfa QbN QeG Qa1.
Import QbJ Qfc QcI QdX Qbq Qa5.
Import Qdl QcF Qcr.
Import Qat Qaj QdZ Qdd.
Import QcN QeK QdV Qbm Qex Qfj Qfl Qbc Qcp Qag.
Import Qfs Qa0 Q1F.
Import Qfz QdW.
Import Qc4.
Import QcV Q6L QMb QcC.
Import QaAh Qao5 QaEY QlZ.

Import QapE.
Import QaN9.

Import QaRS.

Import QaRT.
Import Qak4.
Import QaO6 QaKr Qgk QacN Qba.
Import QaQT QaQS.

Import QaoB.
Import Qcs QaB QXl QaHk.
Import QmF QHa QaLo QaMC QaIN.
Import QaGV QapN.
Import QaNm QaJZ.
Import Qq4 QaRU QTf.


Import Qew Qga Qbr QaV.

Import Qjd Qb0 QY.
Import Qbi Qh3 Qd1 QaX.

Import QaNi.
Import QbI.
Import QdO.
Import Qdu Qaz QiB QaG.
Import QU QaY Qcz Qau QbF Qak.
Import QMN.
Import QPj QdY Qys Qh2.
Import QS3 Qbr5.
Import Qbr6.
Import Qe8 QgZ Qoi Qbh.
Import QbG Qbo.
Import QcB.
Import Qcx Qne Ql6 QnQ.
Import Qan Qjl Qjs Qay.
Import Qaa Qrs QGp QhO QuT Qn0.
Import QmK Qie QcH.
Import QBt Qao QbU Qjr Qcl.
Import QdF.
Import Qfh Qc9 Qlx.
Import Qce QcK QhL Qfo.
Import QaN1 QayW QyO QzB Qcg Qgh QgV QbR Qbjy Qbmn Qauq.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qb2 QJH QEV QkP QJ QaP Qac QdA QaI QQ QG QN QT Qaf Qab Qae QcM Qbv Qdr QaN Qpt Qi9 QHm.
Import Qa2 Qa3 Qbw QaJ QaH QiP Qgo.
Import QaId QaJA QaAw Qalb QabE QLq QacA.
Import Q4Y.
Import QbZ.
Import Qlg Qho Qar Qad QaLZ QbgD Qbiy.
Import QaJY QcR Qeu QatL QaA QKJ QaaE Qla QaE QLa QapO Qanu QP4 QaEG QhQ QDj QbAD QbAE.
Import QaLB Qbgt.
Import Qajo QbcL QbeD QaOu QbeE Qbix.
Import QhZ Qbgs Qta Qarw Qb1 QdN Qid QbY QbA Qam QZ Qap QcJ Qcb QjM ProtectedGlobal QZS QhY Qhe.
Import Qaq1 QaoE QaEu Qaj4 QaJX.
Import Qa9 Qah8 Qsj Q2R Qqu.
Import QVk QS7 QEh Qs0 Qmd Qxw QOU Qkv Qblf QauX.
Import Qbw8.
Import Qax Qdy Qai Qiy Qav QgS QaL Qub QKr QaKt QbbQ QdK Qbmm Qbfl QbbP Qbu3 QoB QaAK Qazu QqA Qaak QaD.
Import Qa7L Qa7M QaZY QbgE QbtT Qbiz QbcM.
Import Qah Qa3F QaXe Qaqq QbeF Qbxf.


Import QbgH QbEE QbI7 QawY QPx QbNR.
Import QakC QahM Qbyk QyO Qar QaH QwW QatO Qjd QaN QGG Qau6 QbF6 QbBW Qgo Qazu QajU QboK.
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
Import QkS QFq QuS QFA.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz Qak1 Qalg QawY QbiE.
Import QaF QaO QJ QgT QaJ QakC Qef Qjd Qa2 QaD Qar QaH QIp QaE Qg2 Qat QY.
Import Qapz Qavl Qaqq Qa6y QbeL.
Import QbZ Qawv QbiA QbW QRr Qad Qav Qa3.


Import Qa9 QJ Qay QQ Qaa QaKt Qa3F QauX Qub QbgH.
Open Scope N_scope.
Import Qbn2.
Import Qawy QFA QaTk QaYH QbJj QbTB QbAR.
Import QbTC Qa6x QbEO QbZH Qb0 Qdt QL2 QawY QakC QbTI.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation checkbody:=(function_body guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
 
Theorem exit_records (start caller z:St)v ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
prior_withdrawal_catalog caller bo arr pl rows n bs cell ->access_list_ready_band caller bs low arr ->
evaluate(listbody,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->
exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\table_count z tab(layout_capacity 24) /\exists h,named_records z h tab.
Proof.
intros Ms Bs At Mc Cat Ready Run;set(en:=set_locals ls(dec_clock caller))in *.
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
refine(list_exit_records X Y start en z v hq acc grows R out Q parts records zones bs r8 r24 Ms Bs At _ _ Gb ltac:(lia) Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24 Run).
- exact(builder_ready_frame X caller en hq acc grows R out Q eq_refl Rd).
- exact(with_catalog_frame X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
Qed.
 
Definition key_rows:N:=Eval vm_compute in layout_capacity 32.
Lemma key_table_rows {F}(s:state 64 F)h r:mapped s ->truncate_row s h r ->table_bytes r=32 ->table_count s(Qar.table_address r)key_rows.
Proof.
intros M(Ready & _)B;pose proof(instance_count s h r M Ready)as Cnt;refine(count_weaken _ _ _ _ _ Cnt).
destruct Ready as(_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _)).
pose proof Lay as(_ & _ & _ & _ & Wide & _);rewrite B in Wide.
change key_rows with((2952790016-2701131776-88)/(32+40)-1);unfold layout_capacity;apply N.sub_le_mono_r;apply N.div_le_compat_l;lia.
Qed.






Lemma check_after_records {F}(y caller:state 64 F)site args:lreach list_site y site caller ->calls_here site check_name args ->
exists ll lt body v z,QJ.entry_call y(strlit "build_block_access_list_rlp")[]body ll lt /\
evaluate(body,set_locals ll(dec_clock y))=(Some(panSem.Return v),z) /\globals caller=globals z /\memory caller=memory z /\memaddrs caller=memaddrs z /\be caller=be z.
Proof.
intros L Here;destruct check_shapes as((k & sh & E) & (xs & C) & No & _);rewrite E in L.
destruct(QauX.lreach_first _ _ _ _ L)as[(-> & _)|(r & u & Step & Rest)].
{ destruct Here as(Bad & _);discriminate Bad. }
inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 Run1 S1 S2];subst.
assert(caller=set_var k v1(set_locals(locals y)u1))as ->.
{ destruct(QauX.lreach_seq _ _ _ _ _ _ _ Rest Here)as[A|(t & _ & A)].
- rewrite C in A;destruct(QauX.lreach_first _ _ _ _ A)as[(_ & ->)|(r2 & u2 & Bad & _)];[reflexivity|inversion Bad].
- pose proof(QauX.mentions_site _ _ _ _ _ _ A Here)as Yes;rewrite No in Yes;discriminate Yes. }
eexists ll,_,bd,v1,u1;split;[exact Enter1|split;[exact Run1|split;[reflexivity|split;[reflexivity|split;reflexivity]]]].
Qed.
End QbEP.

Module Qbxn.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft QY.
Import QaEU QkD QanL QdG Qm5 Qjt QgT.
Import QEW Qdt Qhf QqM Qpz Qi1 Qgz Qj2.
Import QbqZ QcP Qdw QlC Qfi.
Import QaZ Qcs Qaq.
Import Qpw Qa8 QgY QZ Qc0 Qa6.
Import QhI Qa1o.
Import QbJA Qkl QfW QaUe.
Open Scope N_scope.
Local Opaque guest_table evaluate source_work.
 
Theorem valid_membership_work {F} (s t:state 64 F) tab nodes root live tag size ret k price:
mapped s -> has_word s (strlit "t") tab -> leaf_table_slot s tab 0 (n2w size) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 56 root ->
(root<>n2w 0 ->ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root) -> size+32<dimword 64 ->
membership_price size root=Some price -> evaluate(function_body guestFn_htab_has,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_has) s=Some k -> k<=price.
Proof.
intros M T Len Nodes Root Tree Fit Quote E W;unfold membership_price in Quote;destruct (compare_length_price size) as [p|] eqn:P;try discriminate Quote.
change (Some(3+lookup_table_price root (size*8)+(31+p))=Some price) in Quote.
rewrite has_shape in E,W;destruct (returned_bind_grade _ _ _ _ _ _ _ _ _ E W) as
(vs & b & ls & sh & rv & z & fin & j & h & Args & L & Call & J & Tail & H & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;destruct (FLOOKUP(locals s)(strlit "key"));try discriminate Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Price:j<=lookup_table_price root (size*8)).
{ eapply (lookup_table_at entry tab (n2w size) nodes root live tag (size*8) M eq_refl);[| | |exact Call|discriminate|exact J].
- intros off w [[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- exact Tree.
- rewrite w2n_n2w,N.mod_small by lia;lia. }
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set (cont:=st) in * end.
assert (Eq:cont=set_clock (clock cont) (set_var(strlit "leaf") rv s)) by (apply recover_clock;[reflexivity|exact Frame]).
assert (T0:has_word cont (strlit "t") tab) by (unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof(has_tail_work cont fin tab size ret h p (mapped_preserved _ entry _ _ Call M) T0 ltac:(rewrite Eq;exact Len) Fit P Tail H).
change (3+(j+h)<=price);assert (price=3+lookup_table_price root (size*8)+(31+p)) by congruence;lia.
Qed.

Definition key_member_cost:N:=Eval vm_compute in match membership_price 32(n2w 1)with Some p=>p|None=>0 end.
Lemma key_member_quote (root:word 64):exists p,membership_price 32 root=Some p /\p<=key_member_cost.
Proof.
assert(C:exists c,compare_length_price 32=Some c)by(vm_compute;eexists;reflexivity).
destruct C as(c & C);unfold membership_price;rewrite C;eexists;split;[reflexivity|].
assert(Top:3+lookup_table_price(n2w 1)(32*8)+(31+c)<=key_member_cost).
{ vm_compute in C;injection C as <-;vm_compute;discriminate. }
refine(N.le_trans _ _ _ _ Top);unfold lookup_table_price,lookup_loop_price.
change(bool_decide((n2w 1:word 64)=n2w 0))with false;destruct(bool_decide(root=n2w 0));unfold leaf_width_price;lia.
Qed.
End Qbxn.

Module QbTJ.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG QdG QcG QyH Qyj QaKf Q76 QaRe Qawy QaPo QaSj Qa1i Qa6x QbcR QaTk.
Import QbbQ QJ QdK Q4N.

Import QBu QrX Qsc Qwz.
Open Scope N_scope.

Import QbAR QbTI Qbxn QfW QaD.
Local Opaque evaluate guest_table source_work.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition quick_table (w:world) (t:word 64):Prop:=forall F (s:state 64 F),mapped s ->world_is s w ->exists nodes root live tag,
leaf_table_slot s t 0 (n2w 32) /\leaf_table_slot s t 40 nodes /\leaf_table_slot s t 56 root /\(root<>n2w 0 ->ordered_nodes s nodes (n2w 32*n2w 8)%w live tag /\live root).
Definition has_quick:spec:=fun vs w kx kr=>(forall k,k<=has_cost ->kx k) /\forall v k,k<=has_cost ->(match vs with [panSem.Val (Word t);_]=>quick_table w t ->k<=key_member_cost|_=>True end) ->kr v w k.
Lemma has_quick_ok F:@spec_ok F (strlit "htab_has") has_quick.
Proof.
assert(D:FLOOKUP guest_table (strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_has,One))) by (vm_compute;reflexivity).
pose proof(check_table_ok F (strlit "htab_has") (quiet has_cost) ltac:(reflexivity)) as Q.
intros ps body sh D' s w vs kx kr M W L Sh [Hx Hr] r t k E Nt K.
pose proof D' as D2;rewrite D in D2;injection D2 as <- <- <-.
destruct vs as [|v0 [|v1 [|? ?]]];try discriminate Sh.
pose proof(Q _ _ _ D' s w [v0;v1] (fun k0=>k0<=has_cost) (fun v2 w2 k0=>w2=w /\k0<=has_cost) M W L Sh (conj (fun k0 H=>H) (fun v2 k0 H=>conj eq_refl H)) r t k E Nt K) as G.
destruct r as [[]|];try exact(Hx k G).
destruct G as (w' & Wt & -> & Le);exists w;split;[exact Wt|apply Hr;[exact Le|]].
destruct v0 as [[t0]|?|? ?];try exact I.
intro Qt;destruct(Qt F s M W) as (nodes & root & live & tag & S0 & S40 & S56 & Tree).
destruct(key_member_quote root) as (p & Price & Lp);refine(N.le_trans _ _ _ _ Lp).
refine(valid_membership_work s t t0 nodes root live tag 32 _ k p M _ S0 S40 S56 Tree ltac:(vm_compute;reflexivity) Price E K).
unfold has_word;rewrite L;vm_compute;reflexivity.
Qed.
Definition quick_check_table:specs:=[(strlit "htab_item",item_named);(strlit "htab_has",has_quick);(strlit "udiv",cost_only divide_cost)].
Lemma quick_check_table_ok F:@QuS.specs_ok F quick_check_table.
Proof.
pose proof(check_table_ok F) as T;unfold quick_check_table;tables.
- exact(item_named_ok F).
- exact(has_quick_ok F).
- exact(T (strlit "udiv") (cost_only divide_cost) ltac:(reflexivity)).
Qed.
Definition quick_check_round:N:=Eval vm_compute in key_member_cost+2812.
Ltac row_fact R:=match goal with N:names _ [panSem.Val (Word _);panSem.Val (Word ?i)] (panSem.RStruct [panSem.Val (Word ?x);_;_]),Z:(if word_cmp NotEqual ?x (n2w 0) then _ else _)<>_ |- _=>
let Nz:=fresh "Nz" in assert(Nz:x<>n2w 0) by(let Q:=fresh in intro Q;rewrite Q in Z;apply Z;reflexivity);
let Lt:=fresh "Lt" in let Eq:=fresh "Eq" in destruct(N Nz) as [Lt Eq];try rewrite Eq in *;apply(R i Lt);assumption end.
Ltac quick_cwalk:=repeat first [match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota | |- item_named _ _ _ _=>unfold item_named;cbv beta iota | |- has_quick _ _ _ _=>unfold has_quick;cbv beta iota end|progress lwalk].
Ltac quick_show_check:=cbv beta iota zeta delta [check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit function_body panLang.body].
Theorem quick_slots_check n lim (sr sc:word 64) ad s i cap (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->quick_table w sc ->short lim (word_at w (sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+has_cost+quick_check_round*(lim+1) ->kx k) ->
(forall (j it':word 64) k,k<=h+10+quick_check_round*(lim+1) ->kn (slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) (ValWord sc) ad s i cap (ValWord it') g) w k) ->
goes quick_check_table (Nat.add 20 n) (inner 0 (check_loop 0)) (slot_env (ValWord (n2w 0)) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) (ValWord sc) ad s i cap (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap Qt Sh Ha Hx Hn;quick_show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env (ValWord j) (ValWord (word_at w (sr+n2w 24)%w)) (ValWord sr) (ValWord sc) ad s i cap (ValWord it') g /\
rowed (word_at w (sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+quick_check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,quick_check_table;reduce.
split;[apply Hx;unfold after,quick_check_round in *;lia|split;intro G].
+ destruct(Qawy.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
quick_cwalk;repeat match goal with H:quick_table _ _ ->_ |- _=>specialize(H Qt) end;try solve[apply Hx;unfold after,quick_check_round,key_member_cost,has_cost in *;lia].
all:try reflexivity.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R) as (N1 & N2 & N3) end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,quick_check_round,key_member_cost in *;lia]]].
+ apply Hn;unfold after,quick_check_round in *;lia.
Qed.

 
Definition quick_account_check (sub:N):N:=200+quick_check_round*(sub+1).
 
Definition rows_ready (w:world) (t:word 64) (sub:N):Prop:=forall o,w2n o<w2n (word_at w (t+n2w 24)%w) ->ordinaryDomain (named_value w t o+n2w 0)%w ->ordinaryDomain (named_value w t o+n2w 8)%w ->
quick_table w (word_at w (named_value w t o+n2w 0)%w) /\short sub (word_at w (word_at w (named_value w t o+n2w 8)+n2w 24)%w).
Theorem quick_accounts_check n lim sub (t:word 64) (it:word 64) g w a (kx:N ->Prop) kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w (strlit "bal_accounts")=Some (ValWord t) ->
short lim (word_at w (t+n2w 24)%w) ->rows_ready w t sub ->a<=h ->
(forall k,k<=h+10+has_cost+quick_account_check sub*(lim+1) ->kx k) ->
(forall (i it':word 64) k,k<=h+10+quick_account_check sub*(lim+1) ->kn (accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g) w k) ->
goes quick_check_table (Nat.add 60 n) (check_loop 0) (accounts_env (ValWord (n2w 0)) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it) g) w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;quick_show_check;cbn [Nat.add].
apply(open_loop (fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env (ValWord i) (ValWord (word_at w (t+n2w 24)%w)) (ValWord it') g /\
rowed (word_at w (t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+quick_account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0 (-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,quick_check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:quick_account_check sub*(lim+1)=quick_account_check sub*lim+quick_account_check sub) by lia.
assert(Mono:quick_account_check sub*w2n i<=quick_account_check sub*lim) by (apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(Qawy.signed_true i _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
assert(Mono1:quick_account_check sub*(w2n i+1)<=quick_account_check sub*lim+quick_account_check sub) by lia.
quick_cwalk.
all:try solve[apply Hx;unfold after,quick_account_check in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:row_read _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R) as (N1 & N2 & N3) end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold quick_account_check in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply quick_slots_check with (lim:=sub) (h:=a1);[exact CapS|match goal with |- quick_table _ _=>row_fact ShS end|row_fact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,quick_account_check in *;lia|] end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
quick_cwalk.
all:try solve[apply Hx;unfold after,quick_account_check in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold quick_account_check in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
 
Definition quick_check_cap (lim sub:N):N:=5000+has_cost+quick_account_check sub*(lim+1).
Theorem quick_check_goes lim sub g w (kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->(forall t:word 64,wg w (strlit "bal_accounts")=Some (ValWord t) ->rows_ready w t sub) ->(forall k,k<=quick_check_cap lim sub ->kx k) ->
goes quick_check_table 100 (function_body guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
quick_cwalk.
all:try solve[apply Hx;unfold after,quick_check_cap in *;lia].
match goal with E:wg w _=Some (panSem.Val (Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply quick_accounts_check with (lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact(ShS t E)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,quick_check_cap in *;lia|] end.
intros i it2 k2 Hk2;unfold accounts_env,quick_check_table;reduce.
quick_cwalk.
all:solve[apply Hx;unfold after,quick_check_cap,divide_cost in *;lia].
Qed.
End QbTJ.

Module QbN7.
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
Import QJg Qb1 QT QbZ Qai QJ QeF Qaa QN QG Qkv.
Import words.
Import Q0G QG Q4G Qns Qoj Qbb Qah QQ Qaf QJ QN QT QU.
Import Qkv Qakf Qaak QqA.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav QY Qat QdZ Qap Qdd.
Import QcN QeK QdV Qex Qfj Qc9 Qfl Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import Qgp Qgi Qc2 QfX QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb4.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import QeI.
Import QbZ Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbH Qam.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqO QqB Qr2 Qb6.
Import QYZ QYJ Qfy QsV.
Import QZx QLs QGr QJT QKY Qvx QcU.
Import Qk3 QFk Q83 Q2e Qr5 QmD QuB.
Import Qaaj Q0w QeA Qeq QoP QH5.
Import QrO QYs QzF Qh0 Qd2 QGq Qe0 Qbz.
Import QPI.
Import Q9L QiI QtC Qca QhF Qa7.
Import QAh Qpj QgC Qbg QaW QaK.
Import Q6e.
Import QaiX QajE QgK Qct.
Import Q7w Qaau Qabt QdM QN3 Qd6.
Import Qajd.
Import Qaij.
Import Q9M.
Import QakK.
Import QGR Qcu.
Import Qaje Qm8.
Import QajF.
Import Qaq QRH.
Import Qad3.

Import QEQ Q2I.

Import Qmz QaiH QRS Qco Qjp Q2d QfC QUv.
Import Qakd.
Import QsI Qai2 Qk4 QbL QbS.
Import Qakj QB4.
Import Qakk QkY.
Import QadG.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import QaG QbG Qbo.
Import Q7x Qcn Qbl Q4v QRK QbZ QdH Qas Qh1 Qeu Qpx.
Import QoF.
Import QZ6 Q6t Qact.
Import QadZ Qxb Qcf.
Import QadH.
Import Qa9 QaI QgN QhD Q8y QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsN Qfd QrT QWJ.
Import Qaal Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1B.
Import Q55 QadI Q0Z.

Import Q5m.
Import QagB.
Import QrJ Qri.
Import QajT.
Import Q1a.
Import QbX QeW.
Import Qck.
Import QgG QeP.
Import QkN.
Import QaM QbD Qa6 Qfe QgO Qlo Qm2 Qa8 Qna.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn1.
Import Qei.
Import Qaju.
Import QaiU Qoc Qgc.
Import QNm.

Import QoS Qdk Qfb.
Import Q6O.

Import QaB QbQ QaT QfG Qci QgY.
Import QnC.
Import Qkk Qih.
Import Qgb QSu.
Import QSC Qcc.
Import Qem Qer.
Import QwI Qcs.
Import Qac9.
Import Qu0 QUl Qv5 QRZ Qjn Qyr Qev.
Import Qg8.
Import QbE Qi6 QdT.
Import QajR.
Import Qft.
Import Qbs QpO.
Import Q1n Q8w.

Import Qvw.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QQf QdG QgF.
Import QoK.
Import Qu1 Qns.
Import QagT Qajt QsU.
Import QakF Qajb QNU QN4.
Import QMp QWY.
Import Qpc.
Import Qc6 Q7u.

Import Qafa.
Import QAl QTV.
Import QEj QadD.
Import QhT.
Import Qaig Qoj.
Import Qakl QIO QaiW QakL QakM QakN QFo.
Import QsO QhN.
Import QrY Qrv Qnq QkX.
Import QJa Qcb QhY Qhe.
Import QLr.
Import QWC.
Import Q7i.
Import QaeD.
Import QEt QaZ Qnt.
Import QIt Qahd QagS.
Import Qf0 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajc.
Import Q81 QcC QJ0 Qaat.
Import Qe4.
Import QabR.
Import Qaa8.
Import Qado.
Import Qs2 Qqk.
Import Qahe Q3S.
Import QaiF Qad2 QIN.
Import Qw0 Qaag Qlx QafO.
Import Qh8 QjB.
Import QaiV.
Import Qakc QU6.
Import QakE.
Import QXl.
Import QeU QkT QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkm Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 QeC.
Import Qj5.
Import QiY QlD Qkn QeR QdQ.
Import QkU.
Import Ql4 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlY QlS.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Import QlO Qmm QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QjY Qmq.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qiu Qkt.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe8 QgZ.
Import Qne Ql6 QnQ.
Import Qrs QhO Qgh QuT Qn0.
Import QmK.
Import Qq4 QrI.

Import Qj6 QcX Qes.
Import QEB Qy8 QiU QpE.
Import QGd QDl QvW.
Import QFQ QE9 Qkd.
Import QF0.

Import Qi8.
Import QvR.
Import QWL.
Import QfY Qdg.
Import Qjc.

Import QjC Qj9 Qka QhE Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfp.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qke Qeb Qgf.
Import QiK QjN.
Import Qkg Qkh.
Import QjS Qej.
Import QcQ Qdt.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qi7.


Import Qnn.
Import QzK.
Import QFj.
Import Qil Qe3 Qfg Qia.
Import Qajw Qaka.
Import Qakb.

Import QaP QK0 QFN.
Import Qaw QkG QmJ QhR Qas QY QHz QGr QbZ QbJ Qay Qbg QaE QI1 QCj Qde QkB Qano QeF Qam8 QLs Qam Qar Qlf Qaz QJT QKY Qbk QbW Qxb Qdn.
Import QcA.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdd.
Import Qac.
Import Qcd.
Import QaR.
Import Qbd.
Import QbI.
Import Qbn QHn Ql5 Qhk QmV QmX QCX Qbx.
Import QqB Qr2 Qb6.
Import Qfy QsV.
Import Qvx QcU.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import Qbn QU.
Import Qa0.

Import Qbq.
Import Qi8 Qaz.
Import QcU.
Import Qhk QcC.
Import QbI Qcd QaY QvR QqB.
Import Qb6.
Import Qfy.
Import Qou.
Import Qbx.
Import Ql5.
Import Qx5 Qhw.
Import QaP QK0 Qanp Qaj5.
Import Qaaw Q1i Qalj Qan7.
Import Qaw Qky QkG QhR Qxk QY QiI QrO Qbg QAh QaD QQ QaS Qd2 Qeq Qk3 Qab Qbz Qh0 Qe0 QJ Qac Qag QVV Q34 Qcn QeA Qaa QN Qad Qbk Qdn.
Import Base.
Import Qav Q34 Qarv QhF.
Import QkG Qb7 Qxk Qas Qjp QY QiI Qap Qbg QAh QaL Qu0 Qa7 QRH Qeq Qk3 Qaf Qde QeA Qar Qaz Qbs Qae.
Import QU QaC Qaj QaI QaO QaF QgC QtC Qca Qbz QaY QVV Qbk QgG Qd2 QrO Qh0 QgN QRS Qar9 QarT QarU QasK.
Import Qaw Qky QhR QT QZ QbL QaK Qak Qmz QbS QUv QQ QaS Qul Qab Qai Qar7 QfC QWA QJ Qac Qapx Qcn Qapd Qco Qaa QN QG Qjy Qad Qdn.
Import HostMemory.
Import pan_commonProps.
Import Qky QhR QFm Qasw Qcn.
Import Qbx Qeu Qasv Qasa.
Import QbX.
Import QUh Qaty QN8.
Import QWC QK0.
Import Q1a.
Import Qcw Qby Qio QiB.
Import QdC QjV QJg QJS Qet Qkv QcV Qahi Qdd QJh.
Import Ql9 QKO QJ8 Qds Qbj.
Import QJc QpC QhU.


Import QahK.
Import QahL.
Import QHT Qrx.
Import Q1Z.
Import QO1.
Import QY4.
Import QOm.
Import QbK.
Import Q8I.
Import Q1k.
Import Qgy.
Import QP3 QoO Qh6 QbW QFP.
Import QXv.
Import Q8J.
Import Q8p Qag6 Q70 Q7n.
Import QgL.
Import Qsh.
Import QnJ Qaet.
Import Qahq QMD.
Import Qag7.
Import Qago.
Import Q9m QaN.
Import QagN.
Import Q9b.
Import QagM.
Import Q9a QagL.
Import Q6X.
Import Qace Qahr Q3F.
Import Qus.
Import Qua.
Import QvN.
Import QqC.
Import Q0T Qd4.
Import Qo1.
Import QlW.
Import Qaw Qdc Qiz Q17 QbF Qas Qd9 QbZ QkB QeF QNL QXL Qadi QN9 Quf Qm0 QIK QhQ Qqm QrU QqS QdB QdE QeA Qkf QbA Qdp.
Import Q0o QrQ QXh QR5 QMs Qbl QdJ.
Import QDc QaH.
Import Qqs.
Import QRw.
Import Qae2 Qrz Qis.
Import Qaev QaeO QafL Qaeu.
Import Qdf Qsi Qkz QcQ.
Import Qac5 Qagp.
Import Qw9.

Import Q3L.
Import QHq.
Import Q90 QYo QqY.
Import QabY Q4m Qam.
Import Qaab.
Import Qahs QaaJ.
Import Qaei.
Import Qaew.
Import Qagq.
Import QHp Qac4 QNx QOg.
Import Qacf Qdn.
Import Q4L.
Import Qlq Qj7 Qae3.
Import QO2 QMA Qpr QKo QFn Qaht.
Import Qaeh.
Import QpN QcA.
Import QauH QSs Qmn QTz Qady QDU QQp Qabg.
Import Q2o QNB Qalp Q4l QC4 QIx Qvy Qsd.

Import Qwa.

Import QGR QqV QGm Qwv Qu0 QgC QgN QKw.
Import QpP QEs.
Import Qbp QmR.
Import Q4K.
Import QnL QFC QpQ.
Import QGT.
Import QgG.

Import QI6.
Import Q3u.
Import Q3Z QYy QhF QSx.
Import Qrw QCk.

Import QHY Qym Q1h Q28 Qrf QaE Qa7 Q0j Qhr Qaz Qbv QUF.
Import Qp6 Q3g QOu QQU Qb6.
Import QKU QWa.




Import QQY QLN.
Import QeL Q6w Q3q Q5O QoU QeJ Q5y Qco Qoe.

Import Qo9 Qa9.
Import QUE QSz QrK.
Import QsT Qcj.
Import QeX QN1.
Import QqP Q1C.
Import Q6z.
Import QEy.
Import Q0K Qjx QiV QtU Qq3 QTQ Q0y Q3r Q3s Q3t Q3f Q4g Qr3 QqF Qlv Qg9 Qdb QaG Qa4 Qki SiteEm.
Import QKu QGY Q5B Q5S Q59 Q6k Q6y.
Import Qyc.
Import QHy QHS QMm QL8 Qpm QoS QpK.
Import QFy.
Import QXo Qmz QLd.

Import Qx9.
Import QT3.
Import QUd.
Import QNF.

Import QcZ.
Import Q8B QOO.


Import QB3.
Import Qok QsI.
Import QrZ QfH Qlu QwD.
Import QCT.
Import QHM Qv7.
Import QqU Qjy QFx.

Import QCU QJB.
Import QWy Qj4 QE5 QYu QNT Q2G QPq Qv4 QRY QhV QPz.
Import Q62 QjF QrS Qks.
Import QTo Q2m Q63 Q6x Q6S QLS Q6T Q64.

Import Q0N.

Import Q9S QH9.
Import QVS.
Import QOe.
Import Q3v Q0O Q7k.

Import QB8 QzB QnN Qxx QxB QjI QUp QaaB Qaam Qaan QAz Qqi Q9T QlN Qoo Qow QoB QyO QgS Qdk.
Import QaaC.
Import Qjz QEA Qxq.

Import QQO Qeq QPL QRV QPg QdO QhK Qev QkW Qe0 QCG Qvn Qp2 Qn2 Qpf QPM Q2M QBN QtR QBM QIy QnT QuN QBy QmH QF1 QGk.
Import Q2A QCx Qff.
Import QkC.

Import Ql1 Qfb Qtw Qec QX6 QdL QAJ Qqz.
Import Qy3.
Import Qpk QuQ.
Import QFr QvL Qs5 Qj8 Qnw.
Import QEw.
Import Qlm Qng QBi QyT Qm3 Qmg QgB.
Import QD5 Qli Qhx QtE Qq0 QrA Qvi.
Import QvQ QrL QrR.



Import Qmy.


Import QgO.


Import QlX Qcm.
Import QwA QjA QbG Qnd.
Import Qc1.
Import QId QI0 QdM Qt8 QjJ QaK QeO.
Import QED QNX Qvv Q3d QMM Qmt QjL Qfr.
Import QqX Qg1 Qd8 QdU QbC Qmc Qyn.
Import QK9.
Import QNE QtN QsD Qny Q3U Ql7.
Import QIL Qnu QZl.
Import Q5N QK4 Q5p QP9 QLQ Qwe QMT Q5w Qvg Qug.
Import QgK QRE.
Import QpV QPC Q5x Qf1 QZy.

Import QEv.
Import Qm8.
Import Qqj Qg0.
Import QhG Qq2 QuC.
Import Qkd Qhf.
Import Qo2 Qrr QmZ QrD.
Import Qll Qr1 Qb7 Qcc QuJ Qk1 Qbz Qa5 Qbs Qcv Qem QlT.
Import Qth.
Import Qu7 Qvu QvH Qft Qg8 Qjn QbL Qqe QbS.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qca.
Import Qqv Qko Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.

Import Qzq QmY Qjo.
Import Qur Qp7 QmM Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import QJp.
Import Quz.
Import QgQ Qb3.

Import QxI.
Import QeW QoA.
Import Qab.
Import QoZ QS8 Qxl QE4 QzI QKW.
Import QGP QwY Qb4 QEJ QtM QWv QJz.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Import QYE Qyj.
Import QZw Q0g QJy QPy Qao.
Import QgF QZC Q0E QOy QIW.
Import QpO QrM QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeP Qob QL9 QKQ.
Import Qdm Qf4 Qxp QIs QtW.
Import Qx7 Q0h.
Import QeS.


Import Q8u Qh8 Ql6 Qd6 QsG.
Import Qbo QOb QcM Q1z.

Import QeU QkT QdS QbV.

Import Qhn QjG Qiv.
Import Qkm Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 QeC.
Import Qgb Qj5.
Import QiY QlD Qkn QeR QdQ.
Import QkU.
Import Qgt Qig Qd0 Qci QjD Qag Qjh.

Import Qer QlY QlS Qld.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import QkZ Qlz QmC QlV QaL QjY Qmq.
Import Qbc Qap Qie QbU Qiu Qkt QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QcB Qcx.
Import Qe8 QnX Qiy QlR Qtt QlA Qih QbP QnS Qah.
Import Qoa Qsa Qsr QiJ QaP QgZ.
Import QbM.
Import QsZ Qsl QbN.
Import QtG Quh QuP.
Import QgR Qbn Qda.
Import Qn4.
Import QlF QaM QcY.
Import QkH Qhz QoD Qfn QhX.
Import Qvw Qe5 QxR.
Import MessageFields QgP.
Import QFZ Qi3.
Import Qzn QqD.

Import QOI.
Import Qaf.
Import Qay Qbm.
Import QFK QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJK.
Import Qd2 QaS.
Import QOk Qck.
Import QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj QaC QaI.
Import QaF QaO QhC QaT QaD QY Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QjU Q8P QSd QiC.
Import QG9 Qcs.
Import Qe6 Qac.
Import Qc5 QLk QaZ.
Import Qbf QmT.
Import QJ Qaa QbQ Qba.
Import QAR.
Import Qai QaY Qax.
Import QFI QXI Qdy QeD QiO.
Import QB4.
Import QkF QLm.
Import QLu QGa QEl QsJ QrG.
Import QMe QJi Qct.
Import QuL QCm QAa.
Import QKv QkY QbE QdT.
Import QIz QFE Qjw Qm1 QEx.
Import Q88 QE1 QH1 Qxu QMU QyC Qwi QNh.

Import Q9U Qmj Qss.
Import Qcu Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w.
Import QJ1 Qaj QNH Qt3 Q5M Q5v.
Import Qsw.
Import QaQ QeH Qhl QpZ Qbk Qlj QaU.
Import QiE QxP QpI Q9l QJQ QiN Qnk Qi0 QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDm QE6 Qm7 QcX Qa8 QES Qa6 Qj6.
Import Qa1 QhS QPY QSc QSv.
Import Q84 QLc Quq.

Import BBPc QwG Quq QpI QiE.
Import QOO Qxu Qdy QeD.

Import QPm QaaD.
Import BBJump Qabf QxP.
Import BBSwap Qaby.
Import QP1 QabW Qsw.
Import QQb QacW.
Import QQc.
Import Qacy Qrn.
Import QIJ QacX QacY QacZ QQa QuL QyC QCm QLn.
Import QHc.
Import QUR.

Import QE5.
Import Q4c.
Import QacP QpQ.
Import QadE Q9h Qab6.
Import Q9F.



Import QI5 QOh.
Import QNz QAv QAM Qwm Qqj QHs QBe.
Import QsF Qsv.

Import QDD.
Import QFL QcB QhL Qiu QgZ QcH.
Import QAb QRd Qaec.
Import QNB Qaed.
Import Qdk.
Import QNu Qxx Qpk Qqo QyL QtJ QcU QbJ Qa0 QaP Qxm QyZ.
Import Qabq QR2 QSE QfE Qwv Qmz Qwa QoS.
Import QGw QkF.

Import QP5 Qk1 QJj Qzn.
Import Qg8.

Import QSV Qj8.

Import QUn.
Import QSa QIX QT1.
Import QHe QUO QTh QbV QQh QP6.


Import QvA QrM.
Import Qpo QsY.
Import QB1 Qqz QeP.
Import QpO.
Import QvS.
Import QvT.
Import QzN QBj Qob Qtz QiW.
Import Qe6.

Import QBL.
Import QDN Qvd QsN.
Import QoA.
Import QeW.


Import QeS QrK Qoe Qck Qx7 QmT.
Import QoU QRP QFs.
Import QTU.
Import QB6 QCN QUx QK8 Qkc.
Import QVg QaN Qlp.
Import QQu QUZ Qsz QRF.
Import QVu QQj QFC QLO Qwk QFH Qfu.
Import QTl.

Import Qeg QID QKh.
Import QmQ.
Import QMR QM8.
Import QKs QNd QKk QuQ Qv7.
Import QqU Qks QrS.
Import QwD.
Import Ql3 QhB Qnk.
Import QKD QvL.
Import Q0s.


Import QC4 QIx Qvy Qsd QeD.
Import QnN.
Import QO8 QQm Quz Qi0 Qj4 Qnw.
Import Q0n QNi QHA.
Import QLi.
Import QabF Qaj9 QNG QRE.
Import QNE QaaU QLQ.
Import QI3 Qy7 QLp QKz QxA QzM.
Import QMC Q2l QMT Qh4.
Import Qqa Qrl.

Import QRt Qs5 Qaft.
Import Qagl QpX Q42.
Import QajL Q43 QajK QP9 QPC QK4.
Import Qwj.
Import QajM QtN Qwe Q1c.
Import QakS.

Import Q0U Q18.
Import Qw8 QagE QahW QsS QtT Q4Z QJE QTk QKt QtK Qo6 Qqb Q4f QYl Qug Qait QEP Qbs.
Import QnY QH1 QlL QsK QgQ QAK QA5 Qfr QvV Qb3 Qrx QNt Qwi QvG QtL.
Import Qm0.
Import Qpw QOD Qup.
Import Q41 QJf Qnp QqJ.
Import QZ8 Q6C Qsf Qy9.
Import QsJ QNK QXs QRu QhS QiE QkY Qql QcW Qt3.
Import QV1 Qts.
Import Q1K BBCopy.
Import QVm Qy2 QGJ QYg QRQ Qty Qjw.

Import Qm8 QpB QdT Qja Q6l Qvm Qtk QxC QhW Qg6 QaH QBZ Qqc Qar.
Import QVi QlI Qk6 Qij.
Import QmG QpU Qdo Qpe QgU Q0S QEz.
Import QOv QWg QMy Q1N.
Import QnI QFc.
Import Qss BBPc Q6F Q6W QKp QrG QH9 QMB QZ9 QwG QeH Qzg QKe QqT Qol QHQ Qs7 QSj QM0 QWq Q68.
Import Qaiv.
Import QGi QBK.
Import Q08 QQv QqR Qais QacK Qalm QsH QTA.
Import QKA QalF Qff Qdm QjF.
Import QG9 QBd QAE.

Import QbA Qbh Qai QbN QjK QSo Qf0 Qih Qfb QG2 Qgc QSN QbY.
Import Qh2 Qe9 Qcr QcF Qib QS2 Qcz.
Import Qv5 QqL Qkk Qcv QuB Qak Qav.
Import QT2 QmD Qh1 QeA.
Import Qp9.
Import QfC Qk3 QH5 QFk Qs6 QkW QTW QV7 Qev Qd2 Qnh.
Import QNm Qbw QJ0 Qpc.
Import QNU.
Import QN4 QzF Qe0 QzO QST Qer.
Import Q3m QiQ Qbn Qbc.
Import QGq Ql5 Qhk.
Import Qfx.
Import QOx.
Import QQ5 Qo8 QuI Qbx QlC QcP.
Import Q4F Qcf.
Import Qeb QNO Qb9 QmU Qi2 QhG.
Import QgW QcO QaX QaR QbH Qam.
Import Qul Q3n.
Import Qb0 Qf7 QafB Qd1 Qbi QqZ QAc QfH QAj QxK.
Import QaI Ql7 Q2N QJs QOa Qdg QLH QaC.

Import Qals Qaim QalU QIB Qafe Qakt QmZ Q1V.
Import QYz QDH QU1 Qap.
Import Q7W QadN QabM QabN QpP.

Import Qmy QEv Qcs.

Import Qaj3 Qajj Q5U Q1j Q6E QNw Q2z Qby Qip Qct Qmc QED Qafh QId QafD QMO QalH QalI Qhl QbD QhV QgK.
Import Qalr Q7Z.
Import Qnu QqX.
Import Qny QsD QK9 QpV Qcu QrZ QMv Qacc QakT Qajk.
Import QalJ QajJ Qafx QcZ.
Import Q8F Q0Q Q0B Qdc QF5 QmN Qc6 QcY Qakx Qaaa QiZ.
Import Q1r Qaef Q9X Q29 Qafi QWi.
Import Qaz Qdp QjJ QLb QzT QaJ.
Import Q1d Qh8.
Import QMd Q1f QZA.
Import QeL QgS QdK QeT Qqy QK5 Qcm Qru.
Import Qg9 Qk9.
Import QIP QZU QeX.
Import Qmf Qvk.
Import Qr0 QLR QKd QBr QPA Qlj QaE QiL Qas QaD.
Import QJO Q3G Q2L QG4 Qft QPH QW8 QbE Q2k Q3H Q3I Qvg QIw.
Import Qci QaL Q3X Qdb.
Import QXq Q1e QlX QjA QaM QXp Qui.
Import QhD QhP.
Import Qcn ProtectedGlobal.
Import QeO Qfd.
Import Qiw QiD Qei.
Import Qel Qa7.
Import Qee Qjf.
Import Qii QdM.
Import QpR Qg0 Qim QiR QiH QaW Qir Qmu Qd6 QpM RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnV Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm4 QlP HandlerFam3 Qnf QoE QnP CoreSites2 Qon QoL Qm6 QlM QiG Qox Qov QeJ Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qod QhI Qez QhH Qbp QoJ QoH Qf3 Qog QnF QgR Qe5 QnU QoN Qc0 Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeE QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qki CoreSites3 Qnc Qbo Qdv Qom.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import QC6 Qg1 Qrk Qmt Qaa QjL Qu4 QaZ QpT Qec QF8 QDI QsI Qaj.
Import QZT Qok Qah.
Import Qem QaT Qc1 Qa4 QAR QKa.
Import QdB Qhh QaQ Qbk Qad Qae QaY.
Import QbS Q20 QZc QRL QJm Qb5 QbG Qf1 Qkx QkK QdO QGB QW0 Q1U QIo Qqn Qab Qan Qbt QbC QqV Qbg.

Import QIw Q23 Q4i QZJ QZp Qvg.
Import Q25 QZV.
Import Q1H QGB Qmf.
Import QK5.

Import Q4j QKz QJm.


Import QMC QzM Qwe QgK.
Import Ql0.
Import QLp.
Import Qya Qjr QhL QgV Qcg QaN QA4.

Import QiH.
Import Qcn QeO Qjf.
Import Qfd Qim.
Import Qd8.
Import Qir Qii QiR QdM Qhp.
Import QpR Qmu QpM RunInvCont.
Import QmA QpW Qic.
Import Qpa.




Import QxO Qu6 QbA Qyt QcK Qce Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea.
Import QaP QpG Qbc Qpf QcF.
Import Qg4 Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qnq QfE QcL QeG Qxa.
Import QwC Qbm QgG Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qdj QhS Qn4 QlF QlO.
Import QkH Qca QnT Qff QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QqD.
Import Quu QvP QxF Qy0 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QyE QzP QyF Qh1 QuD QAn QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 QbI Qaz Qik Qeu QkA Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qhj.
Import QvF Qrl Qwy QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa Qcz Qew Qfc Qa5 QcH.
Import Qbw Qdi QdP QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import QfX Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import Qe3 Qfg Qia Qfy QjM QcJ QqA QAU Qla.
Import QAs QqO.
Import Qlb.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QCE QC1 QCF QDe.
Import QkX QDq QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QeR QdQ QkU Ql4 Qmv.
Import Qd0 Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs Qtt.
Import Qih Qsa Qsr QgZ QsZ Qsl QtG Quh QuP.
Import QBx QBD QBP QlT QBF QCe QDb QhT QCJ QDo.
Import Qco QgN QeP Qcy Qcv QkN Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp QCi QBH Qmg QDg.
Import Qly Qso Qux.
Import QDL.
Import QCK QCa QBf QAZ QAu Qzo QAL Qo7 Qlx.
Import Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QhN QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import QkR QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc.
Import Qt7 Qwu QwJ QwK QwO Qwq Qwl QDP.

Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ QDr.
Import Qyp Qzi QDh.
Import QD7 Qr3 QBg Qlv.
Import Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qui QD3 QEa QCL QEk Qyd QEo QEb.
Import Qo4.
Import QcE QlB QnZ QjP QcS Qi1 Qdw Qdt.
Import Qmx.

Import Quw Qha QcP QlQ.

Import QbU QlG Qap.
Import QnM.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 Qbh QBI Qa7 Qbv QaE.
Import QBQ Qwj Qzw QDi Qzm Qvq Qpg Qof Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qlp Qas QgW.
Import QFF QBc QFa QzG QcR QCh QB5 QCq Qht QAN Qrh.
Import QxG.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEg.
Import QCg Qbx QiS.
Import Qhq QyA QAH Qxg QfL Qbb QuF QFb QqG Qws.
Import QE7.
Import Qs3 QzD QsA Qj3 Qam.
Import QFX QyG.
Import QGA.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QzR QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import QAC Qtc QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qos.
Import QGS QiX Qlw Qh4.
Import QH8 QHo QHb QG7 QoG.
Import Qdl QaJ Qb9 QaR Qps.
Import QIc QvM QCM Qn8 Qdh.
Import QIv Qv0 Qw6 Qwp QIA QkV QFM QiL.
Import Qr0 QLR QZn QKI QKd Qbt.
Import QdO QeX Qel QIP.
Import Qbk.
Import Qf1 QAM Qwm QiD.
Import QWB.
Import Qiw Qg0 QdU QBr.
Import Qei.
Import Qb5 QbO Qc7 QhD QhP.


Import Qfi Qi3 QaW QaI.
Import QgT Q2g Qo2 Qji QG1 Qpz.
Import QZ3 Qgz QEI Q54 Qpw.
Import Q4P Qcs Qci.
Import QxA.
Import Q26.
Import QNG Q5Q Q5e Qpy.
Import SiteEm QnV Qot QiC Qiy QiJ QjU QcM QoR PlacedSites Qm4 HandlerFam3 Qnf QoE QnP CoreSites2 Qon QoL Qkx Qm6 QlM QiG Qox Qov QeJ Qax Qat Qbq QoV Ql1 Qlc Qod QhI Qez QhH Qbp QoJ QoH Qf3 Qog QnF QgR Qe5 QnU QoN Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeE QdD Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qki CoreSites3 QaT QaA Qnc Qdv Qom QkK Qs9 Qte Qcj QlP Qk9 Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwR Qx1 LinDom LinRel Qxh Qes Qtu Qyv.
Import Q5D Quv.
Import QI3 QJO QqX Qmy Qa9 Q6U QdT Qc0 ProtectedGlobal.
Import QaG.
Import QRd QDD Qct.
Import Q6B Q8i Q7D Q7E.
Import Q6A Q7S Q7F QHO Qy7.
Import Q5T Q7T QAj Qny.
Import QbP Q4x Q4y Qnu QtK QKt.
Import Q8j QHA Q5C QAb.
Import QDQ Qeg QgU QDn Qok Qrk QpI QaH.
Import Qkr.
Import QbX QaV Qck QbN.
Import Qtw.
Import Qay QKi QeW.
Import QKT Qf7 Qu9.

Import QAc QdK QeT Qdg.

Import Qfb Qdk Qoa Qav.



Import Q1X Qbg QbC QIB.
Import QDH Qad QW1 QYn Q8h Q5d Q8U.
Import QSE Q8V QaY.
Import Q7G Q7U QTX.
Import QZ4 QyL Qab QaU QcU QbJ Qak QHI QIm Qah Qcm QqZ.
Import QKQ Qxx Q6d.
Import QtJ.
Import QU.
Import QpL.

Import QbR.
Import Ql7 QcX.
Import QDz QcB.
Import QDu.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEi.
Import Qda QEL Qao.
Import QrH Qhb Qag.
Import QyZ QGI QbL.

Import QlX Qbo QbG Qnd.
Import Qxm.
Import Qj4 QKF QwA.
Import Q9N Qa4 Qsd QbS.
Import Qau Qe6 Qac QaB QbQ Qee Qg1 QmT QiO Qec Qmj Qug Qc5 QaF QaO.
Import Qmt.
Import QF8 QaZ Qa0 Qqo QGK Qu4 QpT QjL QC6.
Import QT QQz Qjg.
Import Qm1.
Import Qp8 Qjw QxK.
Import Qaf Q9t QsD.
Import Q98 QJs QRt QQ Qbs QaM Qaj QaC Qng QtN QjA.
Import Qdb QuG Qc1 QUG Qq2 Qn5 Qa1.
Import Q30 Qwv Qd6 Q3w QbE Qvy QUR QeD QdL QiW QKD.
Import QC4 QUo.
Import Qaeb Qh8 QLH.
Import Q18 Qalt Qamc.
Import Qbz.
Import Qi0 QZ QcW QrS QjF QhV Qks.
Import QalR QD0 QrB QcY QGw.
Import Qama QmN Qaq Qae Qdo Qnk Qcu.
Import QoT QgQ QY QhB Qfr Qbf QbM Qdm QaK Qb3 QbB QaS QJ QbD.
Import QalE QQd.
Import Q0U Q0q QGi QZX.
Import QkC Qxq QJF QSA Qai Qjz QjI QhK Qaa QN QRM QAQ QMt Qun QG QqT Qnb.

Import QOe Qah Qca Qd6 Qdb QeW Qff Qcm Qo9 QsG QpK QxB QL8 Qmz QCk QMm QbS Qa4 QcZ Qyc Qd2 QqV Qbz Qjx QGY Qjz Qpm Qev QHy QjI QLd QfC QqP Qaf QhK Qwa QmR Qco QuN QeS QgK Qrw QHS QsT Qjy QoS QLN Qao Qau QoU.
Import QnY QzU Qs7 QSS QQ1 QW2 Qun Q7m Q1M QKe QqT QXu Q3y Q2B QVL Q7I Q7X Q8o.
Import QPU.
Import QaP Qaz QOl.
Import QWs.
Import QS5 QVU QaE.
Import QWp QWU QUA QSg QV3 QT QHQ QV2.

Import QWT.

Import QU.
Import Qas.
Import QG QN QaS QJ.
Import Qbf.
Import QbO.
Import QbM.
Import QzA Qct Qax Qdy QeD Qaa.
Import QGN QFR QmG Qt8 Qeg QaK Qdo Qqr QfH QY QaU QZ Qac Qab.
Import Qro Qrn QBS QuL Qei QlI Qcu QeO.
Import Qyx QIS Qad Qv8 QOS Qbi.
Import QHc QJe Qap QRc.
Import QsK QtH QnI QbD QJV QjJ QSf QeH QBW Qb3 QdL Qfr QaF QaO QbB Qc5 Qaj Qsw Qv4.
Import QOP Qdn Qde.
Import QcN Qbr Qbb QaA Qwt Qc2 QdZ QaV QE3 QiS QVM Qak Qav QQ Qai QgQ.
Import QCO QFc QD0 QrB Qt9.
Import QPc Qol QUg QEA QAJ QvK QFI BBPc QPm BBJump BBSwap QP1 QQb QQc QNi QIJ BBCopy QLi QoT QkY QdE Qpk Qqi QBK Q9Y Q9Z.
Import QtL.
Import QMt QV4.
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
Import QzU QkF QkI Qxq QzB Qoo QAK QA5 QagX QJF QJ7 QgS QvV Qdk QoB Qow Que QAz QlN QAQ Qun QB8 QvG Qy3 QoZ Qzg QqT Q1O QMr Qo3.
Import Qagr QJR QyK.
Import QHP.



Import Qakv QakV Qald Qae4.
Import QH3.


Import QtL QYT QV4 QPc QvK.
Import QGi Q6n QahX Qaix QajN QalV QacC QajO Qakz QBK.
Import Qaj6 QZX Qamr Q1D Q35.

Import QagJ Qct QF6 QNt.
Import Qiz.
Import Qaw QkC QnI QtH Qc6 QjL Qd9 QpT QaU Qbf QbM QCx QbB QdL QeH Qjz QjI QhK QUB QZN QDc Qpr QPT QKX QZW Q1Y QrU QeS QaQ Qdp.
Import QUI Qol QQJ.
Import QMD.
Import QOf.
Import QOm QoT Q6a Q00 Quc QHZ QQx QmG Q7J QYP Qm0 QiW QjF QgQ QiZ QaO Qum Ql3 QcW QbD Qss QaF Qfr.
Import Q5X QWH Q2Q.
Import QR5.
Import Q9B QhQ QXL Quf QMs QahJ QRw QXh QHT QrQ QdJ QIK QHq Qbl Qg1 QagK Qdm.
Import Q7Y QSI QY2 Qhl Qvy Qc1 Qqo Qmt.
Import Q9A.
Import Qsi QOg Qw9 Qqs QNx.
Import BBCopy.
Import QnY.
Import QO1.
Import QKo Q1q QNL QCO QrB Qt9 Qb3.
Import QaH QN9 QMA Q4z Q2p Q4n QKp Q12 QO2.
Import QQd Q4M QeD.
Import Qrx.
Import QFn QaaK Q9C.
Import Qabi.
Import QZe QX2 QXM QXU.
Import QBV QatK QYO Q0D QqY Qqm QqS QdB Qkf QJh QaaE Qga Qabg.


Import QMP.
Import QIr.
Import Qast QarQ QaqV Q8k Qaa1 QF4 Qn9 Qr7 Qcd QarR QWx Qoh QoI QS4 Qaz Qac2 Q6G QMa Qkv.
Import Q3M Q4Y Qaf3.
Import QZr QEp QaiO Qnb Qai8 QhZ QHG.
Import Qv1 QalK Qamo.
Import QSM QdE.
Import QabE Q1l Qar8 QPd.

Import QayM Qrc Q0T QaAX.
Import QaKZ.

Import QLM QQp QalW QZY Q1s.
Import Qazo QawV Qav4.
Import Qqp.
Import QbA QbY Qh2 QyI Qid QWb QPK QdK QVX Qw4 QvI QGs Qqw QU8 QWc QNp QWd QIF QfF QSp QWe Qdg QuM QeM Qb8 Qrg Qnn QMN QbH Qhj Qdq QEm Qou QjZ QTF Qlr QPJ QTO Qhw Qb6 Qe3 Qfg QSQ QT4 QTP Qrm QFW QVY Qqg Qag QOG QHh QVA QSq QiB Qxy QP0 QRl Qfq QeB QfV QfN QaL Qdx Qce Qea Qeo Qch QcL Qbh Qc8 QcK Qcl ProtectedGlobal Qfa Qbm QbN QeG Qaj QbJ Qew Qfc QcI QdX Qbq Qa0 Qa5 Qan QbR QcH QdF Qdl QcF Qcr QdP Qb9 QdA Qat QdZ Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QfR Qfo QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV Qgd Qge Qf8 Qgg Qcg Qax Qgn Qgl Qgm Qfs Qek Qgp Qgi Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qgs Qf9 Qfz QgH Qb1 Qgv Qgk QgD QfQ QgE QgI Qgw QeQ Qgr QeI Qet Qd3 QdC Qe2 QcO Qey Qgx Qil Qe8 QcB QcX Qia Qi9 Qa8 QfB QiP Qk8 QWl QWW QXy QYp QBA Ql9 QKO QJ8 Qlq QzZ Qtb Qpx Qio Qby Qfu QX7 QaB Qcc QaM QbP QaC QfY QeZ QcD QaI Qbs Qjc Qf0 Qgc QfE QjC Qj9 Qka QhE Qe7 Qcf QcE QcS QjE Qg4 Qib Qfp QhO Qg3 QeN Qkb Qg2 QdS QjQ Qke Qeb Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM Qg5 Qlk QmO QkO Qj1 Qva Qi7 QtV Qo0 Qre QYx Qht.

Import Qbv.
Import Qa1.
Import QaV.
Import Qak.
Import Qav.
Import QaA.


Import Qfx.

Import Qcb.

Import QfL.
Import QCf.



Import QLP.
Import QUz.
Import QcR.
Import QVH.
Import QVq.
Import Qn3.
Import QPj.
Import QWn.
Import QSe.
Import QIb QWo.
Import Qpv QVZ.
Import QUX.
Import QMI.

Import QWS.

Import QRJ QRC QVT QHg.
Import QXe QWR Qhe QXG.
Import QS3 QdY QtO Qao Qcj Qab QaP QaY QdW Qdr Qcw Qnz Qac QMb Qbx Qcz Qbc QcV.
Import Qku QfU Qbe QaG.
Import Qsm QT Qah QU QbZ Qap QQ Qaf QJ QN Qdi Qi8 Qau.
Import Qys Qar Qam Qcq QbI QaR Qa3 Qa2 QaD Qfw QaE Qb2 QY QZ QbF Qas QG Qaa.
Import Qde Qdn QhR QTx Qm9 Qad Qai QaJ Qpt Qbw.
Import QcJ QGG Qay Qbb Qbj QmJ QbT Qbd QhY Qae Qlf QtA Qsx QaN Qcx QxD Qsp QXH QXV QjM Qbr.
Import QWG.
Import QdH QoF QK3.
Import QUr QWX Qd1 Qh3 Qbi.
Import QcM QTq QqH QbW Qis QjX Qj7 Qdf Qd7 QgA Qds QbK Qgy QXD Qfk QLK QMo QXz QRh.
Import Qgo QKf QLL QCl QVO QZt QZO Q0m.
Import QEh Qrj Q0C QpC QhU QrE QeF QcA Qlg QiM Qdu QaX Qp3 Qho.
Import QTf.
Import Qayi Qmn Qo1 QHp QlW Qd4 QVr QaS QaK.

Import Qsj Qaa3.
Import QacA.
Import Qmd QRe QNJ QJW QuK QdN QIf Qc4 QFG QH7 QnA QJC QcC Qb4 Qqu QlZ Qdz QOU.
Import Qta Qaq1 QaoE QDj Qfm QLa Qam9 Q2R QP4 Qanu Qs0 Qah8.

Import QTf Qax3 QauW QaE Qb2.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb4 Qqu QlZ QcC QbZ QtO QEO QmF QY Qad Qae QdW Qay.
Import Qta QhZ Qarw Qax2 QHa.


Import Qi8 QEO QtO Qsm QH7.
Import QZs Qale.
Import Qdx Qea Qeo Qch QcL Qc8.
Import Qbb Qfa QbN QeG Qa1.
Import QbJ Qfc QcI QdX Qbq Qa5.
Import Qdl QcF Qcr.
Import Qat Qaj QdZ Qdd.
Import QcN QeK QdV Qbm Qex Qfj Qfl Qbc Qcp Qag.
Import Qfs Qa0 Q1F.
Import Qfz QdW.
Import Qc4.
Import QcV Q6L QMb QcC.
Import QaAh Qao5 QaEY QlZ.

Import QapE.
Import QaN9.

Import QaRS.

Import QaRT.
Import Qak4.
Import QaO6 QaKr Qgk QacN Qba.
Import QaQT QaQS.

Import QaoB.
Import Qcs QaB QXl QaHk.
Import QmF QHa QaLo QaMC QaIN.
Import QaGV QapN.
Import QaNm QaJZ.
Import Qq4 QaRU QTf.


Import Qew Qga Qbr QaV.

Import Qjd Qb0 QY.
Import Qbi Qh3 Qd1 QaX.

Import QaNi.
Import QbI.
Import QdO.
Import Qdu Qaz QiB QaG.
Import QU QaY Qcz Qau QbF Qak.
Import QMN.
Import QPj QdY Qys Qh2.
Import QS3 Qbr5.
Import Qbr6.
Import Qe8 QgZ Qoi Qbh.
Import QbG Qbo.
Import QcB.
Import Qcx Qne Ql6 QnQ.
Import Qan Qjl Qjs Qay.
Import Qaa Qrs QGp QhO QuT Qn0.
Import QmK Qie QcH.
Import QBt Qao QbU Qjr Qcl.
Import QdF.
Import Qfh Qc9 Qlx.
Import Qce QcK QhL Qfo.
Import QaN1 QayW QyO QzB Qcg Qgh QgV QbR Qbjy Qbmn Qauq.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qb2 QJH QEV QkP QJ QaP Qac QdA QaI QQ QG QN QT Qaf Qab Qae QcM Qbv Qdr QaN Qpt Qi9 QHm.
Import Qa2 Qa3 Qbw QaJ QaH QiP Qgo.
Import QaId QaJA QaAw Qalb QabE QLq QacA.
Import Q4Y.
Import QbZ.
Import Qlg Qho Qar Qad QaLZ QbgD Qbiy.
Import QaJY QcR Qeu QatL QaA QKJ QaaE Qla QaE QLa QapO Qanu QP4 QaEG QhQ QDj QbAD QbAE.
Import QaLB Qbgt.
Import Qajo QbcL QbeD QaOu QbeE Qbix.
Import QhZ Qbgs Qta Qarw Qb1 QdN Qid QbY QbA Qam QZ Qap QcJ Qcb QjM ProtectedGlobal QZS QhY Qhe.
Import Qaq1 QaoE QaEu Qaj4 QaJX.
Import Qa9 Qah8 Qsj Q2R Qqu.
Import QVk QS7 QEh Qs0 Qmd Qxw QOU Qkv Qblf QauX.
Import Qbw8.
Import Qax Qdy Qai Qiy Qav QgS QaL Qub QKr QaKt QbbQ QdK Qbmm Qbfl QbbP Qbu3 QoB QaAK Qazu QqA Qaak QaD.
Import Qa7L Qa7M QaZY QbgE QbtT Qbiz QbcM.
Import Qah Qa3F QaXe Qaqq QbeF Qbxf.


Import QbgH QbEE QbI7 QawY QPx QbNR.
Import QakC QahM Qbyk QyO Qar QaH QwW QatO Qjd QaN QGG Qau6 QbF6 QbBW Qgo Qazu QajU QboK.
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
Import QkS QFq QuS QFA.
Import QBu QrX Qsc Qwz QFB.
Import QDy Qvz QahZ QFz Qak1 Qalg QawY QbiE.
Import QaF QaO QJ QgT QaJ QakC Qef Qjd Qa2 QaD Qar QaH QIp QaE Qg2 Qat QY.
Import Qapz Qavl Qaqq Qa6y QbeL.
Import QbZ Qawv QbiA QbW QRr Qad Qav Qa3.


Import Qa9 QJ Qay QQ Qaa QaKt Qa3F QauX Qub QbgH.
Open Scope N_scope.
Import Qbn2.
Import Qawy QFA QaTk QaYH QbJj QbTB QbAR.
Import QbTC Qa6x QbEO QbZH Qb0 Qdt QL2 QawY QakC QbTI.
Import QbEP Qbxn QbTJ Qlw QOC Qh7 QfW Qba Qcf QAA.

Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation checkbody:=(function_body guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
 
Lemma root_domain (t:word 64):ordinaryDomain(t+n2w 48)%w ->ordinaryDomain(t+n2w 64)%w ->ordinaryDomain(t+n2w 56)%w.
Proof.
intros A B;assert(Top:w2n(t+n2w 64)%w+8<=33806089704)by exact(proj2(QkS.ordinary_cell _ B));unfold ordinaryDomain in *;apply pan_globalsProof.in_addresses in A as(i & E & Li);apply pan_globalsProof.in_addresses.
change(i<3888119741)in Li;change((t+n2w 48)%w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
assert(Up:forall d,(t+n2w(48+d))%w=(n2w(sourceBase+i*8+d):word 64)).
{ intro d;rewrite <-word_add_n2w,WORD_ADD_ASSOC,E,word_mul_n2w,!word_add_n2w;reflexivity. }
pose proof(Up 16)as U;change(48+16)with 64 in U;rewrite U,w2n_n2w in Top;change(dimword 64)with 18446744073709551616 in Top;change sourceBase with 2701131776 in Top.
rewrite N.mod_small in Top by lia.
exists(i+1);split;[|change(i+1<3888119741);lia].
change((t+n2w 56)%w=(n2w sourceBase+n2w(i+1)*n2w 8)%w);pose proof(Up 8)as V;change(48+8)with 56 in V;rewrite V,word_mul_n2w,word_add_n2w;f_equal;lia.
Qed.
 
Lemma row_quick {F}(s0:state 64 F)h r w:mapped s0 ->wm w=memory s0 ->truncate_row s0 h r ->table_bytes r=32 ->quick_table w(Qar.table_address r).
Proof.
intros M0 Wm(Ready & Links)B G s M(Ws & _).
assert(Mem:memory s=memory s0)by exact(eq_trans Ws Wm).
assert(Dom:memaddrs s=memaddrs s0)by(rewrite(proj2 M),(proj2 M0);reflexivity).
assert(Slot:forall t off a,leaf_table_slot s0 t off a ->leaf_table_slot s t off a)by(intros t off a(D & C);unfold leaf_table_slot,gas_cell in *;rewrite Dom,Mem;exact(conj D C)).
destruct Links as[Empty|(pos & next & live & tag & slots & root & _ & Row)].
- destruct Ready as(_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _)).
pose proof Lay as(_ & _ & _ & _ & _ & S0 & _ & _ & S40 & _ & S48);rewrite B in S0.
exists(array_nodes(table_arrays_at r)),(n2w 0),(fun _=>False),(fun _=>n2w 0).
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[|intro Bad;contradiction(Bad eq_refl)]]].
apply Slot;split;[|exact Empty].
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(auto)))as D64;rewrite(proj2 M0)in *;exact(root_domain _ D48 D64).
- pose proof Row as(Lay & _ & _ & _ & _ & _ & (Index & _) & _).
destruct Index as(_ & _ & S0 & _ & S40 & _ & S56 & (Tree & Top & _) & _);rewrite B in S0,Tree.
exists(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[exact(Slot _ _ _ S56)|]]].
intros _;split;[|exact Top].
unfold ordered_nodes,valid_field,node_link in *;rewrite Mem,Dom;exact Tree.
Qed.
Definition quick_check_price:N:=Eval vm_compute in quick_check_cap account_rows key_rows.
Lemma quick_check_is:quick_check_cap account_rows key_rows=quick_check_price /\dead_cost checkbody<=quick_check_price /\account_rows<=rows_cap /\key_rows<=rows_cap.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma check_quick_work {F}(s:state 64 F):mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\table_count s tab(layout_capacity 24) /\exists h,named_records s h tab) ->
work_at s checkbody quick_check_price.
Proof.
intros M(tab & Name & (pos & Slot & Le) & h & ns & ord & pos' & (_ & Cp) & (_ & Cn) & (_ & Co) & Each);rewrite account_rows_checked in Le.
destruct(values_exist F s [strlit "block_gas_limit"])as(vs & L & En).
destruct vs as[|g [|? ?]];try discriminate L.
refine(goes_work F quick_check_table 100 checkbody s _ quick_check_price (quick_check_table_ok F) M En _);intros w (Wm & Wg);destruct Slot as(_ & Slot).
destruct quick_check_is as(Val & _ & Cap & CapK).
assert(At:forall a x,memory s a=panSem.Word x ->word_at w a=x)by(intros a x Eq;unfold word_at;rewrite <-Wm,Eq;reflexivity).
refine(quick_check_goes account_rows key_rows g w _ Cap CapK _ _ _).
- intros t G;right;rewrite <-Wg,Name in G;injection G as <-;rewrite(At _ _ Slot);exact Le.
- intros t G o Lt D0 D8;rewrite <-Wg,Name in G;injection G as <-;rewrite(At _ _ Cp)in Lt.
destruct(Each o Lt)as(i & v & Oi & Vi & Alt).
assert(Nv:named_value w tab o=v).
{ unfold named_value;rewrite(At _ _ Cn),(At _ _ Co);change(ord+o*n2w 8)%w with(order_slot ord o);rewrite(At _ _ Oi);exact(At _ _ Vi). }
rewrite Nv in *;destruct Alt as[Low|(r & q & C0 & C8 & Rr & Br & Rq & Bq)].
+ exfalso;apply QL2.cell_in in D0;rewrite(proj1 WORD_ADD_0)in D0;unfold QL2.domain_low in D0;lia.
+ split;[rewrite(At _ _ C0);exact(row_quick s h r w M (eq_sym Wm) Rr Br)|right].
destruct(key_table_rows s h q M Rq Bq)as(cn & (_ & Cc) & Lc);rewrite(At _ _ C8),(At _ _ Cc);exact Lc.
- intros k K;rewrite <-Val;exact K.
Qed.
Theorem access_check_quick:phase_ok AccessCheck quick_check_price.
Proof.
destruct quick_check_is as(Val & Dead & _).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts(covered_both _ _ covered_archives covered_histories)))).
intros input ctxt s0 k (D & (_ & Sites & _) & Arch & Meter & Runs & _) en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)Dead). }
destruct(reached_check_caller start en(proj1 M)At)as(e & site & caller & args & ls & rt & Block & Path0 & Here & Enter & En);subst en.
change(clock caller-1<>0)in Live.
destruct check_shapes as(_ & _ & _ & Mark).
destruct(first_mark_run list_mark check_name block list_site e caller site args Mark Path0 Here)as(y & PathY & Ly).
pose proof(reached_trans _ _ _ _ _ _ Block(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ PathY)))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Ly))as Ty.
destruct(check_after_records y caller site args Ly Here)as(ll & lt & body & v & z & Eq0 & Run & Gl & Mem & Dom & Bem).
pose proof(Qaqq.named_body y _ [] body ll lt listbody My Eq0 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry list_call_here Eq0)as Rl.
destruct(list_names _ _ _ Run)as(bs & Gb);change(FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs))in Gb.
pose proof(QbI2.access_list_from_history input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch y [] ll lt bs Rl Eq0 ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+journal_bytes):word 64).
assert(Lw:w2n low=w2n lg+journal_bytes)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists y [] ll lt bs bo arr lg low Rl Eq0 ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
destruct(exit_records start y z v ll bs bo arr pl rows n cell low M(declaration_base _ _ _ D)Rl My Cat Ready Run)as(dir & Name & (pos & (Sd & Sc) & Le) & h & Rec).
refine(check_quick_work _ Me _ r t j E Good Work).
exists dir;split;[change(FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord dir));rewrite Gl;exact Name|].
split;[|exists h;apply(named_same caller);[reflexivity|reflexivity|reflexivity|exact(named_same z caller h dir Mem Dom Bem Rec)]].
exists pos;split;[|exact Le];split;[change(memaddrs caller(dir+n2w 24)%w);rewrite Dom;exact Sd|].
unfold gas_cell in *;change(memory caller(dir+n2w 24)%w=panSem.Word pos);rewrite Mem;exact Sc.
Qed.
End QbN7.

Module QbA7.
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
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QN QJ Qay Qbc.
Definition keys_mark (p:prog 64):=match p with Dec x _ _ (Dec y _ _ (DecCall z _ _ _ _))=>bool_decide(x=strlit "stride" /\ y=strlit "n" /\ z=strlit "out")|_=>false end.
Definition keys_allow (f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit ["alloc";"bal_sort_gt";"bit_length64";"bswap64";"heap_mark";"heap_release";"htab_find_leaf";"htab_get";"htab_has";"memcpy";"memeq";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"sort_elems";"trap_with";"u256_bit_length";"u256_byte_length";"u256_from_be";"u256_limb";"u256_to_be_min"]).
Lemma keys_closed:List.forallb (excluded_entry keys_mark keys_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_mark (p:prog 64):=match p with Dec x _ _ (DecCall y _ f _ (Seq _ (DecCall z _ _ _ _)))=>bool_decide(x=strlit "p" /\ y=strlit "w" /\ f=strlit "rlp_encode_bytes" /\ z=strlit "mark")|_=>false end.
Definition account_allow (f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit ["add_storage_read";"add_touched_account";"alloc";"bal_ensure_account";"bal_sort_gt";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_keys";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"lst_new";"memcpy";"memeq";"rlp_be_len";"rlp_encode_list_header";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"sort_elems";"trap_with"]).
Lemma account_closed:List.forallb (excluded_entry account_mark account_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbA7.

Module QbcV.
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
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QJ QuS.
 
Section Scoped.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition spec_ok (f:mlstring) (Sp:spec):Prop:=forall ps body sh,FLOOKUP guest_table f=Some (ps,(body,sh)) ->
forall (s:state 64 F) w vs kx kr,reached root start body s ->mapped s ->world_is s w ->locals s=FEMPTY |++ ZIP (map fst ps,vs) ->
List.map snd ps=List.map (shape_of (a:=64)) vs ->Sp vs w kx kr ->
forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps body s=Some k ->
match r with Some (panSem.Return v)=>exists w',world_is t w' /\kr v w' k|_=>kx k end.
Definition specs_ok (T:specs):=forall f Sp,spec_of f T=Some Sp ->spec_ok f Sp.
Lemma specs_nil:specs_ok [].
Proof. intros f Sp H;discriminate H. Qed.
Lemma specs_cons f Sp T:spec_ok f Sp ->specs_ok T ->specs_ok ((f,Sp)::T).
Proof. intros A B g R;cbn [spec_of];destruct(name_eqb_spec g f) as [->|];[intros [= <-];exact A|apply B]. Qed.
Lemma call_paid T f args (s:state 64 F) e0 w kx kr vs body ls sh k r t:specs_ok T ->reached root start body (set_locals ls (dec_clock s)) ->mapped s ->env_is s e0 ->world_is s w ->
evs e0 w args (fun vs=>call_vc T f vs w kx kr) ->extra.OPT_MMAP (eval s) args=Some vs ->lookup_code guest_table f vs=Some (body,(ls,sh)) ->
evaluate(body,set_locals ls (dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work statement_steps body (set_locals ls (dec_clock s))=Some k ->
match r with Some (panSem.Return v)=>exists w',world_is t w' /\kr v w' k|_=>kx k end.
Proof.
intros Ts At M E W H V L Run Nt K;pose proof(evs_sound s e0 w args _ vs M E W H V) as C;unfold call_vc in C.
destruct(spec_of f T) as [Sp|] eqn:Q;[|destruct C].
unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b ret]]|] eqn:D;[|discriminate L].
destruct(andb _ _) eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as [_ Sh];apply bool_decide_spec in Sh.
refine(Ts f Sp Q ps b ret D (set_locals _ (dec_clock s)) w vs kx kr At M W eq_refl _ C r t k Run Nt K).
clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]].
Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac here W:=pay W;rewrite ?N.add_0_r.
Ltac bad E W Hx:=injection E as <- <-;here W;exact Hx.
Ltac use_ev V H H1:=match type of V with eval ?s ?e=Some ?v=>match goal with M:mapped s,E0:env_is s ?l,W0:world_is s ?w |- _=>
pose proof(ev_sound s l w M E0 W0 e _ v H V) as H1;cbn beta in H1 end end.
Definition rest_ok (R:rest):=forall p (s:state 64 F) e0 w a kx kb kn kr,reached root start p s ->mapped s ->env_is s e0 ->world_is s w ->
R p e0 w a kx kb kn kr ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
outcome r t (a+k) kx kb kn kr.
Theorem vc_sound T R:specs_ok T ->rest_ok R ->rest_ok (vc T R).
Proof.
intros Ts Rs;unfold rest_ok;fix IH 1;intros p s e0 w a kx kb kn kr At M E0 W0 H r t k E Nt W.
destruct p as [|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];
cbn [vc] in H;cbv zeta in H;unfold after in H;try rewrite <-!pcost_eq in H;try solve[destruct H].
8:exact(Rs _ _ _ _ _ _ _ _ _ At M E0 W0 H r t k E Nt W).
all:rewrite source_work_unfold in W;rewrite evaluate_eqn in E;cbn [work_layer] in W;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;here W;exists e0,w;auto.
- destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
destruct(bool_decide _) eqn:Sh;[|bad E W Hx].
rewrite <-source_work_unfold in W.
change (set_locals (locals s |+ (x,v)) s) with (set_var x v s) in W,E.
destruct(source_work_total statement_steps p (set_var x v s)) as [j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s)) as [o u] eqn:B;injection E as <- <-.
use_ev V H H1.
apply left_scope;eapply outcome_eq;[exact(IH p (set_var x v s) ((x,v)::e0) w _ _ _ _ _ (reached_child _ _ _ _ _ _ At (dec_run x sh e p s v V ltac:(apply bool_decide_spec in Sh;congruence))) M (env_cons s e0 x v E0) W0 H1 o u j B Nt J)|lia].
- destruct vk;destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;
try(bad E W Hx);use_ev V H H1;
(destruct(is_valid_value _ _ _ _);[|bad E W Hx]);
injection E as <- <-;here W;cbn [outcome set_kvar].
+ exists (upd x v e0),w;split;[apply env_upd;exact E0|split;[exact W0|exact H1]].
+ exists e0,(with_global w x v);split;[exact E0|split;[|exact H1]].
split;[exact(proj1 W0)|intro y;cbn [set_global set_globals globals with_global wg];rewrite FLOOKUP_UPDATE].
destruct(name_eqb_spec x y),(decide(x=y));try congruence;apply(proj2 W0).
- destruct H as [Hx H].
destruct(eval s d) as [dv|] eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1.
destruct(eval s e) as [v|] eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct(mem_stores _ _ _ _) as [m|] eqn:St;[|bad E W Hx].
injection E as <- <-;here W;cbn [outcome].
destruct v as [[u]|vs|nm fs];[|exists e0,(with_memory w m);split;[exact E0|split;[exact(world_with_memory s w m W0)|exact(H2 m)]]..].
cbn [flatten mem_stores] in St;unfold mem_store in St;rewrite (proj2 M) in St;destruct(classical_dec _) as [Dm|];[|discriminate St].
injection St as <-;exists e0,(stored w c u);split;[exact E0|split;[|exact(H2 Dm)]].
split;[|exact(proj2 W0)];cbn [set_memory memory stored wm].
apply functional_extensionality;intro y;rewrite <-(proj1 W0);unfold combin.UPDATE;destruct(decide _);reflexivity.
- destruct H as [Hx H].
destruct(eval s d) as [dv|] eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1.
destruct(eval s e) as [v|] eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct v as [[u]|vs|nm fs];try(bad E W Hx).
destruct(mem_store_byte _ _ _ _ _) as [m|] eqn:St;[|bad E W Hx].
assert(B:byte_in c) by(unfold mem_store_byte in St;rewrite (proj2 M) in St;destruct(memory s _);destruct(classical_dec _) as [Dm|];[exact Dm|discriminate St]).
injection E as <- <-;here W;exists e0,(with_memory w m);split;[exact E0|split;[exact(world_with_memory s w m W0)|exact(H2 B m)]].
-
destruct(evaluate(p,s)) as [o u] eqn:A;destruct(source_work_total statement_steps p s) as [j J].
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(IH p s e0 w _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) M E0 W0 H o u j A No J) as Out.
destruct o as [o|].
+ cbn beta iota in W;rewrite <-?source_work_unfold,J in W;injection E as <- <-;pay W;refine(outcome_eq _ _ _ _ _ _ _ _ (_:outcome _ _ (a+statement_steps (Seq p q)+j) _ _ _ _) _);[destruct o;exact Out|lia].
+ cbn beta iota in W;rewrite <-?source_work_unfold,J in W;destruct(source_work_total statement_steps q u) as [h Hh];rewrite Hh in W;pay W.
destruct Out as (l' & w' & E' & W' & H').
eapply outcome_eq;[exact(IH q u l' w' _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)) (mapped_preserved _ _ _ _ A M) E' W' H' r t h E Nt Hh)|lia].
- destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1;destruct H1 as [Go Stop].
destruct(bool_decide(c=n2w 0)) eqn:Z;cbn [negb] in E,W;rewrite <-source_work_unfold in W.
+ pose proof (reached_child _ _ _ _ _ _ At (branch_run e p q s c V)) as Tq;rewrite Z in Tq;apply bool_decide_spec in Z;destruct(source_work_total statement_steps q s) as [j J];rewrite J in W;pay W.
eapply outcome_eq;[exact(IH q s e0 w _ _ _ _ _ Tq M E0 W0 (Stop Z) r t j E Nt J)|lia].
+ assert(NZ:c<>n2w 0) by(intro e';apply(proj2(bool_decide_spec _)) in e';congruence).
pose proof (reached_child _ _ _ _ _ _ At (branch_run e p q s c V)) as Tp;rewrite Z in Tp;destruct(source_work_total statement_steps p s) as [j J];rewrite J in W;pay W.
eapply outcome_eq;[exact(IH p s e0 w _ _ _ _ _ Tp M E0 W0 (Go NZ) r t j E Nt J)|lia].
- injection E as <- <-;here W;exists e0,w;auto.
- unfold call_work in W;destruct kind as [[[[k0 x]|] [h|]]|];try(destruct k0);cbn [vc] in H;cbv zeta in H;unfold after in H;try rewrite <-!pcost_eq in H;try solve[destruct H];destruct H as [Hx H].
all:destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|bad E W Hx].
all:rewrite (proj1 M) in E,W;destruct(lookup_code guest_table f vs) as [[body [ls ret]]|] eqn:L;[|bad E W Hx].
all:destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|].
all:rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls (dec_clock s))) as [o u] eqn:B.
all:assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
all:destruct(source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
all:assert(En:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|rewrite(proj1 M);exact(conj L (proj1(N.eqb_neq _ _) C))]).
all:pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts (reached_child _ _ _ _ _ _ At (called_run _ _ _ _ _ _ _ En)) M E0 W0 H Args L B No J) as Out.
all:destruct o as [o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as <- <-;pay W;eapply outcome_eq;[exact Out|lia]].
all:destruct Out as (w1 & W1 & Hy & Out);destruct(negb _);[injection E as <- <-;pay W;eapply outcome_eq;[exact Hy|lia]|].
+ destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists (upd x v e0),w1;split;[apply (env_upd (set_locals (locals s) u));exact E0|split;[exact W1|exact Out]].
+ destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists e0,(with_global w1 x v);split;[exact E0|split;[|exact Out]].
split;[exact(proj1 W1)|intro y;cbn [set_kvar set_global set_globals globals with_global wg set_locals];rewrite FLOOKUP_UPDATE].
destruct(name_eqb_spec x y),(decide(x=y));try congruence;apply(proj2 W1).
+ injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists e0,w1;split;[exact E0|split;[exact W1|exact Out]].
+ injection E as <- <-;pay W;(eapply outcome_eq;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists w1;split;[exact W1|exact Out].
- destruct H as [Hx H];unfold call_work in W.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|bad E W Hx].
rewrite (proj1 M) in E,W;destruct(lookup_code guest_table f vs) as [[body [ls ret]]|] eqn:L;[|bad E W Hx].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls (dec_clock s))) as [o u] eqn:B.
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
assert(En:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|rewrite(proj1 M);exact(conj L (proj1(N.eqb_neq _ _) C))]).
pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts (reached_child _ _ _ _ _ _ At (bound_run x sh f args p s body ls ret En)) M E0 W0 H Args L B No J) as Out.
destruct o as [o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as <- <-;pay W;eapply outcome_eq;[exact Out|lia]].
destruct Out as (w1 & W1 & Hy & Out).
destruct(bool_decide(shape_of v=sh)) eqn:Sh;cbn [andb] in E,W;[|injection E as <- <-;pay W;eapply outcome_eq;[exact Hy|lia]].
destruct(bool_decide(shape_of v=ret))eqn:Rt;[|injection E as <- <-;pay W;eapply outcome_eq;[exact Hy|lia]].
apply bool_decide_spec in Sh;cbn beta iota in E,W;idtac.
destruct(source_work_total statement_steps p (set_var x v (set_locals (locals s) u))) as [h Hh];rewrite Hh in W;pay W.
change (set_locals (locals (set_locals (locals s) u) |+ (x,v)) (set_locals (locals s) u)) with (set_var x v (set_locals (locals s) u)) in E.
destruct(evaluate(p,_)) as [z y] eqn:Q;injection E as <- <-.
apply left_scope.
eapply outcome_eq;[refine(Rs p (set_var x v (set_locals (locals s) u)) ((x,v)::e0) w1 _ _ _ _ _ (reached_child _ _ _ _ _ _ At (continuation_run _ _ _ _ _ _ _ _ _ _ _ En B Sh ltac:(apply bool_decide_spec in Rt;exact Rt))) _ (env_cons (set_locals (locals s) u) e0 x v E0) W1 (Out Sh) z y h Q Nt Hh);exact(mapped_preserved _ _ _ _ B M)|lia].
- pay W;rewrite N.add_0_r;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as <- <-;exact H.
- destruct H as [Hx H];destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
use_ev V H H1;destruct(_ <=? _)%N;[|bad E W Hx].
injection E as <- <-;here W;exists w;split;[exact W0|exact H1].
- injection E as <- <-;here W;exists e0,w;auto.
Qed.

Lemma turn_sound T R e p I kx kb kn kr:specs_ok T ->rest_ok R ->(forall l w a,I l w a ->turn T R e p I l w a kx kn kr) ->
forall n (s:state 64 F) a w e0,clock s=n ->reached root start (While e p) s ->mapped s ->env_is s e0 ->world_is s w ->I e0 w a ->forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (While e p) s=Some k ->outcome r t (a+k) kx kb kn kr.
Proof.
intros Ts Rs Step;induction n as [n JH] using(well_founded_induction N.lt_wf_0);intros s a w e0 Cl At M E0 W0 H0 r t k E Nt W.
pose proof(Step _ _ _ H0) as [Hx H];unfold after in Hx,H;rewrite <-pcost_eq in Hx,H.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e) as [v|] eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as [[c]|vs|nm fs];try(bad E W Hx);cbn [word_of] in H1;destruct H1 as [Go Stop].
destruct(bool_decide(c=n2w 0)) eqn:Z;cbn [negb andb] in E,W.
{ apply bool_decide_spec in Z;injection E as <- <-;here W;exists e0,w;exact(conj E0(conj W0(Stop Z))). }
assert(NZ:c<>n2w 0) by(intro e';apply(proj2(bool_decide_spec _)) in e';congruence).
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
cbn [negb andb] in W;destruct(evaluate(p,dec_clock s)) as [o u] eqn:B.
rewrite <-source_work_unfold in W;destruct(source_work_total statement_steps p (dec_clock s)) as [j J];rewrite J in W.
assert(No:o<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(vc_sound T R Ts Rs p (dec_clock s) e0 w _ _ _ _ _ (reached_child _ _ _ _ _ _ At (while_body_run e p s c V NZ C)) M E0 W0 (Go NZ) o u j B No J) as Out.
pose proof(evaluate_clock _ _ _ _ B) as Bound;cbn [clock dec_clock set_clock] in Bound.
pose proof(mapped_preserved _ _ _ _ B (M:mapped (dec_clock s))) as Mu.
destruct(source_work_total statement_steps (While e p) u) as [h Hh].
destruct o as [o|];[destruct o|];cbn [repeats_loop] in W;cbn [outcome] in Out;try contradiction.
all:try solve[injection E as <- <-;pay W;eapply outcome_eq;[exact Out|lia]].
destruct Out as (l' & w' & E' & W' & I').
rewrite Hh in W;pay W.
eapply outcome_eq;[exact(JH (clock u) ltac:(lia) u _ w' l' eq_refl (reached_child _ _ _ _ _ _ At (while_next_run e p s c _ u V NZ C B (or_introl eq_refl))) Mu E' W' I' r t h E Nt Hh)|lia].
Qed.
Theorem goes_sound T n:specs_ok T ->rest_ok (goes T n).
Proof.
intro Ts;induction n as [|n IH];intros p s e0 w a kx kb kn kr At M E0 W0 H;[destruct H|].
destruct p;try exact(vc_sound T _ Ts IH _ s e0 w a kx kb kn kr At M E0 W0 H).
destruct H as [(I & H0 & Step)|(j & J & Pay & Hx & H0 & Step)];[exact(turn_sound T _ e p I kx kb kn kr Ts IH Step _ s a w e0 eq_refl At M E0 W0 H0)|].
intros r t k E Nt W;pose proof(Pay F s M E0 W0 r t k E Nt W) as Le.
pose proof(turn_sound T _ e p (fun l w _=>J l w) (fun _=>True) (fun _ _ _=>False) _ _ Ts IH Step _ s 0 w e0 eq_refl At M E0 W0 H0 r t k E Nt W) as Out.
assert(Bd:a+k<=a+j) by lia;destruct r as [[]|];cbn [outcome] in *;try exact(Hx _ Bd);try contradiction.
- destruct Out as (? & ? & _ & _ & []).
- destruct Out as (w1 & W1 & Q);exists w1;split;[exact W1|exact(Q _ Bd)].
- destruct Out as (l1 & w1 & E1 & W1 & Q);exists l1,w1;split;[exact E1|split;[exact W1|exact(Q _ Bd)]].
Qed.
Lemma lift_spec f Sp:@QuS.spec_ok F f Sp ->spec_ok f Sp.
Proof. intros H ps body sh D s w vs kx kr _;exact(H ps body sh D s w vs kx kr). Qed.
Lemma lift_specs T:@QuS.specs_ok F T ->specs_ok T.
Proof. intros H f Sp E;apply lift_spec;exact(H f Sp E). Qed.
End Scoped.
End QbcV.

Module QbJo.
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
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QJ QuS QFA QaPo QbcV.
Section Site.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition returned_at (p:prog 64)(P:panSem.v 64->Prop):Prop:=
forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->P v.

Lemma tighten_result f p n P Q:
option_map (fun d=>fst(snd d))(FLOOKUP guest_table f)=Some p ->
@QuS.spec_ok F f (priced n P) ->
returned_at p Q ->
spec_ok root start f (priced n (fun vs v=>P vs v /\ Q v)).
Proof.
intros D Base Qs ps body sh Eq s w vs kx kr At M W L Sh (X & Y) r t j Run Nt J.
rewrite Eq in D;cbn in D;injection D as <-.
pose proof(Base ps body sh Eq s w vs kx (fun v w' k=>Q v ->kr v w' k) M W L Sh
(conj X (fun v w' k B V q=>Y v w' k B (conj V q))) r t j Run Nt J)as A.
destruct r as [[]|];try exact A.
destruct A as(w' & E & K);exists w';split;[exact E|apply K;eapply Qs;eassumption].
Qed.
Definition limited_keys (b:N)(v:panSem.v 64):Prop:=match v with
|panSem.RStruct [panSem.Val (Word _);panSem.Val (Word n)]=>w2n n<=b
|_=>False end.
Theorem site_keys b:returned_at (function_body guestFn_htab_keys)(limited_keys b) ->
spec_ok root start (strlit "htab_keys")(priced (fun _=>keys_price)(fun _=>limited_keys b)).
Proof.
intros Cap ps body sh Eq s w vs kx kr At M W L Sh (X & Y) r t j Run Nt J.
refine(tighten_result _ _ _ _ _ _ (htab_keys_spec F) Cap ps body sh Eq s w vs kx kr At M W L Sh
(conj X (fun v w' k B H=>Y v w' k B (proj2 H))) r t j Run Nt J).
vm_compute;reflexivity.
Qed.
End Site.
End QbJo.

Module QbEQ.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG Qyj QdG QcG QaKf QyH Qawy QaPo Q76 QaRe QaSj.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=9000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(domain_top+300).
Definition account_out (d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val (Word c)=>w2n d<domain_top /\1<=w2n c /\w2n d+w2n c<=domain_top+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:copy_steps n<=300+20*n.
Proof. unfold copy_steps;lia. Qed.
Lemma string_affine n:string_steps n<=800+20*n.
Proof. unfold string_steps;lia. Qed.
Lemma string_cap n:string_steps n<=800+20*31104957928.
Proof. unfold string_steps,domain_size;lia. Qed.
Import QbJo.
Definition read_limit:N:=3495251.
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
(strlit "htab_get",cost_only get_price);(strlit "htab_has",cost_only get_price);
(strlit "u256_from_be",priced from_be_steps (fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced (fun _=>far_sort) (fun _ _=>True) vs w kx kr)].
Lemma encode_table_ok F root (start:state 64 F):
returned_at root start (function_body guestFn_htab_keys) local_rows ->
QbcV.specs_ok root start encode_table.
Proof.
intros R;unfold encode_table;repeat refine(QbcV.specs_cons root start _ _ _ _ _).
all:try exact(QbcV.specs_nil root start).
all:try exact(site_keys root start _ R).
all:refine(QbcV.lift_spec root start _ _ _).
exact(encode_bytes_spec F). exact(encode_word_spec F). exact(put_u256_spec F). exact(list_header_len_spec F). exact(encode_list_header_spec F). exact(memcpy_spec F).
exact(mark_spec F). exact(release_spec F). exact(sorted_keys_spec F). exact(htab_get_spec F). exact(htab_has_spec F). exact(from_be_spec F). exact(sort_spec F).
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
Ltac wstep:=first [exact I|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,dst_arg in H;destruct H as (? & _)
| H:written _ _ _ _ |- _=>unfold written,dst_arg,word_in,panSem.ValWord in H;destruct H as (? & ? & ?)
| H:word_in _ _ _ |- _=>unfold word_in,panSem.ValWord in H;destruct H as (? & ?)
| H:string_put _ _ |- _=>unfold string_put in H;destruct H as (? & ? & ? & ? & ?)
| H:_<=string_steps ?x |- _=>pose proof(N.le_trans _ _ _ H (string_cap x));apply (fun G=>N.le_trans _ _ _ G (string_affine x)) in H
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
End QbEQ.

Module QbN8.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG Qyj QdG QcG QaKf QyH Qawy QaPo Q76 QaRe QaSj Qa1i Qa6x QbcR.
Import QaTk QbZg.
Import finite_map alist.
Import Qa1i QbcR Qa6y QawY Qae QakC.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Import QY QaYH QbJo QbEQ QJ Qbc QbA7 Qay.
Local Abbreviation keys:=(function_body guestFn_htab_keys).
Lemma keys_count_at {F}(s t:state 64 F) tab v:
mapped s ->locals s=FEMPTY |++ [(strlit "t",ValWord tab)] ->
table_count s tab read_limit ->
evaluate(keys,s)=(Some(panSem.Return v),t) ->local_rows v.
Proof.
intros M L(n & (_ & Cell) & Le) Run.
destruct(source_work_total statement_steps keys s)as(k & W).
unshelve epose proof(keys_count_ok F [(strlit "t",One)] keys (Comb[One;One]) ltac:(vm_compute;reflexivity)
s _ [ValWord tab] (fun _=>True) (fun v _ _=>local_rows v) M (world_exists F s) L eq_refl
_ _ _ _ Run ltac:(discriminate) W)as A.
- split;[auto|];cbv beta iota;intros x w' j _.
change (w2n (word_at {|wm:=memory s;wg:=FLOOKUP(globals s)|} (tab+n2w 24)%w)<=read_limit).
unfold word_at;cbn [wm];unfold gas_cell in Cell;rewrite Cell;exact Le.
- destruct A as(w & _ & P);exact P.
Qed.

Definition short_return {F}(s:state 64 F):=forall z v,evaluate(keys,s)=(Some(panSem.Return v),z) ->local_rows v.
Lemma keys_at_call {F}(s:state 64 F) tab ls b rt:
mapped s ->lookup_code(code s)(strlit "htab_keys")[ValWord tab]=Some(b,(ls,rt)) ->
table_count s tab read_limit ->
forall u,reached b (set_locals ls(dec_clock s)) keys u ->short_return u.
Proof.
intros M Look Count u Path.
assert(D:FLOOKUP guest_table(strlit "htab_keys")=Some([(strlit "t",One)],(keys,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
destruct(reach_first _ _ _ _ Path)as[(_ & <-)|(q & y & C & Tail)].
- intros z v E;refine(keys_count_at _ _ tab v _ _ _ E);[exact M|reflexivity|exact Count].
- let k:=eval hnf in (function_body guestFn_htab_keys) in change (function_body guestFn_htab_keys) with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach keys_mark keys_allow keys_closed a st _ _ ltac:(exact(proj1 M)) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.

Lemma keys_at_sorted {F}(s:state 64 F) tab tmp ls b rt:
mapped s ->lookup_code(code s)(strlit "sorted_keys32")[ValWord tab;tmp]=Some(b,(ls,rt)) ->
table_count s tab read_limit ->
forall u,reached b (set_locals ls(dec_clock s)) keys u ->short_return u.
Proof.
intros M Look Count u Path.
assert(D:FLOOKUP guest_table(strlit "sorted_keys32")=Some([(strlit "t",One);(strlit "tmp",One)],(function_body guestFn_sorted_keys32,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & y & C & Tail)];[discriminate Bad|].
let k:=eval hnf in (function_body guestFn_sorted_keys32) in change (function_body guestFn_sorted_keys32) with k in C.
inversion C;subst.
- match goal with A:QJ.entry_call ?st _ _ _ _ _|-_=>
destruct A as(vs & Args & Code & _);change(Some[ValWord tab]=Some vs)in Args;injection Args as <-;
exact(keys_at_call st tab _ _ _ M Code Count u Tail)end.
- match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach keys_mark keys_allow keys_closed a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1 (mapped_preserved _ _ _ _ B M))end) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.
End QbN8.

Module QbN9.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qay Qbc QbA7.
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

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb (excluded_entry mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b (set_locals ls(dec_clock s)) target t ->Post t.
Lemma avoid E p:excludes_site mark allow p=true ->visit E p.
Proof.
intros Off s ((M & _) & _) t Path;pose proof(excluded_reach _ _ Good _ _ _ _ (proj1 M) Off Path);congruence.
Qed.
Lemma ignore_call E f args:allow f=true ->on_call E f args.
Proof.
intros Ok s b ls rt ((M & _) & _) En t Path.
pose proof(excluded_body _ _ Good _ _ _ _ _ _ (proj1 M) En Ok)as Off.
pose proof(excluded_reach _ _ Good b (set_locals ls (dec_clock s)) _ _ (proj1 M) Off Path);congruence.
Qed.
Lemma visit_seq E a M b:mark(Seq a b)=false ->excludes_site mark allow a=true ->
Triple E a M (fun _=>True) ->visit M b ->visit E(Seq a b).
Proof.
intros N A T B s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)].
- congruence.
- inversion C;subst;[exact(avoid E _ A _ S t Tail)|refine(B _ _ t Tail);match goal with H:evaluate _=(None,_)|-_=>exact(proj1(T _ _ _ S H)eq_refl)end].
Qed.

Lemma visit_dec E x sh e p c:mark(Dec x sh e p)=false ->
(forall s v h,Sem E s ->eval s e=Some v ->heap_ptr_at s h ->Den(locals s)h c v) ->
clean x c=true ->visit((x,c)::drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N D Cl Next s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail).
eapply sem_set;[exact S|exact Cl|intros h H;apply D;[exact S|eassumption|exact H]].
Qed.
Lemma visit_bind E f args E1 oc x sh p:mark(DecCall x sh f args p)=false ->
on_call E f args ->Calls E f args E1 oc ->fresh_name x oc=true ->
visit(bind x oc E1)p ->visit E(DecCall x sh f args p).
Proof.
intros N On Cal Cl Next s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst.
- eapply On;[exact S|eassumption|exact Tail].
- refine(Next _ _ t Tail).
match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);destruct(Cal s vs _ _ _ _ _ S Args Look B)as(En & h & H & Ho & D)
end.
eapply called_set;eassumption.
Qed.

Lemma visit_dec0 E x sh e p:mark(Dec x sh e p)=false ->
visit(drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N Next s S t Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail);eapply sem_forget;exact S.
Qed.
Lemma visit_loop_off E I g p J rest:mark(Seq(While g p)rest)=false ->
excludes_site mark allow (While g p)=true ->
withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->
Triple I p J (fun _=>True) ->withinb I J=true ->visit I rest ->visit E(Seq(While g p)rest).
Proof.
intros N Off A Op Ow Tp B Tr.
refine(visit_seq _ _ _ _ N Off _ Tr).
intros s t r S Run.
refine(t_while s1 hp rows R out Q records zones d0 I g p _ Op Ow _ s t r
(sem_within s1 hp rows R out Q records zones d0 I E s A S) Run).
intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(Nm & Rt).
split;[intros Z;exact(sem_within s1 hp rows R out Q records zones d0 I J z B(Nm Z))|exact Rt].
Qed.
End Encoding.
End QbN9.

Module QcHY.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qay Qbc QbA7.
Import QbN8 QbN9 QawY QbEO QbEP.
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


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return).

Local Abbreviation keys:=(function_body guestFn_htab_keys).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys short_return).
Lemma follow_seq a b (s t:state 64 F):
mapped s ->excludes_site keys_mark keys_allow a=true -> reached(Seq a b)s keys t ->
exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(reach_first _ _ _ _ Rch)as[(Bad & _)|(q & u & C & Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(excluded_reach _ _ keys_closed _ _ _ _ (proj1 M) A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma see_close E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->
Visit((q,Hi 31)::drop q(drop hl E))rest ->
Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(reach_first _ _ _ _ Rch)as[(Bad & _)|(pp & ss & C & Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>
pose proof(excluded_body _ _ keys_closed _ _ _ _ _ _ (proj1 M) A eq_refl)as Off;
pose proof(excluded_reach _ _ keys_closed b (set_locals ls(dec_clock s)) _ _ (proj1 M) Off Tail)as Bad;discriminate Bad end.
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
End QcHY.

Module QcHZ.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qay Qbc QbA7.
Import QbN8 QbN9 QawY QbEO QbEP.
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


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return).
Lemma read_on E x:List.In(x,Reads)E ->VisitCall E(strlit "htab_keys")[Var Local x].
Proof.
intros In s b ls rt S (vs & Args & Look & _) u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & q & Hq & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as <-.
refine(keys_at_call s _ ls b rt M Look _ u Path).
pose proof(read_ready _ _ _ _ _(proj2(proj2 Rd))p q Hq)as(B32 & Row & _).
refine (key_table_rows s hp q M _ B32).
refine(truncate_row_segments s1 s hp q Row(encoding_domain s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(read_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc p q c k Hq Seg)(row_segments_below s1 hp q c k Row Seg)C).
Qed.
Lemma sorted_on E x y:List.In(x,Stor)E ->VisitCall E(strlit "sorted_keys32")[Var Local x;Var Local y].
Proof.
intros In s b ls rt S (vs & Args & Look & _) u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(FLOOKUP(locals s)y)as[tv|]in Args;[|discriminate Args];injection Args as <-.
refine(keys_at_sorted s _ tv ls b rt M Look _ u Path).
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine (key_table_rows s hp r M _ B32).
refine(truncate_row_segments s1 s hp r Row(encoding_domain s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(row_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(row_segments_below s1 hp r c k Row Seg)C).
Qed.
End Encoding.
End QcHZ.

Module Qcgh.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import QcHY QbN8 QcHZ QbN9 QbA7.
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
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);inside.
Lemma account_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return [(strlit "dst",Dst);(strlit "ad",Acct)](function_body guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore) ltac:(eapply(calls_bytes s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_const]).
eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore) ltac:(apply(calls_mark s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(eapply sorted_on;known) ltac:(eapply calls_sorted_keys;known).
vd plus_nine.
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);[inside|vt].
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed _ ((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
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
{ dec0. dec plus_nine. put_with word_at. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(see_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|vt].
vd ltac:(eapply d_reads;known).
vb ltac:(eapply read_on;known) ltac:(eapply calls_read_keys;known).
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_htab_keys) short_return keys_mark keys_allow eq_refl keys_closed);inside.
Qed.
End Encoding.
End Qcgh.

Module Qcgi.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import Qay Qbc QbA7.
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

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb (excluded_entry mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b (set_locals ls(dec_clock s)) target t ->Post t.
Lemma last_loop E I g p J rest:mark(Seq(While g p)rest)=false ->mark(While g p)=false ->
excludes_site mark allow rest=true ->withinb I E=true ->ordinary_with_bytes p=true ->
Triple I p J (fun _=>True) ->withinb I J=true ->visit I p ->visit E(Seq(While g p)rest).
Proof.
intros Sn Wn Off A Op Tp B V s S t Rch.
destruct(reach_first _ _ _ _ Rch)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst.
2:
{ match goal with Run:evaluate _=(None,_)|-_=>
pose proof(mapped_preserved _ _ _ _ Run(proj1(proj1 S)))as M;pose proof(excluded_reach _ _ Good _ _ _ _ (proj1 M) Off Tail);congruence end. }
clear C Rch;rename u into s;apply(sem_within s1 hp rows R out Q records zones d0 I E s A)in S.
remember(clock s)as fuel eqn:Hf;revert s Hf S Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
pose proof(sem_same s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[congruence|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(byte_flow_sound p Op _ _ _ Run)as Fl;
destruct Alt as[->| ->];[refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(sem_within s1 hp rows R out Q records zones d0 I J z B(proj1(Tp _ _ _ Sd Run)eq_refl))|contradiction Fl] end.
Qed.
End Encoding.
End Qcgi.

Module Qc5b.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Import Qbw9 Qcg QbR Qcx Qay Qgh QgV QT.


Import Qbc QbAF Qcgh Qcgi QbN9 QbA7 QbEQ QbJo QbN8.
Definition child_allow (f:funname):= (account_allow f || keys_allow f || bool_decide(f=strlit "sorted_keys32"))%bool.
Lemma child_closed:List.forallb (excluded_entry account_mark child_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition small_account {F}(en:state 64 F):=returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows.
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
on_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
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
- subst u;intros x z v At Run;exact(account_visited X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run).
- let k:=eval hnf in(function_body guestFn_bal_encode_account)in change(function_body guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach account_mark child_allow child_closed a st _ _ ltac:(exact(proj1(proj1 En))) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
End Qc5b.

Module QbTK.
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
Import QuS.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.

Import QJ QFA QbcV.
Section SiteContracts.
Context {F:Type}(root:prog 64)(start:state 64 F).
Theorem body_ok T n f Sp ps body sh:(forall s,reached root start body s ->specs_ok body s T) ->FLOOKUP guest_table f=Some (ps,(body,sh)) ->distinct (map fst ps)=true ->
(forall vs w kx kr,List.map snd ps=List.map (shape_of (a:=64)) vs ->Sp vs w kx kr ->
goes T n body (entry_env ps vs) w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr) ->spec_ok root start f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr At M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as <- <- <-.
assert(En:env_is s (entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP (locals s) x=Some v) by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal (@length _) Sh) as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound body s T n (Ts s At) body s _ w 0 _ _ _ _ (reached_root _ _) M En W (H vs w kx kr Sh S0) r t k E Nt K) as Out;rewrite N.add_0_l in Out.
destruct r as [[]|];cbn [outcome] in Out;try exact Out;try contradiction;destruct Out as(l & w' & _ & _ & Q);exact Q.
Qed.
Theorem goes_work T d p (s:state 64 F) l n:specs_ok root start T ->reached root start p s ->mapped s ->env_is s l ->
(forall w,world_is s w ->goes T d p l w 0 (fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->Qf4.work_at s p n.
Proof.
intros Ts At M E H r t k Run Nt K.
pose proof(goes_sound root start T d Ts p s l _ 0 _ _ _ _ At M E (world_exists F s) (H _ (world_exists F s)) r t k Run Nt K) as Out;rewrite N.add_0_l in Out.
destruct r as [[]|];cbn [outcome] in Out;try exact Out;try contradiction;[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & _ & _ & Q)];exact Q.
Qed.
End SiteContracts.
End QbTK.

Module QcH0.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG Qyj QdG QcG QaKf QyH Qawy QaPo Q76 QaRe QaSj Qa1i Qa6x QbcR.
Import QaTk QbZg.
Import finite_map alist.
Import Qa1i QbcR Qa6y QawY Qae QakC.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Import QaYH QbEQ.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out (dst_arg vs) v k ->kr v w' k.
Definition account_turn:N:=9000010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QaYH.count_table.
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
- intros l0 w2 a0 (-> & j & total' & -> & In & Co);unfold count_table,QaYH.count_table,list_table,outer_env;reduce.
pose proof(cell_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qawy.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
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
- intros l0 w2 a0 (j & total' & -> & In & Co);unfold count_table,QaYH.count_table,list_table,outer_env;reduce.
pose proof(laid_rows _ _ In) as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(Qawy.signed_true j _ ltac:(unfold rows_cap,half in *;lia) G) as [G1 G2].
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
- intros l0 w2 a0 (i & total' & -> & Ir & Co);unfold count_table,QaYH.count_table,list_table,outer_env;reduce.
split;[apply Hx;unfold after,size_rate,account_rows,rows_cap in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qawy.signed_true i _ ltac:(unfold account_rows,rows_cap,half in *;lia) G) as [G1 G2].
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
- intros l0 w2 a0 (i & p & -> & Ir & Pp & Co);unfold count_table,QaYH.count_table,list_table,encode_env,outer_env;reduce.
assert(Gap:w2n p-w2n p0<=domain_top+50) by (destruct Pp as [->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*account_rows) by (apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,domain_top in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word x);panSem.Val (Word y)]) with (panSem.Val (Word y)) in G;cbv beta iota in G.
destruct(Qawy.signed_true i _ ltac:(unfold account_rows,rows_cap,half in *;lia) G) as [G1 G2].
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
intros Count Hx;unfold count_table,QaYH.count_table,list_table;rewrite far_sort_literal.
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
End QcH0.

Module QcH1.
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
Import QkS QFq QuS QFA.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Import Qbw9 Qcg QbR Qcx Qay Qgh QgV QT.


Import QbAF QaOv QbEx QGG Qah QJ Qa6o.



Import QL2 Q5g QacG QaKf Qawy QaPo Q76 QaRe QaSj Qa1i Qa6x QbcR Qa6y.
Import QakC Qxp QtW QcG QaF QaO QgT.

Local Opaque source_work.
Local Abbreviation work_at:=(Qf4.work_at).
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Import Qcw QtV Qb9 Qe4 QawY QbiE QbeL QaYH.
Local Definition sourceBase:N:=2701131776.
Import Qbn2 QbJo QbTK QbEQ QcH0.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached list_tail s (function_body guestFn_bal_encode_account) en ->
returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
QbcV.spec_ok list_tail s (strlit "bal_encode_account") QcH0.account_spec.
Lemma count_ok (s:state 64 F):keys_at_accounts s ->QbcV.specs_ok list_tail s count_table.
Proof. intros A;refine(QbcV.specs_cons _ _ _ _ _ (Accounts s A) _).
exact(QbcV.lift_specs _ _ _ (QaYH.count_table_ok F)).
Qed.
Lemma tail_short_work (s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\table_count s tab(layout_capacity 24)) ->
work_at s list_tail few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le);rewrite account_rows_checked in Le.
destruct(values_exist F s [strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar [|i [|cap [|sr [|? ?]]]]];try discriminate L.
refine(QbTK.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap (count_ok s Cap) (reached_root _ _) M En _);intros w (Wm & Wg);destruct Slot as(_ & Slot).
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
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaC4.access_list_shape in *;unfold QaC4.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply work_cast.
apply dec_work;intros sr E1.
pose proof(QaC4.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(table_address r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaC4.one_shape _ _ _ E1)))as At1.
apply dec_work;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaC4.one_shape _ _ _ E2)))as At2.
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
unfold QaC4.second_part in *;apply dec_work;intros ar E5.
pose proof(QaC4.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:gas_cell s4 bs 8=gas_cell en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold contained_word.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as (Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(table_address r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaC4.one_shape _ _ _ E5)))as At5;clear At4.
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
End QcH1.

Module QdJi.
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
Import QN QT QU Qcy Qfi QZ QaI QaT QaA Qau QaC QmB Qa8 QbQ.
Import QY9 Qcs QfG QaZ QXm.
Import QY Qaj Qci QJI Qc9.
Import Qah Qad Qae QaG Qam Qfu QyP Qpd QaeU.
Import QNY QOc.
Import QN6 Qafs Qo0 QN5.
Import alignment.
Import Qar Qb0 Qof QXP QAy QQN Qh4 QiX Qd1 Qef QaX QAA QfW Qh7.

Import Qfu Qo0 QKc.
Import Qqq QyP Qpd Qti Qdw Qba QVz Qafc Qadb Qbw.
Import Qe4 Qg5 Qej QcO Qj1 QkO Qi7 QcE Qe7.
Import QwB QcS QaD Qad5 Qaf QbA QG.
Import Qf0 QhE Qt1 QRb QaeG.

Import Qht.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaT.
Import Qat QaA Qer Qf3 QJ QaG Qam QbH QqN QN2 QCn Qcf.
Import QQA QmO Qb9 QmB QNY QaeV QN5 QOc QQE.
Import SourceSemantics.
Import extra.
Import Qht Qcs QCn Qf3 QaA QmB QN2 QqN.

Import Qej.
Import QaeW.
Import Qkq Qg2 QdS QaN QlK Qof.



Import QZI.

Import QaF QaO QqM Qj2 Qgz QdG Qm5 Qft QfY QaB Qkl Qa6.
Import Qaq QcP Qha Qji QgY Qi1 Qhf QjP Qpu QqK Qdt QlB.
Import Qsy QCd QFw Qa1 QgB Q0F QadS Qsk QiT QUu Qaas.
Import QUC Qh9 Qju QTs Qae8 QtQ Qf4 QlC QeN Qab4 QR0 Qra.
Import QT0 QBo QTJ QhM QVc QCy QUW QW5 QW6 QYH.
Import QD6 QTK QjW QRB QRs Q38 QkE Qjj Qadl Qab3 QXO.
Import QB2 Q1P QWw Qafl Qagc Qaha QsL QZk Qagw Qahb QagR.
Import QahP Qagb Qahf QJ5 QahR Qacl QahS QZQ QoY Q2F.
Import QahQ QahT QKg QGo Qpz QkD QJo QIM QJu.
Import Qp4 QJA Qtl QFh Qfp Qeb QHr QJk QJG QnZ QJw QKb.
Import QaH QJ4 QgW Qaw Qa2 QHu QKB QJN QuZ Qabs.
Import QOC Q5L QafQ Qagy Qagz QabQ Qacm Qahx QOq Qahy QafR.
Import Q46 Q0t QrC QMF QGj QRA QUK.
Import QMZ Qvj Qahg Qey Qjq Qaik QahC Q77 QBC QEW.
Import Q7N Q52 QIi QNN Qah3 Qagd QahB QMG QMH.
Import QKS QMY QNb QM2 Qlw Qwo QNV Qbi Q1A QagW.
Import Q5k Qb9 QaJ.

Import Qag Qcc QaM QbP QeZ Qdg QcD Qbs Qch Qjc Qai QbN.
Import Qgc QfE QbY Qaa QjC Qj9 Qka QjE Qg4 Qib.
Import QcF QhO Qg3 Qkb QjQ Qke Qgf QiK QjN Qkg.
Import Qkh QjS QcQ QkR Qlk Qrb Qbx QjB Qqh Qoc.
Import QiS.
Import Q1S QHJ.

Import Ql2.

Import QYI Qajs QakD QCW.
Import QvD.

Import Base.
Import Qi3 Qhz Qoq QDd QHv QLI QLV QIR QcL Qeu Qalz QaY.
Import Qcp QJb QLe QKH QMk QNI QaiT QIX QHe Qkc Qgt.
Import QeT QdK Qay Q9I Qan QbX QAg QGf Qa0 Qbm.
Import QalC QvD Ql2 Q1S.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qal8 Qab Qqa QQC Qd4 Qtj QbG Qbo ProtectedGlobal.
Import Qd0 Q4T Qao Qcv Q9p.
Import QaaS QTL Q3l Q8Z Qmx Qai9 Q0W Qaj8 Qbn.
Import QnG Q5k.


Import QnC Qa5 Qkk Qih Qgb QSu QSC Qbh QuB Qem QaL QaS.
Import QwI QbL QeA Qjg QlF.
Import QlH Q6N Qh2 QdK Qid.

Import QaeH Qei.
Import list.

Import QadF.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qayq QiB QtV QfF Qcw QG Qeu Qar Qtb Qdf QaDf QaBG QaDg Qsb QhU QQ QeT Qd4.

Import Qavl.
Import Q9x QawX Qapz Qawv.
Import QaSh.
Import Qdv QaB QsP QsB QjS QcQ.
Import Qh2 Q6N.
Import QayX QaTh.
Import QaOv.

Import QmO QqN QCn QnG.
Import Qk8.
Import QaZZ QlH Qre QvD Qwh Qpd Qfu QyP.
Import Qht QN6 QNY QN5 QOc Ql2 QHJ Qam.

Import QaYD QaXd QaZ0 Qa3D Qfx QkK QcR Qat QaM.

Import Qa46 Qa47 Qac QkD QhI QaRp Qe4 Qb9 Qef QkS Qae Qad.


Import Qa6p QGn QMl Qf3 Qfx.

Import Qa7N QjD.

Import Qa9u Qbbg.

Import Qbw9 Qcg QbR Qcx Qay Qgh QgV QT.


Import QbAF Qcgh Qcgi QbN9 QbA7 QbJo QbN8.
Import QbEx Qc5b QcH1.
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
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);inside.
Local Ltac vsq T:=eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account [] access_tail.
Proof.
unfold access_tail.
vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_const|known]).
vb ltac:(vi) ltac:(eapply calls_account_keys;known).
vsq ltac:(eapply t_call;eapply calls_sort_keys;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed _ [(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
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
eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(last_loop s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed _ [(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
bind_with ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi) ltac:(eapply calls_get_account;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]) ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) small_account account_mark account_allow eq_refl account_closed);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y (u:state 64 F) hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M & _ & (hp & rows & Q & parts & records & zones & _ & Rd & Wc) & _).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M (n2w 0) s _).
split;[exact(encoding_start X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_ & _ & _ & _ & _ & H & _ & _);exact H|intros x c []]].
Qed.
End QdJi.

Module QcrA.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG Qyj QdG QcG QaKf QyH Qawy QaPo Q76 QaRe QaSj QbEQ.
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
(forall j cs w1 w' k,w2n r+9<=w2n cs<=domain_top+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn (items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (inner 0 (account_loop 0)) (items_env (n2w 0) cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=domain_top+100 /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold domain_top in *;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0 (j & cs & w1 & -> & Fc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold item_rate,domain_top in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcrA.

Module QcH2.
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
Import QkS QFq QuS QFA.
Import QL2 Q5g QacG Qyj QdG QcG QaKf QyH Qawy QaPo Q76 QaRe QaSj QbEQ QcrA.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QuS.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition slots_env (i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 80 n) (account_loop 0) (slots_env (n2w 0) q0 w0 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(0?=40)=Lt) end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a0+4860000000000000) _ _ _ _ _).
* sums;unfold domain_top in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=domain_top+41) by (sums;unfold domain_top in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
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
End QcH2.
