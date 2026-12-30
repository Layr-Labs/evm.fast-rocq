From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0171 ProofBatch0172Heap.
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
Module RateScan.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.
Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.
Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.
Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.
Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Import Qb0I QbQ9 Qbbt Qb7w QcAB.
Open Scope N_scope.
Import QcAC.
Import HeapWS Qco2 HeapRead HeapRows Qdhv QhU.

Import ProtectedGlobal.
Local Definition sys_body:=Yh guestFn_process_unchecked_system_transaction.
Local Opaque evaluate Yi guestAst source_work.
Definition lean_extra:N:=2000000000000.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition index_body:=Yh guestFn_idx_start_storage.
Definition add_body:=Yh guestFn_add_storage_write.
Definition remove_body:=Yh guestFn_remove_storage_write.
Definition quotes:=Eval vm_compute in
 (row_quote index_body,row_quote add_body,row_quote remove_body,stride_quote add_body).

Definition index_raw:=Eval vm_compute in match row_quote index_body with Some n=>n|None=>0 end.
Definition add_raw:=Eval vm_compute in match row_quote add_body with Some n=>n|None=>0 end.
Lemma index_raw_ok:row_quote index_body=Some index_raw.
Proof. vm_cast_no_check(eq_refl(Some index_raw)). Qed.
Lemma add_raw_ok:row_quote add_body=Some add_raw.
Proof. vm_cast_no_check(eq_refl(Some add_raw)). Qed.
Definition index_fee:=Eval vm_compute in N.max Ya46 (index_raw-lean_extra*32).
Definition insert_fee:=Eval vm_compute in N.max add_fee (add_raw-lean_extra*8).
Lemma index_fee_ge:Ya46<=index_fee.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma insert_fee_ge:add_fee<=insert_fee.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma index_present:exists n,row_quote index_body=Some n /\ n<=index_fee+lean_extra*32.
Proof. exists index_raw;split;[exact index_raw_ok|apply N.leb_le;vm_cast_no_check(eq_refl true)]. Qed.
Lemma add_present:exists n,row_quote add_body=Some n /\ n<=insert_fee+lean_extra*8.
Proof. exists add_raw;split;[exact add_raw_ok|apply N.leb_le;vm_cast_no_check(eq_refl true)]. Qed.
Lemma remove_keeps:globals_check (strlit "heap_ptr")
 (routine_keeps_global (strlit "heap_ptr") 8) remove_body=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma remove_same {F}(s t:state 64 F)r:mapped s ->
 evaluate(remove_body,s)=(r,t) ->room t=room s.
Proof.
intros M E;unfold room,YwO.
rewrite(globals_check_sound _ _ (Yvk (strlit "heap_ptr") 8) _ remove_keeps s t r (proj1 M) E).
reflexivity.
Qed.
Lemma remove_settled {F} root (start:state 64 F) C D b:
 (forall s,reached root start remove_body s ->calm s remove_body b) ->
 settled root start C D remove_body b.
Proof.
intros P s t r k Re M H E S W.
pose proof(remove_same s t r M E)as Eq.
split;[pose proof(P s Re M H t r k E S ltac:(lia) W);rewrite Eq;lia|].
exact(proj2(Yip remove_body s t r ltac:(vm_cast_no_check(eq_refl true)) M H E (Yaeo r S))).
Qed.

Lemma Yf2Q {F} root(start:state 64 F)C1 C2 q n b d:Ych C1 root start q n ->floor_ok q=true ->n<=b+C2*d ->
(forall s t r,reached root start q s ->mapped s ->has_heap s ->evaluate(q,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s) ->
(forall s,reached root start q s ->calm s q b) ->settled root start C1 C2 q b.
Proof.
intros P Fl Le Gap Q s t r k Re M H E S W.
destruct(Yip _ s t r Fl M H E(Yaeo r S))as(Rt & Ht);split;[|exact Ht].
destruct(Gap s t r Re M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X & _);unfold owed in X;rewrite(Yaeo r S)in X.
assert(C2*(room t+d)<=C2*room s)by(apply N.mul_le_mono_l;lia).
rewrite !N.mul_add_distr_r in *;rewrite N.mul_add_distr_l in *;lia.
Qed.

Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some index_fee else if bool_decide(f=strlit "add_storage_write")then Some insert_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=index_fee) \/(f=strlit "add_storage_write" /\n=insert_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.


Section Changing.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ych witness_rate root start p n.
Lemma index_settled:
 (forall s,reached root start index_body s ->calm s index_body Ya46) ->
 settled root start witness_rate lean_extra index_body index_fee.
Proof.
intros P;destruct index_present as(n & Q & Le).
refine(Yf2Q root start _ _ _ n _ 32 (Quote _ _ Q) _ Le _ _).
- vm_cast_no_check(eq_refl true).
- intros s t r _ M H E S;exact(YezD s t r M H E S).
- intros s At M H t r k E S X W;exact(N.le_trans _ _ _ (P s At M H t r k E S X W) index_fee_ge).
Qed.
Lemma add_settled:
 (forall s,reached root start add_body s ->YEs(globals s)) ->
 (forall s,reached root start add_body s ->calm s add_body add_fee) ->
 settled root start witness_rate lean_extra add_body insert_fee.
Proof.
intros Al P;destruct add_present as(n & Q & Le).
refine(Yf2Q root start _ _ _ n _ 8 (Quote _ _ Q) _ Le _ _).
- vm_cast_no_check(eq_refl true).
- intros s t r At M H E S;exact(Yhxd s t r M H (Al s At) E S).
- intros s At M H t r k E S X W;exact(N.le_trans _ _ _ (P s At M H t r k E S X W) insert_fee_ge).
Qed.
End Changing.

Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque row_quote QcSs.Yb2t YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Theorem Ylsw:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YfcL(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_cast_no_check(eq_refl(Some Qqf.decoder_body))).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YoE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_idx_start_storage)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(index_settled YbX z Inner _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_add_storage_write)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(add_settled YbX z Inner(fun y Ry=>Yg1g y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_cast_no_check(eq_refl(Some(Yh guestFn_remove_storage_write)))).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(remove_settled YbX z _ _ _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.

End RateScan.

Module RepeatCost.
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
Import QcAM QJ Qaa QiJ Qh4 Qbx8.

Import Qdga.
Local Opaque item_cost slices_cost evaluate Yi guestAst source_work.
(* A successful iteration pays only the success branch of tx_fixed_bytes. *)
Definition again:=item_cost+2*slices_cost+field_cost+10000+hash_step*slots_most.
Lemma repeat_vc vs w:List.length vs=3%nat ->
 goes list_specs 60 records_round (ZIP(List.map strlit["i";"recs";"lst"],vs))w 0
 (fun _=>True)(fun _ _ _=>True)(fun _ _ k=>k<=again)(fun _ _ _=>True).
Proof.
intro L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kn:=fun k:N=>k<=again).
assert(Hn:forall k,k<=again ->kn k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=again)with(fun(_:env) (_:world)=>kn).
clearbody kn.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try exact I.
match goal with |- goes _ _ _ _ _ ?t _ _ _ _=>
assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in *;lia);
revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j & In' & -> & Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
apply kept_turn;[exact I|reduce;split;intro G].
all:mwalk;try exact I;try solve[apply Hn;unfold after,again,hash_step in *;lia].
next_element In' j;unfold after,hash_step in *;lia.
Qed.
Lemma repeat_paid F (s t:state 64 F) r k:mapped s ->
 evaluate(records_round,s)=(r,t)->(r=None \/ r=Some panSem.Continue)->
 source_work YI records_round s=Some k ->k<=again.
Proof.
intros M Run R W.
destruct(YbAP F s (List.map strlit["i";"recs";"lst"]))as(vs & L & En).
pose proof(goes_sound list_specs 60 (list_specs_ok F) records_round s _ _ 0
 _ _ _ _ M En (@YNF F s) (repeat_vc vs _ L) r t k Run
 ltac:(destruct R as[->| ->];discriminate) W)as Out.
rewrite N.add_0_l in Out;destruct R as[->| ->];cbn[outcome]in Out;
 [destruct Out as(l & w & _ & _ & P);exact P|contradiction].
Qed.
End RepeatCost.

Module RepeatLoop.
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
Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S.

Local Opaque evaluate Yi guestAst source_work.
Theorem split_loop {F} C D d root(start:state 64 F)g body price normal:floor_ok body=true ->1<=d ->
Ych C root start body price ->
(forall (s u:state 64 F) r k,mapped s ->evaluate(body,s)=(r,u) ->
(r=None \/r=Some panSem.Continue) ->source_work YI body s=Some k ->
k+C*room u<=normal+C*room s) ->
YI(While g body)+normal<=D*d ->
(forall s v r u,reached root start(While g body)s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->
evaluate(body,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+d<=room s) ->
Ych(C+D)root start(While g body) (2*YI(While g body)+price).
Proof.
intros Fl Pos Pay Back Rate step s;remember(room s)as n eqn:Rn;revert s Rn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> Re M H r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as -> _;contradiction).
pose proof(step _ _ _ _ Re M H G Nz B)as next.
destruct(YaQ YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X & Y);change(room(dec_clock s))with(room s)in X.
pose proof(Yip body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite <-Ybn,J in W.
pose proof(Back (dec_clock s) u res j M B)as NextCost;change(room(dec_clock s))with(room s)in NextCost.
destruct res as[res|];[destruct res|];cbn[YmW]in W;cbn[owed resumes]in X;
try solve[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low' & _));nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(NextCost ltac:(auto) J)as Paid;pose proof(next ltac:(auto))as smaller;
destruct(YaQ YI(While g body)u)as[h Hw];
destruct(IH(room u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YP _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2 & Y2);
rewrite Hw in W;injection W as <-;split;[|exact Y2];
assert(D*(room u+d)<=D*room s)by(apply N.mul_le_mono_l;exact smaller);nia.
Qed.
 
End RepeatLoop.

Module RateHashes.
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
Definition decode_rate:N:=Eval vm_compute in(YI(While records_test records_round)+RepeatCost.again)/32+1.
Definition list_prices:=YaZ(YbQo |+ (strlit "rlp_list_to_slices",QbRb.slices_cost) |+ (strlit "decode_blob_hashes",QcAM.hashes_price) |+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost)).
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
refine(YmI _ _ _ _ _ _ _ scalar_wide_decl(wide_work F)).
refine(YmI _ _ _ _ _ _ _ QcAM.hashes_decl(QcAM.hashes_work F)).
exact(YmI _ _ _ _ _ _(YcBQ F)QcAM.slices_decl(QbRb.slices_price F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true /\floor_ok grants_round=true /\floor_ok versioned_round=true /\floor_ok YbHK=true.
Proof. repeat apply conj;vm_cast_no_check(eq_refl true). Qed.
Example Yatt:YI(While records_test records_round)+RepeatCost.again<=decode_rate*32 /\YI(While grants_test grants_round)+grant_step<=decode_rate*96 /\
YI(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat apply conj;apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Example quotes_checked:loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)=Some records_paid /\
loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid /\
loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid /\
wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid /\
loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid /\
loop_quote hashes_rate[]rounds_flat YRp=Some hashes_flat.
Proof. Local Transparent list_prices.
repeat apply conj;match goal with |- _=Some ?n=>vm_cast_no_check(eq_refl(Some n))end. Qed.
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
refine(RepeatLoop.split_loop 0 decode_rate 32 root start records_test records_round record_step RepeatCost.again(proj1 round_floors)ltac:(lia)
(YFS 0 root start records_round record_step(proj1 round_floors) (Yfu _ _ _ _(record_work F))) _ (proj1 Yatt)_).
{ intros s u r k M E R W;rewrite !N.mul_0_l,!N.add_0_r;exact(RepeatCost.repeat_paid F s u r k M E R W). }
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
Proof. exact QdV6.transaction_rlp_decl. Qed.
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

End RateHashes.

Module RateTerminal.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.
Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.
Import QDk.
Open Scope N_scope.
Import HeapWS Qco2 Qws Q5l QuR.
Import QcSs HeapWS Qco2.

Import Qgi Qgl.
Definition economical_price:=Eval vm_compute in HeapPairing.value(HeapRead.entry_rate witness_rate).
Lemma priced:HeapRead.entry_rate witness_rate=Some economical_price.
Proof. vm_cast_no_check(eq_refl(Some economical_price)). Qed.
Theorem economical_rate:covered_starts(fun _ _ s0 k=>Ych witness_rate QG.entry_call(set_clock k s0)Yi1 economical_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ decoder_capped ws_environment));intros input ctxt s0 k(D & Env).
refine(HeapRead.entry_rate_ok QG.entry_call(set_clock k s0)witness_rate(N.le_refl _)Env _ _ priced).
intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)
 by(vm_cast_no_check(eq_refl(Some Qqf.decoder_body))).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End RateTerminal.

Module RateSigner.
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
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.
Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Import Q1d.
Import QIB.
Import Q3f.
Import Qacy.
Import Qbvn Qb0O.
Import ListNotations.

Definition lean_rate:N:=RateScan.lean_builder_rate.
Local Abbreviation ws_quote:=(grow lean_rate(known(Yeg extras)sharp_rows)Yii 100%nat[]
 (Yh guestFn_ws_get_account_optional)).
Definition ws_fee:=Eval vm_compute in HeapPairing.value ws_quote.
Lemma ws_ok:ws_quote=Some ws_fee.
Proof. vm_cast_no_check(eq_refl(Some ws_fee)). Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(Ycg root start)extras ->
Yfc lean_rate root start(strlit "ws_get_account_optional",([top],ws_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)Qb0O.ws_decl)).
subst body;exact(grow_ok lean_rate _ _ root start(YmZ root start extras G) (Yot root start)100%nat _[]_ s ws_ok R M H(knows_none F s)).
Qed.
Definition YhE2:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition Yebm:=YkZ lean_rate(known(Yeg extras)sharp_rows)Yii 200 YhE2[(strlit "ws_get_account_optional",([top],ws_fee))].
Definition Yebn:=walk lean_rate(known(Yeg extras)sharp_rows)Yii Yebm 200[].
Import Qh4 Qt9 QJv QbL1 QDV Qb0M QbVs QaSQ QdeE QUg QuR QdUc.

Definition preferred:=low_rate Yebn lean_rate YcBy.
Definition conservative:=Q6k.YbFr lean_rate YcBy.
Definition signer_quote:=match preferred with Some n=>Some n|None=>conservative end.
Definition signer_flat:=Eval vm_compute in HeapPairing.value signer_quote.
Lemma signer_checked:signer_quote=Some signer_flat.
Proof. vm_cast_no_check(eq_refl(Some signer_flat)). Qed.
Local Opaque low_rate Q6k.YbFr Yeg YkZ grow walk.
Theorem signer_delegation:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)signer_flat).
Proof.
intro O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|exact(List.Forall_inv_tail(G s At))]. }
assert(Env:Ykr (Yh guestFn_set_delegation)s(YaZ YcBy)).
{ refine(QuR.put_given _ _ _(strlit "recover_authority",YaK0) (YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm))_).
refine(YhB _ _ "recover_authority" _ _ _(Yfu _ _ _ _(Yg7i _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end. }
pose proof signer_checked as CheckPrice;unfold signer_quote in CheckPrice.
destruct preferred as[n|]eqn:Q.
2:{ unfold conservative in CheckPrice;exact(Q6k.Yeni _ _ _ _ Env _ CheckPrice s(reached_root _ _)). }
injection CheckPrice as ->.
assert(Ge:List.Forall(Ycg(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YhB _ _ "calculate_blob_gas_price" _ _ _(Yfu _ _ _ _(QbiZ.sharp_blob_price _)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) end|constructor;[apply leaf_given|constructor]]. }
assert(Rs:List.Forall(Yfc lean_rate(Yh guestFn_set_delegation)s)Yebm).
{ unfold Yebm;apply Yup;[exact(YmZ _ _ _ Ge)|apply Yot|].
constructor;[exact(ws_entry _ _ Ge)|constructor]. }

refine(low_rate_ok Yebn(Yh guestFn_set_delegation)s lean_rate YcBy Env _ _ Q s(reached_root _ _)).
intros p n W z Re M H;unfold Yebn in W;exact(Qts.walk_ok lean_rate _ Yii _ _ _(YmZ _ _ _ Ge) (Yot _ _)Rs 200%nat p[]n z W Re M H(Qnj.knows_none _ z)).
Qed.
End RateSigner.

Module RateFrames.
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
Import Qbvl Qbvg Qbmm Qaxk.

Import Qb0.
Definition frames:=Yh guestFn_run_frames.
Definition mark(p:prog 64):bool:=match p with
 |Dec x _ _ (Seq (While _ (Dec y _ _ _)) _)=>bool_decide(x=strlit "go")&&bool_decide(y=strlit "done")
 |_=>false end.
Lemma cap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start frames u ->room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ refine(YkX mark start u frames 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_cast_no_check(eq_refl true).
- vm_cast_no_check(eq_refl true).
- vm_cast_no_check(eq_refl true).
- intros tag;destruct tag;reflexivity.
- intros tag tail;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(YD9 u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Definition R_exec:=RateSigner.lean_rate.
Definition reserve (old rate bound:N):=(old-rate)*bound.
Lemma transfer {F}(s:state 64 F)p b old rate bound:
 rate<=old ->room s<=bound ->Yga old s p b ->
 Yga rate s p (b+reserve old rate bound).
Proof.
intros Le Cap P r t k E Nt W;destruct(P _ _ _ E Nt W)as(X & H);split;[|exact H].
unfold reserve,owed in *.
pose proof(N.mul_le_mono_l _ _ (old-rate) Cap)as D.
assert(S:old*room s=rate*room s+(old-rate)*room s).
{ rewrite <-N.mul_add_distr_r;f_equal;lia. }
pose proof(N.mul_le_mono_r _ _ (room t) Le);destruct(resumes r);lia.
Qed.
Definition premium:=Eval vm_compute in reserve QNZ.lean_rate R_exec 251658241.
Definition open_frames_total:=QdVk.open_frames_total+premium.
Definition joint_frames_total:=QdYk.joint_frames_total+premium.
Lemma reach_cap:covered_starts(fun _ _ s0 k=>forall u,
 reached QG.entry_call(set_clock k s0)frames u ->room u<=251658241).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & Facts).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
exact(fun u=>cap _ u M B U P).
Qed.
Import Qam Q0K Qt9 QmQ Qaa.
Lemma open_frames_hold:Yjj YDV YDg ->YJF ->
 covered_starts(fun _ _ s0 k=>Ych R_exec QG.entry_call(set_clock k s0)frames open_frames_total).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _ reach_cap(QdVk.YjRt A C))).
intros input ctxt s0 k(L & F) s At M H.
exact(transfer s _ _ QNZ.lean_rate R_exec _ ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))
 (L s At)(F s At M H)).
Qed.
Lemma joint_frames_hold:Yjj YDV YDg ->YJF ->
 covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Yd1 row ->
 evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->
 Ych R_exec Yar sys frames joint_frames_total).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _ reach_cap(QdYk.joint_frames_hold A C))).
intros input ctxt s0 k(L & F) row fin sys Site Run Seen s At M H.
exact(transfer s _ _ QNZ.lean_rate R_exec _ ltac:(apply N.leb_le;vm_cast_no_check(eq_refl true))
 (L s (Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Seen At)))(F row fin sys Site Run Seen s At M H)).
Qed.
End RateFrames.

Module RateModexp.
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
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.
Open Scope N_scope.
Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import QIB QbkF QaYj Qtx QazU QamD Qawg.
Import Qa3E QaWw.
Import Qdeq Qa0G QczN Qbye.

Import QNZ.
Definition price:=Eval vm_compute in HeapPairing.value (tier HeapPrecompile.lean_rate QdYl.YfPY no_loops 100%nat[] (Yh guestFn_pre_modexp)).
Lemma checked:tier HeapPrecompile.lean_rate QdYl.YfPY no_loops 100%nat[] (Yh guestFn_pre_modexp)=Some price.
Proof. vm_cast_no_check(eq_refl(Some price)). Qed.
Lemma paid {F} root(start:state 64 F):
Ych RateFrames.R_exec root start(Yh guestFn_pre_modexp)price.
Proof.
refine(HeapPrecompile.grown_paid root start QdYl.YfPY _ _ _ checked).
unfold QdYl.YfPY;apply least_holds;[exact(YmZ root start[] (List.Forall_nil _))|].
apply fine_rows;apply known_ok;exact(proj1(YcmP F))||exact(proj2(YcmP F)).
Qed.
End RateModexp.

Module RateCharge.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaRr QcSe.
Import QGl QbMt.
Import Qh4 QiJ Qbvl RateHashes.
Lemma discounted C D a b ov p q r i j k:
D<=C ->q+400<=p ->
i+D*q<=a+D*p ->j+C*r<=b+C*q ->k=ov+i+j ->
k+C*r<=ov+a+b-(C-D)*400+C*p.
Proof. intros CD Grow I J Eq;pose proof(N.mul_le_mono_l _ _(C-D)Grow);nia. Qed.

 
Definition row_fee C b:=Yb1R+transaction_paid+b-(C-decode_rate)*400.
Lemma row_paid {F} (start st u:state 64 F)C b:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yd1 st ->evaluate(Yd1,st)=(None,u) ->
has_heap st ->decode_rate<=C ->Ych C Yd1 st Yar b ->
Yga C st Yd1(row_fee C b).
Proof.
intros M B U P At Run Hs CD Pay r t k E Nt W.
rewrite Run in E;injection E as <- <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ybtj start st 0 M B U P(N.le_0_l _)At)as(h & fp & sp & Ptr & Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low & High & _);change(Yo st h)in Ph.
destruct(YbEt st u k(proj1 Ms)Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & Dw & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & Jw & To & Sum).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Yau9 decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1 & (H1 & _) & (_ & Top & _) & Grow1 & _).
assert(Hd:has_heap decode)by(unfold has_heap;rewrite G1;exact Hs).
destruct(RateHashes.transaction_ok _ _ decode(reached_root _ _)Md Hd _ _ _ Dec ltac:(discriminate)Dw)as(X & Y).
assert(He:has_heap entry)by(unfold has_heap;rewrite G2;exact(Y eq_refl)).
destruct(Pay entry To(path_mapped _ _ _ _ Ms To)He _ _ _ Tx ltac:(discriminate)Jw)as(A & Z).
split;[|intros _;unfold has_heap;rewrite G3;exact(Z eq_refl)].
cbn[owed resumes]in X,A|-*.
unfold room in X,A|-*;rewrite G1 in X;rewrite G2 in A;rewrite G3.
apply(discounted C decode_rate transaction_paid b Yb1R(room st)(room dend)(room z)d j k CD);[|exact X|exact A|exact Sum].
change(w2n h1<=w2n Yy)in Top.
rewrite(YD9 st h Ph ltac:(lia)),(YD9 dend h1 H1 Top);lia.
Qed.

End RateCharge.

