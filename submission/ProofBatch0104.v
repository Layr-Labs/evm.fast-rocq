From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0053 ProofBatch0009 ProofBatch0035 ProofBatch0054 ProofBatch0067 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0068 ProofBatch0043 ProofBatch0052 ProofBatch0013 ProofBatch0000 ProofBatch0055 ProofBatch0015 ProofBatch0014 ProofBatch0030 ProofBatch0004 ProofBatch0063 ProofBatch0023 ProofBatch0005 ProofBatch0046 ProofBatch0078 ProofBatch0072 ProofBatch0049 ProofBatch0018 ProofBatch0071 ProofBatch0073 ProofBatch0076 ProofBatch0080 ProofBatch0066 ProofBatch0024 ProofBatch0042 ProofBatch0001 ProofBatch0089 ProofBatch0070 ProofBatch0103 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0006 ProofBatch0037 ProofBatch0036 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0022 ProofBatch0016 ProofBatch0058 ProofBatch0079 ProofBatch0059 ProofBatch0027 ProofBatch0012 ProofBatch0028 ProofBatch0011 ProofBatch0003 ProofBatch0045 ProofBatch0060 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0041 ProofBatch0019 ProofBatch0061 ProofBatch0065 ProofBatch0056 ProofBatch0077 ProofBatch0075 ProofBatch0093 ProofBatch0084 ProofBatch0082 ProofBatch0083 ProofBatch0087 ProofBatch0074 ProofBatch0088 ProofBatch0064 ProofBatch0020 ProofBatch0086 ProofBatch0062 ProofBatch0091 ProofBatch0092 ProofBatch0094 ProofBatch0097 ProofBatch0101.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module QbLT.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import QczE Qaiu.
End QbLT.

Module Qcmj.
Import Qbd Q1y Qaw Qam.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcn.
Import Qbi QaH Qdd.
Import Q1R Qd1 Qb0 Qh3 Qaxs.
Import QaDd QaeF Qal7 QRI Qhw QfE QawI Qpg.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
Import QaX.
Import Qcmi QPs.
Theorem resident_builder_storage_read_growth input ctxt s0 k sys s t lower bs bo out hp r key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_pre_tx_storage)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
resident_read_key hp r key ->
(forall before mid q,reached (function_body guestFn_get_pre_tx_storage)s after_storage_mark before ->retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(storage_lookup_frame_reached_read (function_body guestFn_get_pre_tx_storage) s s t key rv (reached_root _ _) (proj1 Ms) A Run)
as[Frame|(en & fin & before & last & val & Visit & Entry & Addr & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,r;split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];split;[exact(truncate_row_frame s t hp r Frame Link)|exact(retained_read_row_frame s t hp bo out bs r Frame Row)].
- pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(truncate_row_frame s en hp r Entry Link)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in Ms;rewrite <-Entry in H,Ms.
destruct(resident_record_pre_state_read_growth en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)
as(mid & q & Ptr & Am & Span & Address & Loc & New & Kept).
pose proof(retained_read_row_frame fin before mid bo out bs q Back Kept)as Ready.
pose proof(truncate_row_frame fin before mid q Back New)as Linked.
change(heap_ptr_at(state_frame fin)mid)in Ptr;rewrite <-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((function_body guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((function_body guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(storage_witness_retains_read_index input ctxt s0 k sys before last lower bs bo out mid q rv D
Sys Site U P Ready Linked Ptr Am (proj2 Span) Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address) Read End)
as(stop & HP & Align & Bound & L & R).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];split;[exact(truncate_row_frame last t stop q Exit L)|exact(retained_read_row_frame last t stop bo out bs q Exit R)].
Qed.
End Qcmj.

Module QbLU.
Import QbVh.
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
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qbd Q1y Qaw Qam QaY Qfq Qai QeB QZ QfV QfN QN.
Import QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA.
Import Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay Qbb Qbr.
Import Qfa QG Qbm QbN QeG Qau QQ Qao Qa1 Qag Qaj Qaa.
Import QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae.
Import Qan QbR Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD.
Import QcF Qbc Qcr Qdi QdP Qb9 QdA Qav QY Qat QdZ Qap.
Import Qdd QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo.
Import QfO QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT.
Import Qfv QfA Qd5 QeV Qgd Qge QaP Qf8 Qgg Qcg Qax Qgn.
Import Qgl Qgm Qfs QaA Qek Qgp Qgi Qc2 QfX QcT Qgq Qgj.
Import QfP QfI QfJ Qbu Qb7 Qdz Qgs Qb4 Qf9 Qfz QbF QgH.
Import Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qb2.
Import Qgr Qc4 QcV QdN Qac Qaz QeI Qet Qa2 Qar Qcd Qd3.
Import QdC Qe2 QaE Qbj QaR Qcq QcO QaX Qey Qgx QbH QbT.
Import QeM Qdq Qbe QbI Qfk Qb8 Qhj Qil Qe8 Qcx QcB QcX.
Import Qe3 Qfg Qcb Qb6 Qia Qfy Qcn Qbi QaH Q1R Qd1 Qb0.
Import Qh3 Qaxs QaDd QaeF Qal7 QRI Qhw QfE QawI Qpg QaF8.
Import QaKu QaHK QaJe QaFx QamL QaKv QafS QdK Qdg Qg4 Qkq.
Import Qjt Qbn QaG QjC QbS QpG QaB Qcc QaM QbP QaC.
Import QfY QeZ QcD Qba QaI Qbs Qjc Qf0 Qgc Qj9.
Import Qka QhE Qe7 Qcf QcE QcS QjE Qib Qfp QhO Qg3 QeN.
Import Qkb Qg2 QdS QjQ Qke Qeb Qgf QiK QjN Qkg.
Import Qkh QjS Qej Qe4 QcQ Qdt QkR Qdw QiT QfW Qh7.
Import QjW QkE Qju Qh9 Qjj QhM Qg5 QQi QPZ Qjq QCW QVx.
Import Qi7 QaJI Qjb.
Import QjB QaT QgO QaI8 QaKq QiS QaKn Qard QHg QsA Qby.
Import QiM Qef Qjd QaHd QaB9 Qcy Qfi QmB Qa8 QbQ QY9 Qcs.
Import QfG QaZ QXm QkD Qd0 Qo0 Q4T Qi3 Qoq Qfu Qbx QVz.
Import Qeu QUD Qdj Qbo Qali QasX QGK QaA9 Qd4 QUV Qaw5.
Import Qrm QaJK QbX QvI QaB7 QAg QaB8 QaBa QaHL QFW QqN QEQ.
Import QaAi QavU QlK QOi QeU QkT QgP QbV Qhn QjG Qiv.
Import Qig Qkm Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 QeC Qda Qgb Qj5 QiY QlD Qkn QeR QdQ QkU.
Import Qaq Ql4 Qmv Qgt Qci Qld QjD Qjh Qa6 Qer QlY.
Import QlS Qk5 Qmi Qmh QmW Qmk Qmr QlO Qmm QhJ QmI.
Import Ql8 Qj0 Qeh QaW Qmo QlJ QhA QkZ Qlz QmC QlV QjY.
Import Qmq Qnx QlE Qnl QnD QnE QnH QmL QkM Qie QbU.
Import Qiu Qkt Qjl Qjs QhL QgZ Qoi QbG Qne Ql6 QnQ QGp.
Import Qjr Qnq Qgh Qtq Qwn Qxa QwC QjK Qgu QOo QkS QaO.
Import Qhz QDd QlC QHv QLI QLV Qti QKc Qpd QyP Qqq QIR.
Import QLe QKH QJb QMk Qqa QLF QiU QGH QZv QpE.
Import QanA Q0W QUk Qaoe Q2T Qaqs Q3a Qagu Qaw0 QZj QSl Qqx.
Import Qnt Qawb Qfn QaC6 Qhx QGC QaIr QeT Q9I QGf Qqh QaaS.
Import QTL Q3l QN2 Q8Z Qft QCn Qmx Q0t Qai9 Qkl Q52.
Import QQA Qaj8 Qt1 Qe9 QmU QmE Qi2 Qp4 QjZ Qqk Qfe.
Import Qhk Qs2 QcU QU5 QWm QAl QVy Qi9 QRR QWz.
Import Q2W Qh8 QbK QbW Qh5 QqM Qj2 Qgz QdG Qm5 QcP.
Import Qha Qji QgY Qi1 Qhf QjP Qpu QqK QlB Qsy QGo QCd.
Import Qpz QJo QIM QJu QJA Qtl QFh QoY QHr QJk Qra.
Import QJG QnZ QJw QKb QiX QB2 QJ4 QgW QHu QBo QCy.
Import QKB QKg QJ5 QJN Qsk QuZ Qh4 QAA QMG QMH Qvj QKS.
Import QMY QNb QM2 Qlw Qwo QNV QMZ QNN Q4t QIQ.
Import QOq QQS QLB Q7d Q7v Q6M Qnn Ql5.
Import QgB QGc QoD QGD QH4 QDt QbB QuX QGW Qak3 Qah1.
Import Q9H QaoO QFr Qao3 QamG Qapl QapD Qasl.
Import QapU QarC Qapk QasF QbE QasR Qaoz QamH QasU Q09.
Import QasQ QauO Qavx QarE QPH QatH QarD Qatq Qawg QaDG Q1P QWw.
Import QaIu QaIv QaIw QOC QafP Qau5 Qaxp Qabr QaIx QaAG QaHJ QaKs.
Import QaI9 Qga Qdy QiQ Qih Qal4 QiC QL7 QkI QwU QCB QacN.
Import Qaqd QoI Qasm Qab7 QaNe QaPI Qdn QaKw QaF9 QaFq Qt7.
Import QpL QlA Ql7 QDz QDu QlR Qru QEr QEi Q0s Qc1 QaCF.
Import Qde QaDb Qbg Qlf Q1F QamJ QqA QI1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

 
Import Qatf QPs Qcmi Qcmj.








 
End QbLU.

Module Qb3p.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qhy Quj Qsb Qh5 Qdn Qasm QdC Qpg QaeF Q1R Qal7 QavW Qatf Ql2 QnG QlH QHJ Qb0.
Import QaLd Qauk Qaw7 QbHB Qds.
End Qb3p.

Module QbdY.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qaw QlH Qby Qrm QdC Qd4 Qas QcB QY QT Qah QYk QU Qdf QnG Qav Qbl Qap Qbat Qak Qep Qrt Qve QczE Qaiu Qe8 QQ Qal7 Qcb Qab Qai Ql2 QRI Qan QJ QaY QBJ QajY QdI Qhy Quj QauB QPs Q1R Qcg Qaa QxQ Qam Qar QG Qat3 QamL Qsb Qatf Qh5 Qasm QatN QaKx QaeF Qad Qb0 Qae Qdn.
Open Scope N_scope.

Local Abbreviation alloc_body:=(index_record_alloc true).
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
 
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute; reflexivity. Qed.
Theorem covered_registered_storage_witness_suffix input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
storage_cache_sites s X ->Tables s ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables Decl start Sys At U Pair H Al Low Limit Nib Bounds Cache Ts Stable Cover Dc Ic Wc Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B & Size & End & Sponge & Nibbles);pose proof W as(L & E).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
split;[split|split].
- apply(registered_scan_with_tables t bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun h p r z=>forall b k,directory_read_piece t h dir p r z b k -> X b k)).
exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover Ic Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.

Theorem covered_registered_storage_allocation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
Tables s ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Base Root H Al Limit Low Buf End Align K Bounds Away Live Ts Stable Cover Dc Ic Wc Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first owns X M Base Root H Al Limit Low Buf End Align K Bounds Away Live (proj1 Ts) Cover Run)as((top & P & Al' & Span & Ix) & Runtime & Words).
pose proof(path_mapped _ _ _ _ M Root)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(storage_allocation_frame_keys)as All;apply List.forallb_forall with(x:=k) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & At);exact(run_keeps_key _ _ Closed (alloc_body,s)(proj1 Ms)At _ _ Run). }
split;[split|split].
- apply(registered_scan_with_tables t bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun h p r z=>forall b k,directory_read_piece t h dir p r z b k -> X b k)).
exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover Ic Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.

Theorem covered_initialized_storage_getter input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower ret (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_pre_tx_storage)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sourceBase<=w2n bs ->Tables s ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 32=Word outer ->indexed_row_key s outer addr ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall u hp,reached(function_body guestFn_get_pre_tx_storage)s after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low Initial Sep Arg Slot Row Owned Cache Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
refine(full_registered_storage_getter s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer ret wanted Ms Initial Sep Arg Slot Row Owned _ Run).
intros u v Reach Local Tu Su Tail.
pose proof(proj1 Tu)as(hp & os & fs & ws & H & Al & Limit & Before & Tx & Fence & After & Bound & _).
destruct(Cache u hp Reach Tu H)as(nib & X & Nib & Bounds & Sites & Cover & Dc & Ic & Wc).
pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Tail in Time;cbn[snd]in Time.
exact(covered_registered_storage_witness_suffix input ctxt s0 k sys u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X wanted D Sys(reached_trans _ _ _ _ _ _ At Reach)U Pair H Al ltac:(lia) Limit Nib Bounds Sites Tu Su Cover Dc Ic Wc Tail ltac:(lia)).
Qed.

Theorem covered_initialized_index_from_transaction_address input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->has_word en(strlit "addr")addr ->has_word en(strlit "key")slot ->
Tables en ->index_message_separation en msg ->
(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
indexed_transaction_address en tx addr ->
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Tables t /\index_message_separation t msg) /\index_scan_observations en t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(registered_index_from_transaction_address en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret wanted(path_mapped _ _ _ _ M Root) KB A K BsHi BufHi Away Init Sep Source _ _ Run).
- intros g z v G Arg Key ((Tg & Sg) & Og) (outer & Slot & Row) Get.
pose proof(reached_return_time _ _ _ _ G)as Time;rewrite Run,Get in Time;cbn[snd]in Time.
destruct(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg Slot Row Owned
(fun u hp Path=>Cache u hp(reached_trans _ _ _ _ _ _ G Path))Get ltac:(lia))as(Post & O).
exact(conj Post(scan_observations_trans en g z tx wanted Og O)).
- intros u z v Site Key Arg Slot ((Tu & Su) & Ou) Alloc.
pose proof(proj1 Tu)as(hp & os & fs & ws & H & Pal & Limit & Before & Tx & Fence & After & Bound & _).
destruct(Fresh u hp Site Tu H)as(X & Bounds & Aside & Live & Cover & Dc & Ic & Wc).
destruct(covered_registered_storage_allocation start u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp v X wanted M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)H Pal Limit ltac:(lia) ltac:(unfold sourceBase in Low;lia) ltac:(lia) Al Key Bounds Aside Live Tu Su Cover Dc Ic Wc Alloc)as(Post & O).
exact(conj Post(scan_observations_trans en u z tx wanted Ou O)).
Qed.
End QbdY.

Module QcbE.
Import Qb3p.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qhy Quj Qsb Qh5 Qdn Qasm QdC Qpg QaeF Q1R Qal7 QavW Qatf Ql2 QnG QlH QHJ Qb0.
Import QaLd Qauk QbHB Qds.
Import Qp0 QbmM Qaw7 Qa1K.
End QcbE.

Module QcbF.
Import Qe2 Qg5 QaG.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qsb Qh5 Qdn Qasm QdC Qpg QaeF Qal7 QavW Qatf Ql2 QnG QlH QHJ Qb0.
Import QaLd Qauk Qaw7 QbHB Qds.
Import Qp0 QVs Qhy Quj.
Import Q1R.
Lemma registered_read_row_above_block {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp r:
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
retained_read_row en hp bo bo bs r ->
forall b len,instance_segments r b len ->w2n bs+80<=w2n b.
Proof.
intros(_ & top & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & _) (_ & Slot & Low & Cap & _ & Ready & _) b len Piece.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & _).
assert(InR:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 G q InR)as(Rq & Aq).
assert(E:table_address r=table_address q)by(pose proof(proj2 Slot)as S;pose proof(proj2 Bind)as V;change(gas_cell en bs 72=Word(table_address q))in V;congruence).
assert(r=q)by(exact(reusable_address_unique en hp top r q Ready Rq E));subst q.
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(Aq _ _ b len Pref Piece)as Dis;unfold segment_apart in Dis;change(w2n(n2w 88:word 64))with 88 in Dis.
destruct Ready as(Base & Width & Wide & Content);pose proof(reusable_table_contents_segments en hp _ _ _ _ Content Base Wide b len Piece)as Range;lia.
Qed.
End QcbF.

Module QczF.
Import Qbd Q1y Qaw Qam.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcn.
Import Qbi QaH Qdd.
Import Q1R Qd1 Qb0 Qh3 Qaxs.
Import QaDd QaeF Qal7 QRI Qhw QfE QawI Qpg.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
Import QaX.
End QczF.

Module QczG.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k builder_fill_member)(functions guestAst) &&keeps_key k builder_fill_member alloc_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qh3 Qd1 QHK Qdh QNf Qb0 Q1R Qal7 Qjd.
Theorem storage_allocation_retains_read_row {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\truncate_row t top r /\retained_read_row t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Link Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & Pt & AlT & Span & Ix) & Runtime & Words).
destruct(runtime_group_snapshot s bs tx msg fence first hp region Tables H)as(os & fs & ws & B & T & W & Group & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p & len & R & Cell);exact(Words p len a R Cell). }
destruct Row as(Bs & (D & Old) & BL & BH & Lo & R & Str & Outside & Miss & Sep).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:truncate_row t top r).
{ apply(widen_truncate_row t hp top r (proj1 Span));apply(truncate_row_segments s t hp r Link Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span(conj L _)))).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BLt & Tx & Fence & After & Bound & BsT & _).
refine(conj BsT(conj(conj _ _) (conj BL(conj _ (conj Lo(conj (proj1 L)(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold gas_cell in Old|-*;rewrite Keep;[exact Old|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End QczG.

Module QczH.
Import Qbd Q1y Qaw Qam.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcn.
Import Qbi QaH Qdd.
Import Q1R Qd1 Qb0 Qh3 Qaxs.
Import QaDd QaeF Qal7 QRI Qhw QfE QawI Qpg.
Import QFW Qbyl QaF8 Qrm Qby.
Import QaAi Qd4.
Definition builder_index_body(storage:bool):=function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
Import QczF QczG QaQ QxQ Qh5.
End QczH.

Module QczI.
Import QbLT Qaiu.
Import QbLU QPs QbaE Qve.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qhy Quj Qsb Qh5 Qdn Qasm QdC Qpg QaeF Q1R Qal7 QavW Qatf Ql2 QnG QlH QHJ Qb0.
Import QYk.
End QczI.

Module QcbG.
Import QbLT Qaiu.
Import QbLU QPs QbaE Qve.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qhy Quj Qsb Qh5 Qdn Qasm QdC Qpg QaeF Q1R Qal7 QavW Ql2 QnG QlH QHJ Qb0.
Import QYk.
Import Qp0 Qbmw QbdC QczH QczI Qatf Qav.
End QcbG.

Module QczJ.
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
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qby QdC QcB QT Qah QU QbVh QjZ Qav Qap Qak QcX Qe8 QQ Qab Qai Qdd QRI QfE Qan QJ Qac Q1R QawI Qcg Qjd Qkq Qaa QaH QN Qam Qar QG QamL Qatf Qh5 Qasm QaeF Qad QaX QaF9 Qae Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

 
Theorem scan_reader_keeps_cached input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys get_body u ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row u hp bo out bs r ->
heap_ptr_at u hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
(forall b n,P b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n bs<=w2n b) ->apart_from P r ->
sourceBase<=w2n ws ->witness_storage_cache u hp ws item ->apart_from P item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall before cache h,reached get_body u after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->
has_word u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
(exists stop,heap_ptr_at v stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) /\
forall b n a,P b n ->contained_word b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(returning_marked_heap_floor get_body u v(w2n hp)rv (proj1 Mu) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop & Ptr & Span).
pose proof(Qav.declaration_base _ _ _ D)as Base.
assert(Range:heap_in_range u).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(get_body,u)(reached_trans _ _ _ _ _ _ Sys At) eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Pt & _ & _ & Align).
unfold heap_ptr_at in Ptr;rewrite Ptr in Pt;injection Pt as <-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(storage_lookup_frame_reached_read get_body u u v key rv(reached_root _ _)(proj1 Mu)A Run)
as[Frame|(en & fin & before & last & rv' & Visit & Entry & Addr & Mark & Back & _ & Reach & Read & Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(retained_read_row_frame u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs & Slot & _ & _ & _ & Ready & _).
destruct(returning_block_mark en fin bs(table_address r)rv'(proj1 Men)Bs Slot Mark)as(en2 & fin2 & val & k2 & E2 & X2 & _ & T & K & V & SetRun).
assert(Ready2:reusable_instance_ready en2 hp r).
{ destruct Ready as(L & W & Wd & C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(reusable_contents_frame en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(state_frame en2)=memaddrs(state_frame en));rewrite E2;reflexivity.
- change(be(state_frame en2)=be(state_frame en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(state_frame en2)c0=memory(state_frame en)c0);rewrite E2;reflexivity. }
assert(H2:heap_ptr_at en2 hp)by(change(heap_ptr_at(state_frame en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(state_frame en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from Q r ->
forall b n a,Q b n ->contained_word b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1 & Q2 & Q3).
change(memory(state_frame fin)a0=memory(state_frame en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(reusable_set_segment en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3
(proj1(apart_as_segments Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1 & Q2 & Q3 & _);lia. }
destruct(returning_marked_heap_floor (function_body guestFn_record_pre_state_read) en fin(w2n hp)rv' (proj1 Men) eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid & Ptr & Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _(proj1 Qdd.block_pointer_after_init)(function_body guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(heap_ptr_at(state_frame fin)mid)in Ptr;rewrite <-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(state_frame fin))(strlit "ws")=FLOOKUP(globals(state_frame en))(strlit "ws"));rewrite X2,<-E2.
exact(run_keeps_key _ _(proj1 cache_setter_retains_ws)(function_body guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
assert(WB:witness_storage_cache before mid ws item).
{ apply(witness_cache_frame_eq fin before mid ws item Back).
apply(witness_cache_segment_frame en fin hp mid ws item(witness_cache_frame_eq u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(get_body,u)))<=clock(snd(evaluate(after_storage_mark,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(after_storage_mark,before))))by(rewrite Read;exact End).
assert(Sites:storage_cache_sites before P).
{ apply(initialized_decoder_cache_sites start before P lower M (Qav.declaration_base _ _ _ D) U Pr (reached_trans _ _ _ _ _ _ Sys Site) EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' & Hc & Wc).
exists ws,(table_address item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88 & B24 & Bhp & Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(storage_suffix_word input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold contained_word in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End QczJ.

Module QcbH.
Import Qdg.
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
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaA QczJ Qby QUD QdC QaAi Qd4 QY QT Qah QU Qav Qap QZ Qak QqN QaL QQ QFW Qal7 Qab Qai ProtectedGlobal QRI QJ Qac Q1R QawI Qeu Qjd Qaa QaH QN QaT Qam Qar QG QamL QbGx Qatf Qh5 Qasm Qab7 Qad QaX Qcs Qae Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Theorem scan_key_piece {F}(s t:state 64 F) p buf hp bs bo out r:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
retained_read_row s hp bo out bs r ->heap_ptr_at s hp ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s /\heap_ptr_at t hp /\retained_read_row t hp bo out bs r.
Proof.
intros Piece M K Fit Row H Apart Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K Fit Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a Region [Low End];specialize(Apart b n Region);unfold segment_apart in Apart;apply Around;lia. }
assert(Linked:reusable_instance_ready t hp r).
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Row))))))as(L & W & Wide & C).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n a Seg Cell;exact(Keep b n a (or_intror Seg) Cell). }
split;[exact Loc|split;[unfold heap_ptr_at;now rewrite Same| ]].
destruct Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Keep bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact Old|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact Linked|auto]]]].
Qed.

Definition scan_index {F} hp bs bo out r(s:state 64 F):=heap_ptr_at s hp /\retained_read_row s hp bo out bs r.
Lemma scan_index_frame {F} hp bs bo out r(s t:state 64 F):state_frame t=state_frame s ->scan_index hp bs bo out r s ->scan_index hp bs bo out r t.
Proof.
intros Frame(H & R);split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|exact(retained_read_row_frame s t hp bo out bs r Frame R)].
Qed.
Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64.
Hypothesis CacheBuf:forall b n,cache_cells ws item b n ->segment_apart b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n heap_limit.
Hypothesis Width:table_bytes ix=60.
Hypothesis Sep:apart_from(with_builder_buffer owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
scan_index hp bs bo out r getter ->has_word getter(strlit "addr")addr ->
FLOOKUP(globals getter)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready getter hp ix ->
witness_storage_cache getter hp ws item ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
placed_index_live ix h0 buf owns mid /\owns_kept owns getter mid.

Definition scan_cached_at(s:state 64 F):=scan_index hp bs bo out r s /\has_word s(strlit "addr")addr /\has_word s(strlit "kb")buf /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\instance_ready s hp ix /\witness_storage_cache s hp ws item.
Definition scan_cached_ok p:=forall(s t:state 64 F)rv,reached index_body en p s ->scan_cached_at s ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->placed_index_live ix h0 buf owns t /\owns_kept owns s t.

Lemma scan_cached_live s:scan_cached_at s ->placed_index_live ix h0 buf owns s.
Proof.
intros((H & _) & _ & _ & G & Ready & _);exists hp,ix;exact(conj H(conj Al(conj Range(conj G(conj Width(conj Ready(conj Sep(conj eq_refl(or_introl eq_refl))))))))).
Qed.
Lemma scan_cached_fit:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.
Lemma scan_cached_mapped p s:reached index_body en p s ->mapped s.
Proof. intro At;exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)). Qed.

Lemma scan_cached_key p q:index_key_piece p ->falls_through p=true ->scan_cached_ok q ->scan_cached_ok(Seq p q).
Proof.
intros Piece Fall Next s t rv At(Idx & A & K & G & Ready & WC)Run Time.
pose proof(scan_cached_mapped _ _ At)as Ms.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & Put & Tail).
destruct Idx as(H & Row).
destruct(scan_key_piece s u p buf hp bs bo out r Piece Ms K scan_cached_fit Row H Apart Put)as(Loc & Hu & Ru).
destruct(builder_key_piece_frame s u buf p Piece(proj1 Ms)K scan_cached_fit Put)as(_ & Around).
assert(Same:forall k,FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(routine_keeps_global_sound k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Put)as(Dom & _ & Byte & _).
assert(ReadyU:instance_ready u hp ix).
{ destruct Ready as(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s u hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n cell Seg Cell;apply Around.
pose proof(Sep buf 64 b n(or_intror(conj eq_refl eq_refl))Seg)as Ap2;unfold segment_apart,contained_word in *;lia. }
assert(WU:witness_storage_cache u hp ws item).
{ apply(witness_cache_segment_frame s u hp hp ws item WC(N.le_refl _)Dom Byte(Same _)).
intros b n a Cc Cell;apply Around;pose proof(CacheBuf b n Cc)as Ap2;unfold segment_apart,contained_word in *;lia. }
assert(Fu:scan_cached_at u).
{ split;[exact(conj Hu Ru)|split;[unfold has_word;rewrite Loc;exact A|split;[unfold has_word;rewrite Loc;exact K|split;[rewrite Same;exact G|split;[exact ReadyU|exact WU]]]]]. }
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))Fu Tail Time)as(Fin & Kept).
split;[exact Fin|intros b len a O Cell;rewrite(Kept b len a O Cell);apply Around].
pose proof(Away b len O)as Ap2;unfold segment_apart,contained_word in *;lia.
Qed.

Lemma scan_cached_read_bind:scan_cached_ok(builder_read_bind true).
Proof.
intros s t rv At(Idx & A & K & G & Ready & WC)Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct(builder_after_getter true index_body en s t addr buf rv(proj1 Men)At A K Run)
as(getter & mid & pre & last & val & GetAt & Entry & Arg & Get & PreAt & Back & Buffer & Tail & Exit & Cl & Lower).
destruct(Getter getter mid val GetAt(scan_index_frame hp bs bo out r s getter Entry Idx)Arg
ltac:(change(FLOOKUP(globals(state_frame getter))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Entry;exact G)
(ready_frame s getter hp ix Entry Ready)(witness_cache_frame_eq s getter hp ws item Entry WC)Get ltac:(lia))as(LiveMid & K1).
pose proof(placed_index_allocation initial index_body en h0 buf owns M Base Root Owned Away BufLow BufHigh BufAl Low ix)as LA.
destruct(LA pre last rv PreAt Buffer(placed_index_frame ix h0 buf owns mid pre Back LiveMid)Tail)as(Fin & K2).
split;[exact(placed_index_frame ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell.
rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(K2 b len a O Cell).
rewrite(f_equal(fun x=>memory x a)Back:memory pre a=memory mid a),(K1 b len a O Cell).
exact(f_equal(fun x=>memory x a)Entry).
Qed.

Lemma scan_cached_lookup retshape args g e:
scan_cached_ok(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At Fs Run Time.
pose proof(scan_cached_mapped _ _ At)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(function_body guestFn_htab_get).
pose proof(get_return_frame(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- split;[exact(placed_index_frame ix h0 buf owns s t(eq_trans Exit(eq_trans Hit Fr))(scan_cached_live s Fs))|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- destruct Fs as(Idx & A & K & G & Ready & WC).
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Fp:scan_cached_at pre).
{ split;[exact(scan_index_frame hp bs bo out r s pre Fr Idx)|split;[unfold has_word;rewrite Loc by discriminate;exact A|split;[unfold has_word;rewrite Loc by discriminate;exact K|split]]].
- change(FLOOKUP(globals(state_frame pre))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Fr;exact G.
- split;[exact(ready_frame s pre hp ix Fr Ready)|exact(witness_cache_frame_eq s pre hp ws item Fr WC)]. }
destruct(scan_cached_read_bind pre last rv Visit Fp Body ltac:(lia))as(Fin & Kept).
split;[exact(placed_index_frame ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.

Theorem scan_cached_index_body t rv:
scan_cached_at(set_var(strlit "kb")(ValWord buf)en) ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
placed_index_live ix h0 buf owns t /\owns_kept owns en t.
Proof.
intros Fx Key Run Time.
pose proof(reached_root index_body en)as At.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
change(FLOOKUP(globals en)builder_key=Some x)in Read;rewrite Key in Read;injection Read as <-.
assert(Ex:state_frame t=state_frame last)by(rewrite Final;reflexivity).
assert(Tl:lower<=clock last).
{ assert(Cl:clock t=clock last)by(rewrite Final;reflexivity);lia. }
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:scan_cached_ok q);
[|destruct(P st last rv Visit Fx Tail Tl)as(Fin & Kept)] end.
- repeat first[solve[apply scan_cached_lookup]|apply scan_cached_key;[unfold index_key_piece;auto 6|reflexivity|]].
- split;[exact(placed_index_frame ix h0 buf owns last t Ex Fin)|].
intros b len a O Cell;rewrite(f_equal(fun s=>memory s a)Ex:memory t a=memory last a),(Kept b len a O Cell);reflexivity.
Qed.
End Cached.

Theorem scan_placed_reader input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys get_body u ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row u hp bo out bs r ->
heap_ptr_at u hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->

w2n h0<=w2n hp ->FLOOKUP(globals u)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->
instance_ready u hp ix ->apart_from(with_builder_buffer owns buf)ix ->
(forall b n,reader_protected owns buf ix b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n bs<=w2n b) ->
apart_from(reader_protected owns buf ix)r ->
sourceBase<=w2n ws ->witness_storage_cache u hp ws item ->apart_from(reader_protected owns buf ix)item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall before cache h,reached get_body u after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->
has_word u(strlit "addr")key ->evaluate(get_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
placed_index_live ix h0 buf owns v /\owns_kept owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart
WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(scan_reader_keeps_cached input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor
Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)
as((stop & Ptr & Ast & Span) & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(run_keeps_key _ _(proj1 storage_index_global_closed)(get_body,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.

 
Theorem scan_placed_index input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row en hp bo out bs r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->

has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0 /\w2n bs<=w2n b) ->(forall b len,owns b len ->segment_apart b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->
instance_ready en hp ix ->apart_from(with_builder_buffer owns buf)ix ->w2n bs<=w2n(table_address ix) ->
apart_from owns r ->apart_from(instance_segments ix)r ->
sourceBase<=w2n ws ->witness_storage_cache en hp ws item ->apart_from(reader_protected owns buf ix)item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall b n,cache_cells ws item b n ->segment_apart b n buf 64) ->
(forall before cache h,reached index_body en after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
placed_index_live ix h0 buf owns t /\owns_kept owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0
Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n heap_limit)by lia.
eapply(scan_cached_index_body start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption;
[|split;[exact(scan_index_frame hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg & Rg)Arg NameG ReadyG WG Get Lower.
apply(scan_placed_reader input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(reached_trans _ _ _ _ _ _ At GetAt)
U Pr Rg Hg Al Hi Floor);
[exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |
exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|
intros before cache h Seen;exact(Entries before cache h(reached_trans _ _ _ _ _ _ GetAt Seen))|
exact Arg|exact Get|exact Lower].
+ intros b n[[O|(-> & ->)]|Seg].
* specialize(Owned b n O);lia.
* lia.
* pose proof ReadyG as(L & _ & Wide & C).
destruct(table_contents_segments getter hp _ _ _ _ C L Wide b n Seg)as(B1 & B2 & B3).
pose proof(ready_segments_above getter hp ix ReadyG b n Seg);lia.
+ intros b n c len[[O|(-> & ->)]|Seg]SegR.
* exact(ApOwns b n c len O SegR).
* pose proof(Apart c len(or_intror SegR))as Ap2;unfold segment_apart in *;lia.
* exact(ApIx b n c len Seg SegR).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(witness_cache_frame_eq en _ hp ws item eq_refl WC).
Qed.
End QcbH.

Module QcSp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QT Qah QU QjZ Qeb QZ QaD QQ Qac Qe4 QPs Q1R QawI Qkq QN Qam Qar Qg2 Qgf Qab7 QaJ QavU Qad QaX Qey QbW Qaxs Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import alignment.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
 
Theorem scan_set_growth {F}(s t:state 64 F) hp bs bo out r key value ret:
retained_read_row s hp bo out bs r ->instance_ready s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
destruct(setter_keeps_frontier(w2n hp)s t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & Ptr & Grow).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ hp(conj H Al))Run Logic.I)as(h & P & A).
rewrite Ptr in P;injection P as <-.
pose proof(run_keeps_key (strlit "bs") _ (proj2(proj2 fresh_call_visible)) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run)as Name.
assert(Slot:leaf_table_slot t bs 72(table_address r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell;rewrite <-Old;unfold gas_cell.
apply(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
unfold table_outside_segment,segment_apart;repeat split;left;lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

destruct Fresh as(Base & W & Wide & Min & Ak & An & Ao & End & Shape).
set(tab:=table_address r)in *;set(a:=table_arrays_at r)in *;set(size:=table_bytes r)in *;set(stride:=table_stride r)in *.
destruct Shape as[(Lay & Head & Empty)|(pos & next & Ready0 & Range & Twice)].
- destruct(empty_table_set_ready s t tab (n2w 1) size stride (array_keys a)(array_nodes a)(array_order a)(n2w 0)(array_capacity a)(Word value) ret M T V Empty Head ltac:(change(1<=2*array_half a);lia) ltac:(change(0<2*array_half a);lia) Lay Run)as(G & Live).
assert(R:instance_ready t stop r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact(N.le_trans _ _ _ End(proj1 Grow))|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply singleton_ready_routed;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a /\2=2*1);lia]. }
exists stop,r;refine(conj Ptr(conj A(conj Grow(conj eq_refl(conj(or_introl eq_refl)_))))).
exact(updated_retained_read_row s t hp stop bs bo out r r Row (fresh_instance_is_reusable t stop r R) eq_refl eq_refl (proj1 Grow) Name Slot Bo Out (or_introl eq_refl)).
- set(P:=fun ks ns ord cap=>(ks=array_keys a /\ns=array_nodes a /\ord=array_order a /\cap=array_capacity a) \/ks=hp).
assert(Entry:owned_heap_table s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[left;repeat split;reflexivity|].
exact(conj Ready0(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(insert_owned_heap_table s t tab hp key (Word value) ret size stride (table_lanes r) P Entry
ltac:(intros;right;reflexivity) H Al Limit Base W eq_refl
ltac:(intros ks ns ord cap p nx Rd [(-> & -> & -> & ->)| ->];[exact Supported|];
destruct Supported as(Foot & Fit & _);exact(conj Foot(conj Fit(query_before_arrays s tab hp ns ord p size stride cap key (proj1(proj1 Rd)) Foot Fit))))
M T K V Run)as(top & Pt & Align & Room & ks & ns & ord & half & p & nx & Origin & Rd & Count & Twice' & Min' & Ak' & An' & Ao' & End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:instance_ready t top(replace_arrays r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
assert(Loc:replace_arrays r new=r \/ w2n hp<=w2n(array_keys(table_arrays_at(replace_arrays r new)))).
{ destruct Origin as[(-> & -> & -> & Cap)| ->];[left|right;reflexivity].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity. }
exists top,(replace_arrays r new);refine(conj Pt(conj Align(conj Room(conj eq_refl(conj Loc _))))).
exact(updated_retained_read_row s t hp top bs bo out r _ Row (fresh_instance_is_reusable t top _ R) eq_refl eq_refl (proj1 Room) Name Slot Bo Out Loc).
Qed.
Theorem scan_mark_growth {F}(s t:state 64 F) hp bs bo out r key ret:
retained_read_row s hp bo out bs r ->instance_ready s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported Key Run.
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) (proj1 Row) (proj1(proj2 Row)) Run)
as(en & fin & val & k & Entry & Exit & Name & T & K & V & SetRun).
unfold has_word in Name,Key;rewrite Key in Name;injection Name as <-.
pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(Qab7.ready_frame s en hp r Entry Fresh)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in M;rewrite <-Entry in H,M.
destruct(scan_set_growth en fin hp bs bo out r key (n2w 1) val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)
as(stop & q & Ptr & A & Grow & Address & Place & Retained).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];exact(retained_read_row_frame fin t stop bo out bs q Exit Retained).
Qed.
End QcSp.

Module QczK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcSp Qa3 Qrm QcB QY QT Qah QU Qav Qap QZ Qak QcX Qbb Qe8 Qdh QQ Qal7 Qab Qai Qdd Qqg QRI Qaf QfE Qan QJ Qac QbK QPs Q1R QawI Qcg Qjd Qaa QxQ QHK Qbi QaH QaQ QN Qam Qar QG Qat3 Qh5 Qab7 QaeF Qad QaX Qbe Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Lemma reached_return_clock {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.
Theorem scan_witness_row input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row en hp bo out bs r ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(table_address r) ->
storage_cache_sites en (retained_read_regions bs r) ->
evaluate(after_storage_mark,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
retained_read_row last next bo out bs r.
Proof.
intros D start Sys Here U P Row Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Row as(Bs & (SlotD & SlotV) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
assert(Old:forall b n a,retained_read_regions bs r b n ->contained_word b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower (retained_read_regions bs r) D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L & Width & Wide & Content);exact(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg). }
destruct(returning_marked_heap_floor after_storage_mark en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(New:reusable_instance_ready last next r).
{ pose proof Ready as(B0 & W0 & S0 & C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(reusable_contents_frame en last hp next _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b n a Seg [Low End];destruct Ready as(L & Width & Wide & Content).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide b n Seg)as(_ & _ & Fit).
apply(Old b n a (or_intror Seg)(conj Low End)). destruct Content as(_ & _ & _ & _ & _ & pos & nx & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|]]].
split;[rewrite(run_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (after_storage_mark,en) C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite(Old bs 80 _ (or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold contained_word|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|auto]]]].
Qed.

Theorem scan_builder_growth input ctxt s0 k sys s t lower bs bo out hp r key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_pre_tx_storage)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row s hp bo out bs r ->instance_ready s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
resident_read_key hp r key ->
(forall before mid q,reached (function_body guestFn_get_pre_tx_storage)s after_storage_mark before ->retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
has_word s(strlit "addr")key ->evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(storage_lookup_frame_reached_read (function_body guestFn_get_pre_tx_storage) s s t key rv (reached_root _ _) (proj1 Ms) A Run)
as[Frame|(en & fin & before & last & val & Visit & Entry & Addr & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,r;split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];exact(retained_read_row_frame s t hp bo out bs r Frame Row).
- pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(Qab7.ready_frame s en hp r Entry Link)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in Ms;rewrite <-Entry in H,Ms.
destruct(scan_mark_growth en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)
as(mid & q & Ptr & Am & Span & Address & Loc & Kept).
pose proof(retained_read_row_frame fin before mid bo out bs q Back Kept)as Ready.
change(heap_ptr_at(state_frame fin)mid)in Ptr;rewrite <-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((function_body guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((function_body guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(scan_witness_row input ctxt s0 k sys before last lower bs bo out mid q rv D
Sys Site U P Ready Ptr Am (proj2 Span) Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address) Read End)
as(stop & HP & Align & Bound & R).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];exact(retained_read_row_frame last t stop bo out bs q Exit R).
Qed.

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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import panLang.
Theorem scan_allocation_row {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
retained_read_row s hp bo out bs r ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\retained_read_row t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & Pt & AlT & Span & Ix) & Runtime & Words).
destruct(runtime_group_snapshot s bs tx msg fence first hp region Tables H)as(os & fs & ws & B & T & W & Group & _).
assert(Keep:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p & len & R & Cell);exact(Words p len a R Cell). }
destruct Row as(Bs & (D & Old) & BL & BH & Lo & R & Str & Outside & Miss & Sep).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(L:reusable_instance_ready t top r).
{ destruct R as(B0 & W0 & S0 & C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(reusable_contents_frame s t hp top _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span _))).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BLt & Tx & Fence & After & Bound & BsT & _).
refine(conj BsT(conj(conj _ _) (conj BL(conj _ (conj Lo(conj L(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold gas_cell in Old|-*;rewrite Keep;[exact Old|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End QczK.

Module QcbI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QczK QcbH Qa3 Qrm Qd4 Qas QY QT QU Qav Qbl Qap QZ Qak QaJM Qep QaNY Q1p QbaE Qaiu QQ QFW Qal7 Qab Qai Qbd QRI QJ QaY Qac QbK QMS QdI Q1R Qbmo Qaa QxQ QaQ QN Qam Qar QG QcbC QcbD Qh5 QbVv QaeF Qad QaX Qbe Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem scan_row_separation input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (builder_index_body true)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row s hp bo out bs r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
indexed_transaction_address s tx addr ->
has_word s(strlit "addr")addr ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall before mid q,reached(builder_index_body true)s after_storage_mark before ->
retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->index_message_separation s msg ->has_word s(strlit "key")slot ->
(forall g z v,reached (builder_index_body true)s (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) ->
(forall pre mid,reached(builder_index_body true)s (index_record_alloc true)pre ->
Tables pre ->heap_ptr_at pre mid ->exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n mid) /\(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live pre mid buf X /\runtime_tables_owning pre bs tx msg fence first region /\covers_runtime_lookup pre bs tx msg region X) ->
evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t stop bo out bs q /\(q=r \/row_apart_from_storage_index t q).
Proof.
intros region Tables D start Sys At U Pair Row Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>scan_index hp bs bo out r u /\Tables u /\index_message_separation u msg /\indexed_transaction_address u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,heap_ptr_at u h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\retained_read_row u h bo out bs q /\(q=r \/row_apart_from_storage_index u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Pre:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (Ir & Tu & Su & Xu);exact(conj(scan_index_frame hp bs bo out r u v E Ir)(conj(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(index_separation_same_frame u v msg E Su)(indexed_transaction_address_frame u v tx addr E Xu)))). }
assert(Post:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E(h & q & Ph & Ah & Span & Eq & Loc & R & Choice);destruct(scan_index_frame h bs bo out q u v E(conj Ph R))as(Hv & Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Rv _))))));destruct Choice as[X|Y];[now left|right;exact(row_apart_storage_frame u v q E Y)]. }
apply(Post (state_frame t) t(eq_sym(Id t))).
refine(storage_index_key_spec s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot (Pre s _ (Id s)(conj(conj H Row)(conj Ts(conj Sep KeyS)))) Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha & Ra) & Ta & Sa & Xa).
destruct(scan_key_piece a b p buf hp bs bo out r Piece Ma K Fit Ra Ha Apart Ev)as(Loc & Hb & Rb).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb & _ & Words).
assert(Buf:region buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first region buf addr (proj1 Ta) Buf High Xa (proj1(evaluate_invariants _ _ _ _ Ev)) Words)as Xb.
split;[exact Loc|apply(Pre b _ (Id b));exact(conj(conj Hb Rb)(conj Tb(conj(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u ((Hu & Ru) & _);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Ru(or_introl eq_refl))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(storage_builder_after_getter (builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g & mid & pre & z & val & G & Fg & Ag & Kg & Get & Site & Fp & Bp & Ap & Sp & Alloc & Exit & Cl & Lower).
destruct(Pre (state_frame a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg & Rg) & Tg & Sg & Xg).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
assert(Lg:instance_ready g hp r).
{ destruct Tg as(_ & h0 & pts & recs & zs & os & fs & ac & P0 & _ & Bl & _ & Gr & Strong & _).
assert(h0=hp)by(unfold heap_ptr_at in P0,Hg;rewrite Hg in P0;now injection P0);subst h0.
destruct(row_binding_member g bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field0) & _).
assert(J:List.In q os)by(rewrite Eq;apply in_elt).
change(gas_cell g bs 72=Word(table_address q))in Field0.
assert(q=r)by(apply(reusable_address_unique g hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl J))))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))));pose proof(proj2(proj1(proj2 Rg)));congruence).
subst q;exact(Strong r(in_or_app _ _ _(or_introl J))(or_introl J)). }
pose proof Xg as(outer & Field & Indexed).
pose proof(indexed_transaction_key_resident_at_block_read g bs tx msg fence first hp region outer addr r (proj1 Tg) Hg Field Indexed (proj1(proj2 Rg))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))))as Resident.
destruct(scan_builder_growth input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident
(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))
as(h & q & Hm & Am & Span & Eq & Loc & Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(registered_scan_tables_frame mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(scan_index_frame h bs bo out q mid pre Fp(conj Hm Rm))as(Hp & Rp).
destruct(Fresh pre h Site Tp Hp)as(X & Bounds & Aside & Live & Tables0 & Cover).
destruct(scan_allocation_row start pre z h buf v bs tx msg fence first region X bo out q M(Qav.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)
Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover Rp Alloc)as(top & Pt & AlT & Grow & Rt).
pose proof(allocation_block_row_separation start pre z h buf v bs tx msg fence first region X q M(Qav.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site) Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover (proj1(proj2(proj2(proj2(proj2(proj2 Rp))))))(proj2(proj1(proj2 Rp))) Alloc)as NewSep.
apply(Post z (state_frame b)(eq_trans (Id b) Exit));exists top,q;refine(conj Pt(conj AlT(conj _ (conj Eq(conj Loc(conj Rt(or_intror NewSep)))))));lia.
Qed.
End QcbI.

Module QcbJ.
Import Qbd Q1y Qaw Qam.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcn.
Import Qbi QaH Qdd.
Import Q1R Qd1 Qb0 Qh3 Qaxs.
Import QaDd QaeF Qal7 QRI Qhw QfE QawI Qpg.
Import QFW Qbyl QaF8 Qrm Qby.
Import QaAi Qd4.
Import Qbmo.
Import QczF QaQ QxQ Qh5.
Import Qbl Qep QczG QaHL QcbD QcbC QdI QMS Q1p QaJM QaNY Qhy Quj QgX Qas Qaw.
Import Qaiu QbaE Qcmj Qve.
Import QbVv.
Theorem indexed_block_read_row_separation input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:
let region:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (builder_index_body true)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
indexed_transaction_address s tx addr ->
has_word s(strlit "addr")addr ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall before mid q,reached(builder_index_body true)s after_storage_mark before ->
retained_read_row before mid bo out bs q ->table_address q=table_address r ->storage_cache_sites before (retained_read_regions bs q)) ->
sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->index_message_separation s msg ->has_word s(strlit "key")slot ->
(forall g z v,reached (builder_index_body true)s (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) ->
(forall pre mid,reached(builder_index_body true)s (index_record_alloc true)pre ->
Tables pre ->heap_ptr_at pre mid ->exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n mid) /\(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live pre mid buf X /\runtime_tables_owning pre bs tx msg fence first region /\covers_runtime_lookup pre bs tx msg region X) ->
evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q /\(q=r \/row_apart_from_storage_index t q).
Proof.
intros region Tables D start Sys At U Pair Row Link Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>in_index hp bs bo out r u /\Tables u /\index_message_separation u msg /\indexed_transaction_address u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,heap_ptr_at u h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row u h q /\retained_read_row u h bo out bs q /\(q=r \/row_apart_from_storage_index u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Pre:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (Ir & Tu & Su & Xu);exact(conj(in_index_frame hp bs bo out r u v E Ir)(conj(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(index_separation_same_frame u v msg E Su)(indexed_transaction_address_frame u v tx addr E Xu)))). }
assert(Post:forall u v,state_frame v=state_frame u ->Q u ->Q v).
{ intros u v E(h & q & Ph & Ah & Span & Eq & Loc & L & R & Choice);destruct(in_index_frame h bs bo out q u v E(conj Ph(conj L R)))as(Hv & Lv & Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Lv(conj Rv _)))))));destruct Choice as[X|Y];[now left|right;exact(row_apart_storage_frame u v q E Y)]. }
apply(Post (state_frame t) t(eq_sym(Id t))).
refine(storage_index_key_spec s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot (Pre s _ (Id s)(conj(conj H(conj Link Row))(conj Ts(conj Sep KeyS)))) Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha & La & Ra) & Ta & Sa & Xa).
destruct(key_piece_read_index a b p buf hp bs bo out r Piece Ma K Fit Ra La Ha Apart Ev)as(Loc & Hb & Lb & Rb).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb & _ & Words).
assert(Buf:region buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first region buf addr (proj1 Ta) Buf High Xa (proj1(evaluate_invariants _ _ _ _ Ev)) Words)as Xb.
split;[exact Loc|apply(Pre b _ (Id b));exact(conj(conj Hb(conj Lb Rb))(conj Tb(conj(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u ((Hu & Lu & Ru) & _);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Lu (conj Ru(or_introl eq_refl)))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(storage_builder_after_getter (builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g & mid & pre & z & val & G & Fg & Ag & Kg & Get & Site & Fp & Bp & Ap & Sp & Alloc & Exit & Cl & Lower).
destruct(Pre (state_frame a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg & Lg & Rg) & Tg & Sg & Xg).
pose proof(reached_return_time _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
pose proof Xg as(outer & Field & Indexed).
pose proof(indexed_transaction_key_resident_at_block_read g bs tx msg fence first hp region outer addr r (proj1 Tg) Hg Field Indexed (proj1(proj2 Rg))(proj1 Lg))as Resident.
destruct(resident_builder_storage_read_growth input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident
(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))
as(h & q & Hm & Am & Span & Eq & Loc & Lm & Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(registered_scan_tables_frame mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(in_index_frame h bs bo out q mid pre Fp(conj Hm(conj Lm Rm)))as(Hp & Lp & Rp).
destruct(Fresh pre h Site Tp Hp)as(X & Bounds & Aside & Live & Tables0 & Cover).
destruct(storage_allocation_retains_read_row start pre z h buf v bs tx msg fence first region X bo out q M(Qav.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)
Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover Rp Lp Alloc)as(top & Pt & AlT & Grow & Lt & Rt).
pose proof(allocation_block_row_separation start pre z h buf v bs tx msg fence first region X q M(Qav.declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site) Hp Am(proj2 Span) ltac:(lia) BufLow ltac:(lia) BufAl Bp Bounds Aside Live Tables0 Cover (proj1 Lp)(proj2(proj1(proj2 Rp))) Alloc)as NewSep.
apply(Post z (state_frame b)(eq_trans (Id b) Exit));exists top,q;refine(conj Pt(conj AlT(conj _ (conj Eq(conj Loc(conj Lt (conj Rt(or_intror NewSep))))))));lia.
Qed.
End QcbJ.

Module QcSq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QhU Qdf Qcw Qdu QyJ Qac QQ Qar QaX QYk Qva Qad Qam Qnz QbH Qtb.
Open Scope N_scope.

Theorem register_relocated_catalog_instance {F}(s t:state 64 F)hp top dir parts records zones ix next:
catalog_directory s hp dir parts records zones ->catalog_instance s hp parts records zones ix ->
mapped s ->memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
instance_ready t top next ->table_address next=table_address ix ->
(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
exists more,catalog_directory t top dir more records zones /\catalog_instance t top more records zones next.
Proof.
intros D (Ri & Protect) M Dom Byte H Grow Name Keep Rn Addr Rel.
pose proof D as(Ptr & _ & _ & Bounds & _ & Lists).
pose proof(read_mark_relocated_segments s t hp top (instance_segments ix) ix next Ptr H Rn Addr Rel (fun _ _ S=>S))as Pieces.
set(more:=if N.leb(w2n hp+24)(w2n top) then with_builder_region parts hp top else parts).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top)).
{ unfold more;destruct(N.leb_spec(w2n hp+24)(w2n top));auto. }
exists more;split;[exact(catalog_directory_piece_frame s t hp top dir parts more records zones D M Dom Byte H Grow Shape Name Keep)|split;[exact Rn|]].
intros b len Seg;destruct(Pieces b len Seg)as[Old|(Min & Wide & Start & End)].
- destruct(Protect b len Old)as((p & width & InP & L & U) & Away);split;[exists p,width;split;[unfold more;destruct(_ <=? _);[now left|exact InP]|auto]|exact Away].
- specialize(Start hp Ptr);specialize(End top H).
assert(B:w2n hp+24<=w2n top)by lia;apply N.leb_le in B.
split;[exists hp,(w2n top-w2n hp);split;[unfold more;rewrite B;right;auto|lia]|].
split;[intros ad A;left;destruct(catalog_records _ _ _ _ _ Lists ad A)as(q & k & J & L & U);pose proof(Bounds q k J);lia|].
intros ad k q width A Z;left;pose proof(catalog_limit _ _ _ _ _ Lists ad k q width A Z);lia.
Qed.
End QcSq.

Module Qcmk.
Import Base.
Import words.
Import panSem.
Import QaH Qar Qam Qad QaG Qef QaX Qfp QcE.
Open Scope N_scope.

Lemma reusable_relocation_keeps_peers {F}(s:state 64 F)(hp:word 64) top r q (X:word 64->N->Prop):
reusable_instance_ready s top q ->table_address q=table_address r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
(forall b len,X b len ->w2n b+len<=w2n hp) ->apart_from X r ->apart_from X q.
Proof.
intros R Address [->|Low] Below Old;[exact Old|].
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & ls & free & Lay & _).
destruct Lay as((_ & Nodes & Ord) & Keys & Ends & _).
intros b len c k Own Seg;specialize(Below b len Own).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- rewrite Address;apply(Old b len _ _ Own);left;auto.
- left;lia.
- left;lia.
- left;lia.
Qed.
End Qcmk.

Module QuH.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Q1R QaH QaG QbK Qcmk QaX Qad Qby QbW QY Qae QaD Qar Qam.
Open Scope N_scope.

Definition builder_storage_peer_facts {F}(s:state 64 F)bs bo buf (extra:word 64->N->Prop) :=
forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix.

Lemma returning_storage_peer_facts {F}(t:state 64 F)bs bo buf (X:word 64->N->Prop) (hp top:word 64) r q ix next:
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) ->
(forall b len,X b len ->segment_apart b len buf 64) ->apart_from X r ->apart_from X ix ->
heap_ptr_at t top ->w2n hp<=w2n top ->retained_read_row t top bo bo bs q ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address next)) ->instance_ready t top next ->
table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
table_address next=table_address ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
builder_storage_peer_facts t bs bo buf X.
Proof.
intros Bound Buf ReadApart IndexApart Top Rise ReadQ Next ReadyNext QAddr QMove IAddr IMove.
assert(Below:forall b n,X b n ->w2n b+n<=w2n hp)by(intros b n K;exact(proj1(proj2(proj2(Bound b n K))))).
pose proof ReadQ as(_ & Field & _ & _ & _ & Rq & _).
intros h a b Ph Ra Nb Sb Rb.
assert(a=q).
{ destruct Ra as(_ & Fa & _ & _ & _ & A & _).
apply(reusable_address_unique t h top a q A Rq);pose proof(proj2 Fa);pose proof(proj2 Field);congruence. }
subst a.
assert(b=next)by(apply(reusable_address_unique t h top b next(fresh_instance_is_reusable t h b Rb)(fresh_instance_is_reusable t top next ReadyNext));rewrite Next in Nb;now injection Nb);subst b.
unfold heap_ptr_at in Ph,Top;rewrite Top in Ph;injection Ph as <-.
split;[intros b len K;specialize(Bound b len K);lia|split;[exact Buf|split]].
- exact(reusable_relocation_keeps_peers t hp top r q X Rq QAddr QMove Below ReadApart).
- exact(reusable_relocation_keeps_peers t hp top ix next X (fresh_instance_is_reusable t top next ReadyNext) IAddr IMove Below IndexApart).
Qed.




Lemma builder_storage_peer_subset {F}(s:state 64 F)bs bo buf (X Y:word 64->N->Prop):
builder_storage_peer_facts s bs bo buf X ->(forall b len,Y b len ->X b len) ->builder_storage_peer_facts s bs bo buf Y.
Proof.
intros Facts Sub h r ix H Ret Name W Ready;destruct(Facts h r ix H Ret Name W Ready)as(Bd & Buf & R & I).
split;[intros b len P;exact(Bd b len(Sub b len P))|split;[intros b len P;exact(Buf b len(Sub b len P))|split]].
- intros b len p k P Sg;exact(R b len p k(Sub b len P)Sg).
- intros b len p k P Sg;exact(I b len p k(Sub b len P)Sg).
Qed.
End QuH.

Module QaUF.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import QbVv QcjZ QHE Qyl QbrQ Qa1L QVt QbE QaH QbK QbW Qar QY Qad Qby Qae QaX Qam.

 
Definition storage_index_moved {F}(en t:state 64 F)(buf:word 64):=
(forall h0 h,heap_ptr_at en h0 ->heap_ptr_at t h ->w2n h0<=w2n h) /\
forall h ix,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready t h ix ->
exists h0 ref,heap_ptr_at en h0 /\FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ref)) /\instance_ready en h0 ref /\
table_address ix=table_address ref /\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))) /\apart_from(fun b len=>b=buf /\len=64)ix.

 
Definition reusable_row72_apart {F}(t:state 64 F)bs:=
forall h st r,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready t h st ->
reusable_instance_ready t h r ->table_address r=load_table(memory t)bs 72 ->builder_indices_apart r st.

Theorem updated_row72_reusable {F}(s t:state 64 F)bs hp top ix next old q:
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
gas_cell s bs 72=Word(table_address old) ->instance_ready s hp old ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address next)) ->instance_ready t top next ->
table_address next=table_address ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
gas_cell t bs 72=Word(table_address q) ->reusable_instance_ready t top q ->
(q=old \/row_apart_from_storage_index t q) ->scan_index_separation s bs ->
reusable_row72_apart t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class (Pair & Block).
assert(Identify:forall h st,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready t h st ->st=next).
{ intros h st N R;apply(reusable_address_unique t h top st next(fresh_instance_is_reusable t h st R)(fresh_instance_is_reusable t top next Rnext));rewrite Nt in N;now injection N. }
intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(table_address r=theWord(gas_cell t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(reusable_address_unique t h top r q Rr Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite <-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply builder_indices_apart_sym;apply(builder_indices_apart_relocate s t hp top ix old next Rold Rnext Loc Move).
apply builder_indices_apart_sym;apply(Block hp ix old P Nx Rx Rold);change(table_address old=theWord(gas_cell s bs 72));now rewrite Read.
Qed.
End QaUF.

Module Qa4I.
Import QcbH QcbI QaDh QYk.
Import Qa3g QaDU.
Import Qtn.
Import QbLT Qaiu.
Import QbLU QPs QbaE Qve.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Import QBJ QbdY.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qhy Quj Qsb Qh5 Qdn Qasm QdC Qpg QaeF Q1R Qal7 QavW Ql2 QnG QlH QHJ Qb0.
Import QYk.
Import Qp0 Qbmw QbdC QczH QczI Qatf Qav.

Import QcbJ QcjZ Qcj0 QHE Qah.
Local Example storage_keeps_account_index_binding:
forallb(Qah.entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\keeps_key(builder_index_name false)after_builder_name index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcSq QbGx Qa8B Qvh QvJ QyJ.
Import QuH QaUF.
Theorem indexed_storage_workspace_return input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout (wanted:word 64->Prop):
let kept:=storage_index_private_reads en hp dir registry R ks ns ord half parts records zones in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->has_word en(strlit "addr")addr ->has_word en(strlit "key")slot ->
Tables en ->index_message_separation en msg ->
(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
indexed_transaction_address en tx addr ->
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) ->
xgroup_inv X origin en hp registry R packet ->private_storage_apart registry R records zones ->
catalog_directory en hp dir parts records zones ->sourceBase<=w2n dir ->
accounts_at en hp dir(prot_regions registry R X)(acc_vals registry)ks ns ord half ->
retained_read_row en hp bo readout bs r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
(forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64) ->
(forall before mid q,reached index_body en after_storage_mark before ->retained_read_row before mid bo readout bs q ->
table_address q=table_address r ->storage_cache_sites before(retained_read_regions bs q)) ->
(forall b len,kept b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) ->(forall b len,kept b len ->segment_apart b len buf 64) ->
88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->
instance_ready en hp ix ->apart_from(with_builder_buffer kept buf)ix ->w2n bs<=w2n(table_address ix) ->
apart_from kept r ->apart_from(instance_segments ix)r ->
sourceBase<=w2n ws ->witness_storage_cache en hp ws item ->apart_from(reader_protected kept buf ix)item ->
(forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->apart_from(cache_cells ws item)r ->
(forall b n,cache_cells ws item b n ->segment_apart b n buf 64) ->
(forall before cache h,reached index_body en after_storage_mark before ->heap_ptr_at before h ->w2n h<=w2n heap_limit ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->witness_storage_cache before h ws item ->
reached after_storage_mark before cache_body cache ->exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item) ->

account_scan_workspace en bs tx buf arr msg owns X ->
forall peers:word 64->N->Prop,
(forall b len,storage_scan_peer en bs tx msg b len ->peers b len) ->
(forall b len,peers b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) ->
(forall b len,peers b len ->segment_apart b len buf 64) ->
apart_from(with_builder_buffer peers buf)ix ->apart_from peers r ->apart_from(reader_protected peers buf ix)item ->
scan_index_separation en bs ->instance_ready en hp r ->catalog_instance en hp parts records zones ix ->(forall b len,instance_segments ix b len ->X b len) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(account_scan_workspace t bs tx buf arr msg owns(read_mark_regions en t X) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership (read_mark_regions en t X) t dir packet) /\named_storage_index_covered t(read_mark_regions en t X) /\ scan_index_separation t bs /\storage_index_header_floor t bs) /\index_message_separation t msg /\(index_scan_observations en t tx wanted /\transaction_outer_words en t tx /\owns_kept peers en t /\builder_storage_peer_facts t bs bo buf peers /\storage_index_moved en t buf /\reusable_row72_apart t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut.
destruct(covered_initialized_index_from_transaction_address input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts & Stable) & Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Men.
destruct(scan_placed_index input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _) Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2 & next & Ptr2 & Al2 & Grow2 & Name2 & Width2 & Ready2 & Apart2 & Addr2 & Origin2) & Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts")).
{ destruct Ts as(_ & h & ps & rs & zs & os & fs & idx & P & Dt & _);rewrite (proj1(proj2 Dt)),(proj1(proj2 Dir));reflexivity. }
pose proof(register_storage_after_physical_growth X (read_mark_regions en t X) origin en t hp registry R packet dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet(w2n stop-w2n packet)msg fence first owns Group Private Dir Db Men AT (ex_intro _ top2(conj Ptr2(conj Al2 Grow2))) Keep2 Dom Byte Names Ts (fun h Ht=>read_mark_regions_extend en t hp h X H Ht))as Reg.
destruct(register_relocated_catalog_instance en t hp top2 dir parts records zones ix next Dir CI Men Dom Byte Ptr2 (proj1 Grow2) Names (fun b len Dp a C=>Keep2 b len a(or_intror Dp)C) Ready2 Addr2 Origin2)as(more & EndDir & CN).
assert(NextReg:=register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (read_mark_regions en t X) top2 more records zones next Reg EndDir Name2 Width2 CN).
assert(NextCover:named_storage_index_covered t(read_mark_regions en t X)).
{ intros h other PH Ng Rg;assert(other=next)by(apply(reusable_address_unique t h top2 other next(fresh_instance_is_reusable t h other Rg)(fresh_instance_is_reusable t top2 next Ready2));rewrite Name2 in Ng;now injection Ng).
subst other;exact(read_mark_relocated_segments en t hp top2 X ix next H Ptr2 Ready2 Addr2 Origin2 CoverIx). }
pose proof(proj2(scan_placed_index input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp peers ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Bounds Buffer BufLow BufBs BufEnd BufAl HpLow(N.le_refl _) Id Width Ready IxPeer IxBs RowPeer Both WsLow WC CachePeer CacheBounds CacheApart CacheBuf Entries Run Cut))as AllPeerWords.
assert(PeerWords:owns_kept(storage_peer_region en bs tx msg) en t)by(intros b len a Part W;exact(AllPeerWords b len a (Includes b len(or_introl Part)) W)).
assert(OuterWords:transaction_outer_words en t tx).
{ destruct(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & _);exact(storage_scan_peer_keeps_outer en t bs tx msg fence Tx (fun b len a Part W=>AllPeerWords b len a(Includes b len Part) W)). }
assert(Getter:forall g z v,reached index_body en (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg (outer & SlotField & Indexed) Get Time.
exact(proj1(proj1(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg SlotField Indexed Owned (fun u h Site=>Cache u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en (index_record_alloc true)pre ->Tables pre ->heap_ptr_at pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->segment_apart b n buf 64) /\storage_index_live pre h buf Z /\runtime_tables_owning pre bs tx msg fence first owns /\covers_runtime_lookup pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Fresh pre h Site Tb Ph)as(Z & B & Diff0 & Live & C & Rest);exists Z;exact(conj B(conj Diff0(conj Live(conj(proj1 Tb) C)))). }
destruct(scan_row_separation input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first readout hp r addr slot ret D Sys At U Pair Row Before Bo Out H Pal Hi Floor Source A KB ltac:(pose proof(w2n_lt hp);lia) Apart CacheRows HpLow BufLow BufEnd BufAl BsHi BufHi Init Sep K Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Ret & Choice).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))as ReadyQ.
assert(TopEq:h=top2)by(unfold heap_ptr_at in P,Ptr2;rewrite Ptr2 in P;now injection P);subst h.
destruct storage_keeps_account_index_binding as(Closed & AtKey).
assert(Orig:=storage_peer_account_origin en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Init (run_keeps_key _ _ Closed (_,en)(proj1 Men) AtKey _ _ Run) PeerWords).
pose proof(updated_storage_index_separation en t bs hp top2 ix next r q H Id Ready (proj2(proj1(proj2 Row))) ReadyRow Name2 Ready2 Addr2 Origin2 (proj2(proj1(proj2 Ret)))ReadyQ Choice Orig Sep0)as SepT.
assert(Bound:storage_index_header_floor t bs).
{ intros h' other P' N' R';assert(other=next)by(apply(reusable_address_unique t h' top2 other next(fresh_instance_is_reusable t h' other R')(fresh_instance_is_reusable t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;rewrite Addr2;exact IxBs. }
assert(NextPeers:builder_storage_peer_facts t bs bo buf peers).
{ intros h a other Ph Ra N S G.
assert(h=top2)by(unfold heap_ptr_at in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
assert(a=q).
{ apply(reusable_address_unique t top2 top2 a q (proj1(proj2(proj2(proj2(proj2(proj2 Ra)))))) ReadyQ).
pose proof(proj2(proj1(proj2 Ra)));pose proof(proj2(proj1(proj2 Ret)));congruence. }
subst a;exact((returning_storage_peer_facts t bs bo buf peers hp top2 r q ix next Bounds Buffer RowPeer (fun b len p w C Sg=>IxPeer b len p w(or_introl C) Sg) Ptr2 (proj1 Grow2) Ra Name2 Ready2 Eq Loc Addr2 Origin2) top2 q other Ptr2 Ra N S G). }
assert(Moved:storage_index_moved en t buf).
{ split.
{ intros h0 h P0 P';unfold heap_ptr_at in P0,P',H,Ptr2;rewrite H in P0;rewrite Ptr2 in P';injection P0 as <-;injection P' as <-;exact(proj1 Grow2). }
intros h other P' N' R';assert(other=next)by(apply(reusable_address_unique t h top2 other next(fresh_instance_is_reusable t h other R')(fresh_instance_is_reusable t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;exists hp,ix;refine(conj H(conj Id(conj Ready(conj Addr2(conj Origin2 _))))).
intros b len p w Bf Sg;exact(Apart2 b len p w(or_intror Bf)Sg). }
pose proof(updated_row72_reusable en t bs hp top2 ix next r q H Id Ready (proj2(proj1(proj2 Row))) ReadyRow Name2 Ready2 Addr2 Origin2 (proj2(proj1(proj2 Ret)))ReadyQ Choice Sep0)as Row72.
refine(conj(conj _ (conj NextReg(conj NextCover(conj SepT Bound))))(conj Stable (conj Obs (conj OuterWords(conj AllPeerWords (conj NextPeers(conj Moved Row72))))))).
apply(storage_workspace_from_peer_words en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp r readout ret Men Run Init
(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg) Work PeerWords H Row);exists top2,q;auto.
Qed.
End Qa4I.

Module Qabz.
Import Qe2 Qg5 QaG.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qsb Qh5 Qdn Qasm QdC Qpg QaeF Q1R Qal7 QavW Qatf Ql2 QnG QlH QHJ Qb0.
Import QaLd Qauk Qaw7 QbHB Qds.
Import Qp0 QVs Qhy Quj.
Import Qvh QyJ Qdu.
Theorem indexed_storage_workspace_layout {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X en dir packet) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
exists origin registry R ks ns ord half parts records zones hp row st,
let kept:=storage_index_private_reads en hp dir registry R ks ns ord half parts records zones in
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address st)) /\table_bytes st=60 /\catalog_instance en hp parts records zones st /\
heap_ptr_at en hp /\xgroup_inv X origin en hp registry R packet /\private_storage_apart registry R records zones /\
catalog_directory en hp dir parts records zones /\sourceBase<=w2n dir /\accounts_at en hp dir(prot_regions registry R X)(acc_vals registry)ks ns ord half /\
leaf_table_slot en bs 72(table_address row) /\instance_ready en hp row /\table_bytes row=20 /\table_stride row=24 /\
catalog_address_floor dir records zones(w2n bs) /\catalog_protected_region parts records zones buf 64 /\
apart_from kept row /\retained_read_row en hp bo bo bs row /\w2n bs+80<=w2n(table_address row) /\
forall b len,kept b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b /\segment_apart b len buf 64.
Proof.
intros (Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & st & Named & SizeSt & ProtectedSt) & IX)
(_ & Xbuf & Prefix & Index & _) Bound End BsLow BoLow BoFit.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & row & ys & Eq & Slot & W & Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:catalog_address_floor dir records zones(w2n bs)).
{ destruct Floor as(D & Rec & Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:catalog_protected_region parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
exists origin,registry,R,ks,ns,ord,half,parts,records,zones,hp,row,st;cbn zeta;split;[exact Named|split;[exact SizeSt|split;[exact ProtectedSt|]]].
refine(conj H(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj Slot(conj RR(conj W(conj Str(conj Lo(conj Buf _)))))))))))).
split.
- intros b len p size Kept Piece.
exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir
(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Owned:regular bo 72)by(unfold regular,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(proj2(proj1 G row InR))as Apart.
assert(Outside:table_outside_segment bo 72 (table_address row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))(array_capacity(table_arrays_at row))(table_stride row)).
{ repeat split;apply(Apart bo 72 _ _ Owned);unfold instance_segments,array_segments,table_segment;auto 8. }
pose proof Runtime as(h & os & fs & ws & HP & A & Max & BL & TL & MF & Fst & Limit0 & Bs & _).
unfold heap_ptr_at in HP,H;rewrite H in HP;injection HP as <-.
split.
+ unfold retained_read_row;refine(conj Bs(conj Slot(conj BsLow(conj _ (conj _ (conj(fresh_instance_is_reusable en hp row RR)(conj Str(conj Outside(conj _ _)))))))));try lia.
* intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros b len a Piece Cell E;subst a;pose proof(Apart bo 72 b len Owned Piece);unfold contained_word in Cell;rewrite frame_slot_offset in Cell by lia;unfold segment_apart in *;lia.
+ split.
* pose proof(Apart (n2w 88)(w2n bs+80-88)(table_address row)88 Pref(or_introl(conj eq_refl eq_refl)))as Past;unfold segment_apart in Past;change(w2n(n2w 88:word 64))with 88 in Past;pose proof(proj1 RR)as RowLow;change sourceBase with 2701131776 in RowLow;lia.
* intros b len Kept;destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L & Size & Last).
refine(conj L(conj Size(conj Last(conj _ _)))).
-- exact(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet (w2n bs)(w2n arr+128-88) Group AT Dir Lo Prefix ltac:(lia) b len Kept).
-- exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept).
Qed.
End Qabz.

Module QamR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae QbW Qh5 Qam QaJ Qac Qby QaH Qad QbK Qjd Qa2 QaR Qa3 Qar QY QaD QiM Qbi QaAN QbrQ QbE QaUF Qtf.

 
Definition start_kept (bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:=
(b=bs /\len=72) \/(b=tx /\len=72) \/exists q,List.In q rows /\instance_segments q b len.

Lemma block_row_offsets:forall spec,List.In spec block_rows ->record_offset spec+8<=72.
Proof. intros spec I;cbn[block_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

Lemma rows_kept_ready {F}(s t:state 64 F)hu h bs tx rows:
memaddrs t=memaddrs s ->be t=be s ->w2n hu<=w2n h ->owns_kept(start_kept bs tx rows)s t ->
(forall r,List.In r rows ->reusable_instance_ready s hu r) ->forall r,List.In r rows ->reusable_instance_ready t h r.
Proof.
intros D Be Le Keep Rd r In;destruct(Rd r In)as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame s t hu h _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In S))))C).
Qed.

 
Theorem storage_index_protected_start {F}(s t:state 64 F)bs tx buf arr hu os0 r72 fs:
memaddrs t=memaddrs s ->be t=be s ->heap_ptr_at s hu ->
List.Forall2(represents_block_row s bs)block_rows os0 ->represents_block_row s bs account_index_table r72 ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r((os0++[r72])++fs) ->reusable_instance_ready s hu r) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hu ->
owns_kept(start_kept bs tx(os0++fs))s t ->
storage_index_moved s t buf ->reusable_row72_apart t bs ->
storage_index_protected s bs tx buf arr ->storage_index_protected t bs tx buf arr.
Proof.
intros D Be Hu Bl0 B72 Tr Rd BsBuf BufTx TxHu Keep(Grow & Moved)Row72 P h' old' fresh' ix H' B' T' R' G' I'.
destruct(Moved h' ix H' G' I')as(h0 & ref & H0 & G0 & I0 & Addr & Rel & Buf).
unfold heap_ptr_at in H0,Hu;rewrite Hu in H0;injection H0 as <-.
assert(Bl:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(os0++[r72]))
by(apply List.Forall2_app;[exact Bl0|constructor;[exact B72|constructor]]).
destruct(P hu(os0++[r72])fs ref Hu Bl Tr Rd G0 I0)as(S1 & S2 & S3).
pose proof(Grow hu h' Hu H')as Le.
assert(Lift:forall b len,w2n b+len<=w2n hu ->(forall c k,instance_segments ref c k ->segment_apart b len c k) ->
forall c k,instance_segments ix c k ->segment_apart b len c k).
{ intros b len E A c k S;destruct(relocated_index_segment t hu h' ref ix c k I' Addr Rel S)as[O|Hi];[exact(A c k O)|left;lia]. }
assert(Kept:forall r,List.In r(os0++fs) ->reusable_instance_ready t h' r).
{ apply(rows_kept_ready s t hu h' bs tx(os0++fs)D Be Le Keep).
intros r In;apply Rd;apply List.in_app_iff in In;apply List.in_app_iff;destruct In as[In|In];[left;apply List.in_app_iff;now left|now right]. }
assert(KeepRec:forall base,(base=bs \/base=tx) ->forall a,contained_word base 72 a ->memory t a=memory s a).
{ intros base [->| ->] a C;[exact(Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)|exact(Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)]. }
pose proof(w2n_lt buf);pose proof(w2n_lt hu).
assert(Bt:List.Forall2(represents_block_row t bs)block_rows os0)
by(exact(represents_list_kept s t bs block_rows os0 72 D ltac:(lia) block_row_offsets(KeepRec bs(or_introl eq_refl))Bl0)).
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fs)
by(exact(represents_list_kept s t tx tx_rows fs 72 D ltac:(lia) tx_offsets(KeepRec tx(or_intror eq_refl))Tr)).
destruct(List.Forall2_app_inv_l _ _ B')as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(reusable_rows_unique t h' h' bs block_rows o1 os0 B1 Bt);[intros r I;apply R';apply List.in_app_iff;left;apply List.in_app_iff;now left|].
intros r I;apply Kept;apply List.in_app_iff;now left. }
assert(E2:fresh'=fs).
{ apply(reusable_rows_unique t h' h' tx tx_rows fresh' fs T' Tt);[intros r I;apply R';apply List.in_app_iff;now right|].
intros r I;apply Kept;apply List.in_app_iff;now right. }
subst o1 fresh'.
split;[rewrite Addr;exact S1|split;[|exact Buf]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p & In & PS)]].
- apply(Lift(n2w 88)(w2n bs+80-88) ltac:(change(w2n(n2w 88:word 64))with 88;lia) (fun c k=>S2 _ _ c k(or_introl(conj eq_refl eq_refl))) c k Sg).
- apply(Lift tx 72 ltac:(lia) (fun c k=>S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))) c k Sg).
- apply List.in_app_iff in In;destruct In as[In|In];[apply List.in_app_iff in In;destruct In as[In|[->|[]]]|].
+ assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;now left).
destruct(Rd p Ip)as(L & W & Wide & Live).
destruct(reusable_table_contents_segments s hu _ _ _ _ Live L Wide b len PS)as(_ & _ & End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))) c k Sg).
+ assert(At:table_address p=load_table(memory t)bs 72).
{ destruct Br as((_ & Slot) & _);assert(O:record_offset account_index_table=72)by(vm_compute;reflexivity).
rewrite O in Slot;change(table_address p=theWord(gas_cell t bs 72));rewrite Slot;reflexivity. }
assert(Ip:List.In p((os0++[p])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
exact(Row72 h' ix p H' G' I'(R' p Ip)At b len c k PS Sg).
+ assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;now right).
destruct(Rd p Ip)as(L & W & Wide & Live).
destruct(reusable_table_contents_segments s hu _ _ _ _ Live L Wide b len PS)as(_ & _ & End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))) c k Sg).
Qed.

Import QaQ Q1R.
Lemma in_skip_row(os0 fs:list table_instance)r72 q:List.In q(os0++fs) ->List.In q((os0++[r72])++fs).
Proof. intros I;apply List.in_app_iff in I;apply List.in_app_iff;destruct I as[I|I];[left;apply List.in_app_iff;now left|now right]. Qed.

 
Theorem start_kept_geometry {F}(s:state 64 F)bs tx buf arr msg fence first owns bo:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->owns tx 72 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
storage_index_protected s bs tx buf arr ->
exists hu os0 r72 fs,heap_ptr_at s hu /\List.Forall2(represents_block_row s bs)block_rows os0 /\represents_block_row s bs account_index_table r72 /\
List.Forall2(represents_block_row s tx)tx_rows fs /\(forall r,List.In r((os0++[r72])++fs) ->reusable_instance_ready s hu r) /\w2n tx+72<=w2n hu /\
(forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,start_kept bs tx(os0++fs)b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,start_kept bs tx(os0++fs)b len ->segment_apart b len buf 64) /\apart_from(start_kept bs tx(os0++fs))r /\apart_from(start_kept bs tx(os0++fs))ix).
Proof.
intros(hu & os & fs & ws & Hu & _ & _ & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & _ & Gr & Uniq & _) Pre Bf Tx Low BsBuf BufTx P.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os0 & o2 & B0 & B2 & ->).
inversion B2 as[|spec r72 sl ol B72 Bnil];subst.
inversion Bnil;subst.
assert(InAll:forall r,List.In r((os0++[r72])++fs) ->List.In r(((os0++[r72])++fs)++ws))by(intros r I;apply List.in_app_iff;now left).
assert(Rd:forall r,List.In r((os0++[r72])++fs) ->reusable_instance_ready s hu r)by(intros r I;exact(proj1(proj1 Gr r(InAll r I)))).
assert(Ap:forall r,List.In r((os0++[r72])++fs) ->apart_from owns r)by(intros r I;exact(proj2(proj1 Gr r(InAll r I)))).
assert(I72:List.In r72((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
assert(Distinct:forall q,List.In q(os0++fs) ->table_address r72<>table_address q).
{ intros q I E.
rewrite !List.map_app,<-!List.app_assoc in Uniq;cbn[List.app List.map]in Uniq.
apply(List.NoDup_remove_2 _ _ _ Uniq).
apply List.in_app_iff in I;rewrite E;destruct I as[I|I];apply List.in_app_iff;[left;now apply List.in_map|right;apply List.in_app_iff;left;now apply List.in_map]. }
assert(Above:forall q b len,List.In q((os0++[r72])++fs) ->instance_segments q b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hu /\88<=w2n b /\24<=len).
{ intros q b len I S;destruct(Rd q I)as(L & W & Wide & Live).
destruct(reusable_table_contents_segments s hu _ _ _ _ Live L Wide b len S)as(B1 & B3 & B4).
pose proof(Ap q I _ _ b len Pre S)as A;unfold segment_apart in A;change(w2n(n2w 88:word 64))with 88 in A;lia. }
assert(O:record_offset account_index_table=72)by(vm_compute;reflexivity).
assert(TxHu:w2n tx+72<=w2n hu)by lia.
exists hu,os0,r72,fs;refine(conj Hu(conj B0(conj B72(conj Tr(conj Rd(conj TxHu _)))))).
intros hp r ix H Ret Name Size Ready.
unfold heap_ptr_at in H,Hu;rewrite Hu in H;injection H as <-.
assert(r=r72).
{ destruct Ret as(_ & (_ & Slot) & _ & _ & _ & RdR & _).
destruct B72 as((_ & G72) & _);rewrite O in G72.
apply(reusable_address_unique s hu hu r r72 RdR(Rd r72 I72));rewrite Slot in G72;now injection G72. }
subst r.
destruct(P hu(os0++[r72])fs ix Hu Bl Tr Rd Name Ready)as(S1 & S2 & S3).
split;[|split;[|split]].
- intros b len [(-> & ->)|[(-> & ->)|(q & I & S)]];[lia|lia|].
destruct(Above q b len(in_skip_row os0 fs r72 q I)S);lia.
- intros b len [(-> & ->)|[(-> & ->)|(q & I & S)]];unfold segment_apart;[lia|lia|].
pose proof(Ap q(in_skip_row os0 fs r72 q I)buf 64 b len Bf S)as A;unfold segment_apart in A;lia.
- intros b len c k K Sc;pose proof(Above r72 c k I72 Sc)as(Cb & _).
destruct K as[(-> & ->)|[(-> & ->)|(q & I & S)]].
+ unfold segment_apart;lia.
+ exact(Ap r72 I72 tx 72 c k Tx Sc).
+ exact(proj2 Gr r72 q(InAll r72 I72)(InAll q(in_skip_row os0 fs r72 q I))(Distinct q I)b len c k S Sc).
- intros b len c k K Sc;destruct K as[(-> & ->)|[(-> & ->)|(q & I & S)]].
+ pose proof(S2(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))Sc)as A;unfold segment_apart in A|-*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+ exact(S2 tx 72 c k(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
+ exact(S2 b len c k(or_intror(or_intror(ex_intro _ q(conj(in_skip_row os0 fs r72 q I)S))))Sc).
Qed.
End QamR.

Module Qape.
Import Qbzn.
Import Qa3g QaDU.
Import Qtn.
Import QbLT Qaiu.
Import QbLU QPs QbaE Qve.
Import Qb3p.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Import QBJ QbdY.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import Qbb QLh Q8d Qek Qqg Qah.
Import Qh5 QxQ Qrm QUD QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbl Qaw QxQ ProtectedGlobal Qab QZ QBJ QajY QdI Qrt Qep Qat3 QgX QhU.
Import panLang.
Import QaKx QaeF QamL QRI Qhe QcJ QaP Qcg QG QeG Qap QbN QfX Qan QbR.
Import Qav Qak Qcb Qai Qe8 QcB.
Import Qbat QbdL Qve QaY.
Import QFW Qd4 Qbj8 QauB Qh5 Qrt.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qbpr QatN Qatw Qhy Quj Qsb Qh5 Qasm QdC Qpg QaeF Q1R Qal7 QavW Qatf Ql2 QnG QlH QHJ Qb0.
Import QaLd Qauk QbHB Qds.
Import Qp0 QbmM Qaw7 Qa1K.
Import QcbE QcbF Qde Qbr2 Qdn.
Import Qb3o QbdC QcbG QYk.
Import Qa4I QvJ Qabz Qvh QHE QFY QyJ QbE.
Import QuH QaUF.
Import QamR QfU Qaz.
 
Definition scan_extra {F}(en:state 64 F)bs tx arr (X:word 64->N->Prop) b len:Prop:=
X b len \/ (b=block_key_address bs /\len=receipt_region_size (block_key_address bs) arr) \/
exists h os r72 fs,heap_ptr_at en h /\
List.Forall2(represents_block_row en bs)block_rows os /\represents_block_row en bs account_index_table r72 /\
List.Forall2(represents_block_row en tx)tx_rows fs /\
(forall r,List.In r((os++[r72])++fs) ->reusable_instance_ready en h r) /\
start_kept bs tx(os++fs)b len.

Import Qpp.
 
Definition scan_live_regions {F}(en:state 64 F)sources b len:Prop:=
storage_iterator_segments sources b len \/
exists h ix,heap_ptr_at en h /\FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready en h ix /\instance_segments ix b len.

Definition scan_cache_separated {F}(en:state 64 F)hp bs tx arr buf msg dir packet X scope r item:Prop:=
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) \/
(apart_from(instance_segments item)r /\apart_from(fun b len=>b=buf /\len=64)item /\
apart_from(storage_scan_peer en bs tx msg)item /\
(forall b len,w2n bs<=w2n b ->scan_extra en bs tx arr scope b len ->
forall p width,instance_segments item p width ->segment_apart b len p width) /\
cache_directory_packet en hp bs buf dir packet X r item).

Definition scoped_storage_sites {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop)(X scope:word 64->N->Prop):Prop:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
forall hp r ix,heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready en hp ix ->
exists addr slot ws item,has_word en(strlit "addr")addr /\has_word en(strlit "key")slot /\
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall before mid q,reached index_body en after_storage_mark before ->retained_read_row before mid bo bo bs q ->
table_address q=table_address r ->storage_cache_sites before(retained_read_regions bs q)) /\
sourceBase<=w2n ws /\
witness_storage_cache en hp ws item /\
(w2n ws+40<=w2n bs /\scan_cache_separated en hp bs tx arr buf msg dir packet X scope r item) /\apart_from(instance_segments ix)item /\
witness_cache_after_workspaces start ws /\
let peers:=storage_scan_peer en bs tx msg in
apart_from(with_builder_buffer peers buf)ix.
Theorem indexed_workspace_with_scope input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret (wanted:word 64->Prop) X(extra scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
index_message_separation en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall h,heap_ptr_at en h ->w2n bo+72<=w2n h) ->
(forall hp st,heap_ptr_at en hp ->FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready en hp st ->w2n bs<=w2n(table_address st)) ->scan_index_separation en bs ->
(forall h st,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready en h st ->forall b len,instance_segments st b len ->X b len) ->
(forall addr,has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr) ->
(forall hp r ix,heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready en hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix) ->
(forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(account_scan_workspace t bs tx buf arr msg owns(read_mark_regions en t X) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership (read_mark_regions en t X) t dir packet) /\named_storage_index_covered t(read_mark_regions en t X) /\scan_index_separation t bs /\storage_index_header_floor t bs) /\index_message_separation t msg /\(index_scan_observations en t tx wanted /\transaction_outer_words en t tx /\owns_kept extra en t /\builder_storage_peer_facts t bs bo buf extra /\storage_index_moved en t buf /\reusable_row72_apart t bs /\owns_kept(storage_scan_peer en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:table_address r=load_table(memory en)bs 72)by(change(table_address r=theWord(gas_cell en bs 72));now rewrite(proj2 Bind)).
pose proof(apart_instances r ix (proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
assert(SepBuf:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64).
{ intros b0 size [(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell en bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J) buf 64 b0 size Scratch Seg)as Apart0;unfold segment_apart in *;lia. }
pose proof WC as(_ & _ & _ & WsBefore & Base & Wide & Stride & Contents).
assert(Bounds:forall b n,instance_segments item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp)by(exact(table_contents_segments _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds (table_address item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,cache_cells ws item b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b len [(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(storage_scan_peer_geometry en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,storage_scan_peer en bs tx msg b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,storage_scan_peer en bs tx msg b len ->segment_apart b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:apart_from(storage_scan_peer en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(registered_read_row_above_block en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:apart_from(cache_cells ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold segment_apart;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,cache_cells ws item b n ->segment_apart b n buf 64).
{ intros b len [(-> & ->)|C];unfold segment_apart;[lia|destruct CacheSeg as[L|[_ [B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold segment_apart in *;lia]]. }
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB & EA & ER & EI).
set(combined:=fun b len=>storage_scan_peer en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b)by(intros b len [C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->segment_apart b len buf 64)by(intros b len [C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:apart_from combined r)by(intros b len p w [C|C] Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:apart_from(with_builder_buffer combined buf)ix).
{ intros b len p w [[C|C]|Buf] Sg;[exact(PI b len p w(or_introl C) Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf) Sg)]. }
enough(Post:(account_scan_workspace t bs tx buf arr msg owns(read_mark_regions en t X) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership (read_mark_regions en t X) t dir packet) /\named_storage_index_covered t(read_mark_regions en t X) /\scan_index_separation t bs /\storage_index_header_floor t bs) /\index_message_separation t msg /\index_scan_observations en t tx wanted /\transaction_outer_words en t tx /\owns_kept combined en t /\builder_storage_peer_facts t bs bo buf combined /\storage_index_moved en t buf /\reusable_row72_apart t bs).
{ destruct Post as(Wfinal & SepFinal & ObsFinal & OuterFinal & KeepFinal & FactsFinal & MovedFinal & ApartFinal);exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj (fun b len a E C=>KeepFinal b len a(or_intror E) C) (conj(builder_storage_peer_subset t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E) C))))))))). }
assert(Select:private_scan_frame en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_ & _ & _ & _ & Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold segment_apart;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin & registry & R & ks & ns & ord & half & parts & records & zones & Group & Priv & Dir & Db & AT & CProt & Apart & CacheFrame & PrivateBounds).
refine(indexed_storage_workspace_return input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia) H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia) ltac:(lia) ltac:(lia) Al ltac:(lia) Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined (fun _ _ C=>or_introl C) CB CA CI CR _ Separation Ready (conj Live CProt)(Covers hp ix H Name Live) Run Cut).
- intros b len C;destruct(PrivateBounds b len C)as(L & K & E & Before0 & _);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width [C|(-> & ->)] SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+ exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+ exact(PI buf 64 p width (or_intror(conj eq_refl eq_refl)) SegI).
- intros b len p width [[C|(-> & ->)]|I] Which.
+ exact(CacheFrame b len p width C Which).
+ destruct CacheSeg as[L|(_ & Ap & _)];[specialize(L p width Which);unfold segment_apart;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+ exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(storage_cache_entries input ctxt s0 k sys before cache h lower ws item D Sys (reached_trans _ _ _ _ _ _ At Path) U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width [[C|(-> & ->)]|I] Which.
+ pose proof(CB b len C)as(_ & _ & _ & BL0);destruct CacheSeg as[L|(_ & _ & Peers & More & _)];[specialize(L p width Which);unfold segment_apart;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+ destruct CacheSeg as[L|(_ & Ap & _)];[specialize(L p width Which);unfold segment_apart;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+ exact(Peer b len p width I Which).
Qed.
End Qape.

Module QcSr.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QkG Q8E Qa3 Qby Qas QY Qape QbK QfU QkL Q1R Q4V Qam Qar Qaz Qbpq Qa3g QaJ.
Open Scope N_scope.

 
Theorem scan_cache_peers {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix:
cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_locations pl bs msg item ->
retained_read_row en hp bo bo bs r ->
FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
w2n bs<=w2n(table_address ix) ->
(forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
forall b len,instance_segments ix b len ->segment_apart b len p k) ->
w2n bs<=w2n buf ->w2n buf+64<=w2n tx ->
w2n bs<=w2n(block_key_address bs) ->w2n(block_key_address bs)<=w2n arr+128 ->w2n arr+128<=w2n msg ->
apart_from(scan_live_regions en sources)item ->
apart_from(instance_segments item)r /\apart_from(fun b len=>b=buf /\len=64)item /\
apart_from(storage_scan_peer en bs tx msg)item /\
apart_from(scan_extra en bs tx arr(scan_live_regions en sources))item.
Proof.
intros(_ & _ & _ & h & os & fs & warm & (_ & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) & Cache)
Loc (_ & (_ & Field) & _ & _ & _ & R & _) Name IxLo IxHi BufLo BufHi KeyLo KeyHi ArrHi Live.
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n msg+176 ->
forall p k,instance_segments item p k ->segment_apart b len p k).
{ intros b len L U p k Seg;specialize(Loc p k Seg);unfold segment_apart;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->apart_from(instance_segments q)item).
{ intros q I;apply apart_instances;intros b len p k S;apply(Cache q I b len p k(or_intror S)). }
split.
{ destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(gas_cell en bs 72=Word(table_address q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(reusable_address_unique en h hp q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(apart_instances _ _ (Rows r I)). }
split;[intros b len p k (-> & ->);apply Band;lia|split].
- intros b len p k [Peer|(h0 & q & Ready & Slot & Seg)] Piece.
+ destruct(storage_peer_region_cases en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & -> & -> & _)]]]];try solve[apply Band;[lia|lia|exact Piece]].
* destruct(Loc p k Piece)as[(_ & L)|High];[right;lia|exact(IxHi p k Piece High _ _ (or_introl(conj eq_refl eq_refl)))].
* apply(Rows q I _ _ p k);[left;auto|exact Piece].
+ destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & _)).
change(gas_cell en tx 32=Word(table_address src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(reusable_address_unique en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- intros b len p k [Scope|[(-> & ->)|(h0 & old & r72 & fresh & Ptr & B & B72 & T & Rd & Keep)]] Piece.
+ exact(Live _ _ _ _ Scope Piece).
+ apply Band;[lia|unfold receipt_region_size;lia|exact Piece].
+ assert(E:old++[r72]=os).
{ refine(reusable_bound_rows_agree en h0 h bs (block_rows++[account_index_table]) (old++[r72]) os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(reusable_bound_rows_agree en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q & I & Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
refine(Rows q _ b len p k Seg Piece).
rewrite <-E,<-G;repeat rewrite in_app_iff in *;tauto.
Qed.
End QcSr.

Module QbQS.
Import Qam.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaw QkG QcSr Qbzn Q8E Qby Qas Qbl Qape Qa7 Qhy Q1R Qar Qaz Qp0 Qad QaX Qdn.
Open Scope N_scope.

 
Definition scan_cache_at {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
witness_storage_cache en bs ws item \/
((exists kb,cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
cache_locations pl bs msg item /\apart_from(scan_live_regions en sources)item /\
(forall h ix,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready en h ix ->forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
forall b len,instance_segments ix b len ->segment_apart b len p k) /\
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).

Theorem scan_cache_at_entry {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item r:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
account_scan_workspace en bs tx buf arr msg owns X ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
88<=w2n bs ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
scan_cache_at en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
witness_storage_cache en hp ws item /\scan_cache_separated en hp bs tx arr buf msg dir packet X (scan_live_regions en sources) r item.
Proof.
intros owns Work (Lo & Hi) End Bs Floor Buf Tx H Ret [Early|((kb & Prefix) & Loc & Live & Index & Reg)].
- destruct Early as(Name & Slot & W & Space & L & Width & Wide & Contents).
split.
+ pose proof(proj1(proj2(proj2(proj2 Ret))))as Limit.
refine(conj Name(conj Slot(conj W(conj Space(conj L(conj Width(conj Wide _))))))).
destruct Contents as(Min & Ak & An & Ao & E & Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia.
+ left;intros b len I;pose proof(table_contents_segments en bs _ _ _ _ Contents L Wide b len I);lia.
- pose proof(proj1 Prefix)as(h & Ph & _ & _ & _ & Cache).
assert(h=hp)by(unfold heap_ptr_at in H,Ph;rewrite H in Ph;now injection Ph);subst h.
pose proof Reg as((h & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & top & ps & rs & zs & os & fs & ix & Ptr & _ & _ & _ & _ & _ & _ & Name & _ & Low & Ready & _).
destruct(scan_cache_peers en hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix Prefix Loc Ret Name ltac:(lia)(Index top ix Ptr Name Ready)ltac:(lia) Tx ltac:(lia) ltac:(lia) ltac:(lia) Live)
as(Read & Scratch & Peers & More).
split;[exact Cache|right].
exact(conj Read(conj Scratch(conj Peers(conj (fun b len (_:w2n bs<=w2n b) C p w=>More b len p w C)
(cache_private_frame en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia) Floor Bs H Ret))))).
Qed.
End QbQS.

Module Qa14.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qaw Qa3 Qby Qas Qds Qdu QT Qdf Qbl QZ Qa2 Qbd QbK QBJ Qhy QxQ Qbi QaH Qam Qar Qab7 Qfm Qad QaX QaR QbW.
Open Scope N_scope.

Import panLang.
Definition scan_read_regions {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix b len:Prop:=
(b=bs /\len=80) \/ (b=tx /\len=72) \/ (b=msg /\len=176) \/
(b=pl /\len=64) \/ (b=bo /\len=72) \/
directory_read_piece s hp dir parts records zones b len \/instance_segments ix b len \/
exists os fs ws q,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\
reusable_instance_group s hp owns((os++fs)++ws) /\List.In q((os++fs)++ws) /\instance_segments q b len.

Lemma scan_read_lookup {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:
heap_ptr_at s hp ->
covers_runtime_lookup s bs tx msg owns (scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix).
Proof.
intros Hp h os fs ws H B T W G a [C|[C|[C|(q & b & n & I & S & C)]]].
- exists bs,80;split;[left;auto|exact C].
- exists tx,72;split;[right;left;auto|exact C].
- exists msg,176;split;[right;right;left;auto|exact C].
- assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
exists b,n;split;[do 7 right;exists os,fs,ws,q;auto 8|exact C].
Qed.

Lemma scan_read_early {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
forall a,system_early_catalog_cells pl bo a ->
exists b n,scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix b n /\contained_word b n a.
Proof.
intros P B a [<-|[<-|[<-|[<-|[]]]]].
all:first [exists pl,64;split;[do 3 right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]
|exists bo,72;split;[do 4 right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]].
Qed.

Lemma scan_read_bounds {F}(s:state 64 F)hp bs tx msg pl bo (arr:word 64) buf (owns:word 64->N->Prop) dir parts records zones ix floor:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->
owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->
catalog_directory s hp dir parts records zones ->catalog_address_floor dir records zones floor ->w2n bs<=floor ->
catalog_protected_region parts records zones buf 64 ->
instance_ready s hp ix ->w2n arr+128<=w2n(table_address ix) ->apart_from(fun b n=>b=buf /\n=64)ix ->
forall b len,scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n pl<=w2n b /\segment_apart b len buf 64.
Proof.
intros L P B O A K T M Prefix Buffer Dir Floor BF (Cov & Rows & Lists) R Low Ap b len C.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(os & fs & ws & q & _ & _ & _ & G & J & S)]]]]]]].
1-5:unfold segment_apart;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(directory_piece_bounds s hp dir parts records zones Dir b len D).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len D).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 Cat Cov Rows Lists b len D);unfold segment_apart in *;lia.
- pose proof(ready_segments_above s hp ix R b len I).
destruct R as(Base & _ & Wide & Live).
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len I).
pose proof(Ap buf 64 b len(conj eq_refl eq_refl)I);unfold segment_apart in *;lia.
- destruct(proj1 G q J)as((Base & _ & Wide & Live) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len S).
pose proof(Away _ _ _ _ Prefix S)as Before.
pose proof(Away _ _ _ _ Buffer S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Before;lia.
Qed.

 
Definition scan_region_property {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64)
(P:(word 64->N->Prop)->Prop):=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->P(scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix)).

Lemma scan_region_frame {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) P:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s hp ->
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->
exists X,P X /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n pl<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,system_early_catalog_cells pl bo a ->exists b n,X b n /\contained_word b n a).
Proof.
intros owns L A B O K T F0 Hp
(Runtime & h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & PropX) & Last).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof Runtime as(th & os & fs & ws & Ptr & _ & _ & _ & TL & MF & Fst & Limit & _).
assert(th=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst th.
pose(X:=scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix).
exists X;split;[exact(PropX ix Name Ready)|split].
- assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Buffer:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
exact(scan_read_bounds s hp bs tx msg pl bo arr buf owns dir parts records zones ix floor L A B O K T ltac:(lia) ltac:(lia)
Prefix Buffer Dir Floor F0 (proj1(proj2(proj2(proj2 Regions)))) Ready Start Scratch).
- split;[exact(scan_read_lookup s hp bs tx msg pl bo owns dir parts records zones ix Hp)|split].
+ split;[exact Runtime|exists hp,parts,records,zones,old,fresh,ix].
do 17(split;[assumption|]);split;[split;[exact Heat|intros b len C;do 5 right;left;exact C]|exact Last].
+ split.
* intros q N R b len Seg.
rewrite Name in N;injection N as E.
assert(ix=q)by(exact(reusable_address_unique s hp hp ix q(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable s hp q R)E)).
subst q;do 6 right;left;exact Seg.
* exact(scan_read_early s hp bs tx msg pl bo owns dir parts records zones ix ltac:(pose proof(w2n_lt bs);lia) ltac:(pose proof(w2n_lt arr);lia)).
Qed.
End Qa14.

Module Qbsp.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QkG Qa14 Q8E Qby Qas Qds Qdu Qdf Qbl QbK Qhy QkL Qam Qar Qab7 Qad QbW Qdn.
Open Scope N_scope.

Import panLang.

 
Definition marked_cache_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(exists kb,cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf)msg fence first) /\
cache_locations pl bs msg item /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
catalog_protected_region ps rs zs p k /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k).

Theorem marked_cache_cover {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
marked_cache_packet s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
exists h,heap_ptr_at s h /\witness_storage_cache s h ws item /\
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item).
Proof.
intros PL BS BO A T Lo
((kb & (h & Ptr & _ & _ & _ & Ready) & _ & _ & top & os & fs & ws0 &
(_ & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & B & Tr & W & Group & _) & Peers) &
Loc & Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Far) & Last).
exists h;split;[exact Ptr|split;[exact Ready|]].
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Loc p k Seg)as Place.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr & J & S)]]]]]]].
1-5:unfold segment_apart;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
destruct Place as[Low|High].
+ pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len D);right;lia.
+ destruct(proj1(Far p k Seg High))as(Cov & Rec & Lists).
pose proof(catalog_pieces_apart s hp dir parts records zones p k Cat Cov Rec Lists b len D);unfold segment_apart in *;lia.
- destruct Place as[Low|High];[|exact(proj2(Far p k Seg High)ix N R b len I)].
rewrite Name in N;injection N as E.
assert(index=ix)by(exact(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Live)(fresh_instance_is_reusable s hp ix R)E)).
subst ix;pose proof(ready_segments_above s hp index R b len I);right;lia.
- assert(oo=os)by(apply(reusable_bound_rows_agree s hp top bs _ _ _ B0 B);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(reusable_bound_rows_agree s hp top tx _ _ _ T0 Tr);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws0)by(apply(reusable_bound_rows_agree s hp top msg _ _ _ W0 W);
intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(Peers q J p k b len(or_intror Seg)S);unfold segment_apart in *;lia.
Qed.

Import QdI QaX Qbi.
Theorem initial_marked_cache_cover {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->
88<=w2n pl ->w2n pl+64<=w2n ws ->witness_storage_cache s bs ws item ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) ->
exists h,heap_ptr_at s h /\witness_storage_cache s h ws item /\
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item).
Proof.
intros PL BS BO A T Lo L Early (Name & Slot & W & Space & Low & Width & Wide & Contents)
(Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Named & Size & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
Heat & Last).
pose proof Runtime as(top & _ & _ & _ & Ptr & _ & _ & Bt & Tf & Fm & M & End & _).
assert(top=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
exists hp;split;[exact H|split].
{ refine(conj Name(conj Slot(conj W(conj Space(conj Low(conj Width(conj Wide _))))))).
destruct Contents as(Min & Ak & An & Ao & E & Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia. }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(table_contents_segments s bs _ _ _ _ Contents Low Wide p k Seg).
pose proof(ready_segments_above s bs item (conj Low(conj Width(conj Wide Contents)))p k Seg).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr & J & S)]]]]]]].
1-5:unfold segment_apart;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len D);right;lia.
- rewrite Named in N;injection N as E.
assert(index=ix)by(exact(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Live)(fresh_instance_is_reusable s hp ix R)E)).
subst ix;pose proof(ready_segments_above s hp index R b len I);right;lia.
- pose proof(proj2(proj1 Gr q J)(n2w 88)(w2n bs+80-88)b len
ltac:(left;left;left;do 5 right;auto) S)as Away.
destruct(proj1(proj1 Gr q J))as(Base & _ & WideQ & LiveQ).
pose proof(reusable_table_contents_segments s hp _ _ _ _ LiveQ Base WideQ b len S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qbsp.

Module QbHC.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaw QkG QcSr Qbzn Q8E Qby Qas Qbl Qape Qa7 Qhy Q1R Qar Qaz Qp0 Qad QaX Qdn.
Open Scope N_scope.


Import QbQS Qbsp Qam.

 
Definition scan_cache_start {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(w2n pl+64<=w2n ws /\witness_storage_cache en bs ws item) \/
((exists kb,cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
cache_locations pl bs msg item /\apart_from(scan_live_regions en sources)item /\
(forall h ix,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready en h ix ->forall p k,instance_segments item p k ->w2n msg+176<=w2n p ->
forall b len,instance_segments ix b len ->segment_apart b len p k) /\
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).


Theorem scan_cache_start_split {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
scan_cache_start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
scan_cache_at en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item /\
((w2n pl+64<=w2n ws /\witness_storage_cache en bs ws item) \/
marked_cache_packet en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item).
Proof.
intros [Early|(Prefix & Loc & Live & Index & Reg)].
- split;[left;exact(proj2 Early)|now left].
- split;[right;exact(conj Prefix(conj Loc(conj Live(conj Index Reg))))|right].
destruct Reg as(Runtime & hp & parts & records & zones & old & fresh & ix &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & _ & Far) & Last).
split;[exact Prefix|split;[exact Loc|split;[exact Runtime|]]].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros p k J L;split;[|intros q N R;exact(Index hp q H N R p k J L)].
destruct(Far p k J)as[Low|(_ & Clear)];[|exact Clear].
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _);lia.
Qed.
End QbHC.

Module QbhU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qq9 QbHC Qbzn Q8E Qby Qas QuH Qbl Qape Qa7 Qhy Q1R QaQ Qam Qar Qaz Qtf Qab7 Qpp Qad Qdn.
Open Scope N_scope.
Import alignment.

Import Parameters.

Definition scan_cache_geometry {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(w2n pl+64<=w2n ws /\witness_storage_cache en bs ws item) \/
((exists h,heap_ptr_at en h /\witness_storage_cache en h ws item) /\cache_locations pl bs msg item /\
runtime_tables_owning en bs tx msg fence first(scan_high_arrays msg item) /\
(forall p k,scan_high_arrays msg item p k ->
(forall b len,scan_live_regions en sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at en h ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready en h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) /\
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered en bs dir packet X item)).

Theorem scan_cache_geometry_start {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r:
sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->storage_key_order bs tx ->w2n bs<=w2n arr+128 ->
storage_index_protected s bs tx buf arr ->builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
scan_cache_geometry s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
scan_cache_start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Low End Key Bound Prot Peers Ptr Ret [Cold|((top & P & Ready) & Loc & High & Gap & Reg)];[now left|right].
split;[exists(block_key_address bs);exact(scan_cache_from_high s bs pl rows n bo arr tx log buf msg fence first packet stop ws item top Low End Key P Ready Loc (proj1 Reg) High)|].
split;[exact Loc|split;[|split;[|exact Reg]]].
- destruct Reg as(_ & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bd & Regions & (_ & (_ & st & Named & Size & Live & _) & _) & Last).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
intros b len p k C J;destruct(Loc p k J)as[(_ & E)|A];[right|exact(proj1(Gap p k(conj J A))b len C)].
destruct C as[Src|(h1 & q & H1 & Nq & Rq & S)].
+ pose proof(proj1(Peers hp r st Ptr Ret Named Size Live)b len Src);lia.
+ assert(h1=hp)by(unfold heap_ptr_at in Ptr,H1;rewrite Ptr in H1;now injection H1);subst h1.
destruct(Prot hp os fs q Ptr Bl Tr (fun v I=>proj1(proj1 G v I))Nq Rq)as(L & _).
pose proof(ready_segments_above s hp q Rq b len S);lia.
- intros h ix H N R p k J A;exact(proj2(Gap p k(conj J A))h ix H N R).
Qed.
End QbhU.

Module Qdmj.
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
Import QaRJ QT Qdb Qay Q7C QuG Qb5 Qlb QMd Qh8 QRI Qan QJ QN Qa9.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Local Abbreviation getter:=(function_body guestFn_get_pre_tx_storage).

Definition getter_helpers:=Eval vm_compute in grow_preparation 20(source_callees getter).
Definition getter_member:=member_name getter_helpers.
Definition other_scan_helpers:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_pre_tx_storage")))(callees(function_body guestFn_idx_start_storage))).
Definition scan_member:=member_name other_scan_helpers.
Example scan_scope_checks:
forallb(excluded_entry world_mark getter_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)getter_member)(functions guestAst)=true /\
excludes_site(fun _=>false)getter_member getter=true /\
forallb(excluded_entry world_mark scan_member)(functions guestAst)=true /\
forallb(fun f=>bool_decide(f=strlit "get_pre_tx_storage")||scan_member f)(callees(function_body guestFn_idx_start_storage))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem scan_world_origin {F}(h y:state 64 F):
code h=guest_table ->reached(function_body guestFn_idx_start_storage)h after_storage_mark y ->
exists site x args ls rt,lreach(function_body guestFn_idx_start_storage)h site x /\
calls_here site(strlit "get_pre_tx_storage")args /\
QJ.entry_call x(strlit "get_pre_tx_storage")args getter ls rt /\
lreach getter(set_locals ls(dec_clock x))after_storage_mark y.
Proof.
intros C At.
destruct scan_scope_checks as(M & G & B & Outside & All).
destruct(first_called_scope _ _ _ _ At)as[L|(site & x & f & args & b & ls & rt & L & Here & En & Rest)].
{ exfalso;refine(ncall_reach _ _ _ _ (strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")] _ L (conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(calls_callees _ _ _ _ (Qdb.lreach_sub _ _ _ _ L) Here)as In.
pose proof(proj1(forallb_forall _ _) All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(reached_mark_is_lexical _ _ _ (set_locals ls(dec_clock x)) _ _ M G B Cx Rest eq_refl).
- pose proof(excluded_body _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(excluded_reach _ _ Outside _ (set_locals ls(dec_clock x)) _ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
End Qdmj.

Module QbWt.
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
Import Qdmj Qdv QT QU Qdb QuG Qlb QFW QlQ QRI Qan QJ Qac Qbx QkV QN Qa9.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Local Abbreviation getter:=(function_body guestFn_get_pre_tx_storage).

Import extra.

Theorem scan_getter_mark {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->
lreach getter s after_storage_mark y ->
exists en fin rv,state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame y=state_frame fin.
Proof.
intros C Key L.
assert(Here:calls_here after_storage_mark(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[function_body guestFn_get_pre_tx_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b & ls & rt & v & mid & En & Get & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
pose proof(storage_lookup_return_frame (set_locals ls(dec_clock s)) mid v C Get)as Frame.
set(after:=set_var(strlit "v")v(set_locals(locals s)mid))in L.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(u & Test & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval after _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval after _)as[x|]in Test;try discriminate Test;destruct(_ <=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as <-.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(before & Mark & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
apply lreach_deccall_inv in L;destruct L as[[_ ->]|(br & lr & rr & vr & zr & _ & _ & _ & _ & Last)].
2:{ exfalso;eapply ncall_reach;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,fin,rv end.
exact(conj Frame(conj eq_refl(conj Body Exit))).
Qed.

Example scan_getter_sites:
forallb(fun p=>negb(is_call_to(strlit "get_pre_tx_storage")p)||bool_decide(p=builder_read_bind true))(subs index_body)=true.
Proof. vm_compute;first[reflexivity|match goal with |-context[?d (?a = ?b)]=>destruct(d(a=b));[reflexivity|congruence]end]. Qed.

Theorem scan_mark_origin {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->
reached index_body s after_storage_mark y ->
exists x en fin rv,lreach index_body s (builder_read_bind true)x /\
state_frame en=state_frame x /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame y=state_frame fin.
Proof.
intros C Key At.
destruct(scan_world_origin s y C At)as(site & x & args & ls & rt & L & Call & En & Inside).
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(proj1(forallb_forall _ _)scan_getter_sites site (Qdb.lreach_sub _ _ _ _ L))as Site.
apply orb_true_iff in Site as[Bad|Site].
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate Bad. }
apply bool_decide_spec in Site;subst site.
destruct Call as[_ <-].
assert(A:has_word x(strlit "addr")addr).
{ unfold has_word;rewrite(lreach_lkeep (strlit "addr") index_body s (builder_read_bind true) x ltac:(vm_compute;reflexivity) L);exact Key. }
destruct En as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cx,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists x;lazymatch type of Inside with lreach _ ?st _ _=>destruct(scan_getter_mark st y addr Cx eq_refl Inside)as(en & fin & rv & Rest)end.
exists en,fin,rv;exact(conj L Rest).
Qed.
End QbWt.

Module QcbK.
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
Import Qaw QcA QbWt Qas QT Qah QU Qbl Qaiu QQ QFW Qab QRI QJ Qac QMS QdI Qam Qa9 Qlf QbVU Qdn.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.

 
Theorem initial_scan_mark {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->has_word s(strlit "addr")addr ->sourceBase<=w2n ws ->
(forall x,lreach index_body s (builder_read_bind true)x ->
Tables x /\indexed_transaction_address x tx addr /\witness_storage_cache x bs ws item) ->
reached index_body s after_storage_mark y ->
witness_storage_cache y bs ws item /\Tables y.
Proof.
intros owns Tables M Key Low Pre At.
destruct(scan_mark_origin s y addr(proj1 M)Key At)as(x & en & fin & rv & L & Entry & Addr & Run & Exit).
destruct(Pre x L)as(Tx & Ix & Cache).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(registered_scan_tables_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Tx)as Te.
destruct(indexed_transaction_address_frame x en tx addr Entry Ix)as(aw & Cell & Index).
destruct(registered_storage_outer_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv
Me Te Addr Cell Index Run)as(Done & Keep).
split;[|exact(registered_scan_tables_frame fin y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)].
change(witness_storage_cache(state_frame y)bs ws item);rewrite Exit;change(witness_storage_cache fin bs ws item).
assert(C:witness_storage_cache en bs ws item)by(change(witness_storage_cache(state_frame en)bs ws item);rewrite Entry;exact Cache).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame en fin bs bs ws item C(N.le_refl _) _ D B _).
- exact(run_keeps_key _ _(proj1 decoder_keeps_ws)(function_body guestFn_record_pre_state_read,en)(proj1 Me)eq_refl _ _ Run).
- intros b len a Seg W.
destruct(cache_regions_fit en bs ws item Low C b len Seg)as(H & _ & End).
apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;left;do 5 right;auto.
+ unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcbK.

Module QcbL.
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
Import QUD Qd4 QT QU QuG Qlb QqN QQ QFW QlQ Qan Qac QkV QN Qa9.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).

Theorem scan_key_prefix {F}(s x:state 64 F)buf(P:state 64 F->Prop):
mapped s ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall p a b,index_key_piece p ->mapped a ->has_word a(strlit "kb")buf ->
evaluate(p,a)=(None,b) ->P a ->locals b=locals a /\P b) ->
P s ->lreach index_body s (builder_read_bind true)x ->P x.
Proof.
intros M KB Frame Step Init L.
assert(Here:calls_here (builder_read_bind true)(strlit "get_pre_tx_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[function_body guestFn_idx_start_storage body]in L.
apply lreach_dec_inv in L;destruct L as[[E _]|(v & Read & _ & L)];[discriminate E|].
change(FLOOKUP(globals s)builder_key=Some v)in Read;rewrite KB in Read;injection Read as <-.
set(cur:=set_var(strlit "kb")(ValWord buf)s)in L.
assert(K:has_word cur(strlit "kb")buf)by(unfold cur,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:P cur)by exact(Frame s cur eq_refl Init).
assert(Mc:mapped cur)by exact M.
do 3 (apply lreach_seq_inv in L;destruct L as[[E _]|[L|(next & Run & L)]];
[discriminate E|exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity|];
lazymatch type of Run with evaluate(?p,_)=_=>destruct(Step p cur next ltac:(unfold index_key_piece;auto 6) Mc K Run R)as(Loc & R')end;
assert(K':has_word next(strlit "kb")buf)by(unfold has_word;rewrite Loc;exact K);
pose proof(mapped_preserved _ _ _ _ Run Mc)as M';
clear Mc K R Loc Run;clear cur;rename next into cur,R' into R,K' into K,M' into Mc).
apply lreach_deccall_inv in L;destruct L as[[E _]|(b & ls & rt & val & mid & En & Get & _ & _ & L)].
{ rewrite E in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mc) En D)as ->.
pose proof(get_return_frame (set_locals ls(dec_clock cur))mid val(proj1 Mc)Get)as Eq.
apply lreach_seq_inv in L;destruct L as[[E _]|[L|(before & Test & L)]].
{ discriminate E. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval _ _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval _ _)as[z|]in Test;try discriminate Test;destruct(_ <=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as <-.
apply lreach_deccall_inv in L;destruct L as[[_ ->]|(br & lr & rr & vr & zr & _ & _ & _ & _ & Last)].
- apply(Frame cur);[exact Eq|exact R].
- exfalso;eapply ncall_reach;[|exact Last|exact Here];vm_compute;reflexivity.
Qed.
End QcbL.

Module QcbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa3 QaAO QHX Qby Qas QiP Qdu QNQ Qb8 QY QT QU Qbl QZ QbT QQ QXY QqG Qbd QbK QaiJ Qhy QkL QaH Qam Qar QeM QaJ Qad QaX Qbe QaR QbW QYM.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
 
Theorem registered_block_query_set_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop)(pieces:word 64->N->Prop)(avoid:table_instance->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->avoid ix) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready t hp ix ->avoid ix) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(registered_block_query_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BaseCover M
(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Bin D Operand Dst Key Value Run)as(Tz & Protected).
pose proof(proj1 Tz)as FinalRuntime.
pose proof(block_set_keeps_warm_rows s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers /\reusable_instance_ready s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(block_query_at_row s hp tx br extended key owns peers item fresh Operand Dsize (fun b len H=>or_introl H) Tx FreshPeer)as(Fit & Query).
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(updated_row_bindings t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-Slot;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** destruct Regions as(B & T & C & K & S0).
assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet & Heat) & SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as(Shield & Clear);split.
- intros c k S;destruct(Shield c k S)as((p & size & Cover & L & R) & Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
- intros q N R;rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)),IndexName in N.
injection N as E.
assert(index=q)by(exact(reusable_address_unique t top top index q(fresh_instance_is_reusable t top index Ix)(fresh_instance_is_reusable t top q R)E)).
subst q;exact(Clear index IndexName IndexReady). }
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End QcbM.

Module QczL.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qa3 Qby QhU Qdu Qn6 Qb8 QY Qdf QZ QQ QbK Qhy QkL Qjd QHK Qbi QaQ Qam Qar Qad QaX Qbe QaR QbW.
Open Scope N_scope.

 
Theorem registered_scratch_pieces {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(pieces:word 64->N->Prop)(avoid:table_instance->Prop):
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->avoid ix) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->owns buf 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>(forall p k,pieces p k ->catalog_protected_region parts records zones p k) /\
forall ix,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready t hp ix ->avoid ix).
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & Shield & Clear) & IX) Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).

assert(WordFrame:forall b n a,segment_apart b n buf 64 ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)buf 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones buf 64)by exact Buf.
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones buf 64 C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia. }
assert(HeatT:catalog_warm_rows t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live (N.le_refl _) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- split;[exact(conj Packet HeatT)|split;[exact Shield|]].
intros q N R;rewrite G,Name in N;injection N as E.
assert(index=q)by(exact(reusable_address_unique t hp hp index q(fresh_instance_is_reusable t hp index Ix)(fresh_instance_is_reusable t hp q R)E)).
subst q;exact(Clear index Name Ready).
Qed.
End QczL.

Module Qcml.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qky QcA Qbsp Qa3 QcbM QHX Qby Qas Qdu QY QT Qah QQl QU Qbl Qve QQ Qhy Qhu Qam Qar Qj3 Qlf QaJ Qad.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

Import QczL Qbd QZ.
Theorem scan_cache_scratch {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
mapped s ->
marked_cache_packet s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n ws+40<=w2n bs ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
marked_cache_packet t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M ((kb & Prefix) & Loc & Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Far) & Last) Early Late Ws Gl Dom Byte Words.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(cache:=cache_ownership ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>instance_segments item p k /\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,instance_segments ix b len ->segment_apart b len p k).
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,pieces p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->avoid ix)).
{ split;[exact(combine_runtime_regions s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k (J & L);exact(proj1(Far p k J L)).
- intros ix N R p k (J & L);exact(proj2(Far p k J L)ix N R). }
assert(Buf:both buf 64).
{ left;left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(registered_scratch_pieces s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt & Rest).
split.
- exists kb;destruct Prefix as((h & Ptr & A & Lim & Low & C) & Clear & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap
(runtime_table_restriction t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
exists h;refine(conj _ (conj A(conj Lim(conj Low _)))).
+ unfold heap_ptr_at;now rewrite Gl.
+ refine(cache_regions_frame s t h h ws item C(N.le_refl _) ltac:(now rewrite Gl) Dom Byte _).
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
intros b len a [(-> & ->)|Seg] [StartA EndA];apply Words;[left;lia|].
specialize(Loc b len Seg);lia.
- split;[exact Loc|split;[exact(runtime_table_restriction t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h & ps & rs & zs & os & fs & ix & P & Cd0 & B & T & Gr & St & Sp & N & W & Lo & R & Ap & Sc & Sa & Fl & Bd & Reg &
(Heat0 & Shield & Clear) & End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End Qcml.

Module Qcmm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qky QcA Qbsp Qa3 QcbM QHX Qby Qas Qdu QY QT Qah QQl QU Qbl Qve QQ Qhy Qhu Qam Qar Qj3 Qlf QaJ Qad.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem scan_cache_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item tab aw key ret:
mapped s ->
marked_cache_packet s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
gas_cell s bs 72=Word tab ->gas_cell s tx 32=Word aw ->indexed_row_key s aw key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
marked_cache_packet t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M ((kb & Prefix) & Loc & Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Far) & Last) D S I Tk K V Run.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(cache:=cache_ownership ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>instance_segments item p k /\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,instance_segments ix b len ->segment_apart b len p k).
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,pieces p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->avoid ix)).
{ split;[exact(combine_runtime_regions s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k (J & L);exact(proj1(Far p k J L)).
- intros ix N R p k (J & L);exact(proj2(Far p k J L)ix N R). }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Q:block_set_query s tx account_index_table both key).
{ right;exists (Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt & Rest) & Keep).
split.
- exists kb;destruct Prefix as((h & Ptr & A & Lim & Low & C) & Clear & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap
(runtime_table_restriction t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
destruct(setter_layout_globals s t h ret M Ptr A Lim Run)as(_ & top & Pt & _ & Grow & Cap).
pose proof Rt as(h0 & _ & _ & _ & P & Al & _).
assert(h0=top)by(unfold heap_ptr_at in P,Pt;rewrite Pt in P;now injection P);subst h0.
exists top;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_regions_frame s t h top ws item C Grow _ Dom Byte _).
+ exact(run_keeps_key _ _(proj1 decoder_keeps_ws)(setter,s)(proj1 M)eq_refl _ _ Run).
+ intros b len a Reg WordAt;exact(Keep b len a(or_intror(or_intror Reg))WordAt).
- split;[exact Loc|split;[exact(runtime_table_restriction t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h & ps & rs & zs & os & fs & ix & P & Cd0 & B & T & Gr & St & Sp & N & W & Lo & R & Ap & Sc & Sa & Fl & Bd & Reg &
(Heat0 & Shield & Clear) & End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End Qcmm.

Module QaBj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa14 Q8E Qby Qas Qds Qdu Qdf Qbl QbK Qhy Qhu QkL Qbi Qam Qar Qh5 Qab7 Qad QbW.
Open Scope N_scope.
Import alignment.

Definition reserved_pieces (msg:word 64) st item p k:=
instance_segments st p k \/ (instance_segments item p k /\w2n msg+176<=w2n p).
Definition scan_reservation {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) st item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=reserved_pieces msg st item in
let both:=fun b len=>owns b len \/Y b len in
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) /\table_bytes st=60 /\
(forall h,heap_ptr_at s h ->instance_ready s h st) /\
cache_locations pl bs msg item /\apart_from(instance_segments st)item /\
(forall p k,Y p k ->w2n arr+128<=w2n p /\segment_apart tx 72 p k /\segment_apart msg 176 p k /\segment_apart buf 64 p k) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,Y p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->apart_from Y ix).

Theorem reserved_scan_cover {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>storage_index_live s h buf X /\apart_from X item /\apart_from(instance_segments st)item).
Proof.
intros L PL B O A K F0 H (Named & Size & Live & Loc & Gap & Order & Runtime & hp & parts & records & zones & old & fresh & index &
Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Shield & Clear) & Last).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=reserved_pieces msg st item).
pose proof(runtime_table_restriction s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top & os & fs & ws & P & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
assert(top=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst top.
set(X:=scan_read_regions s h bs tx msg pl bo owns dir parts records zones ix).
assert(Disjoint:forall b len p k,X b len ->Y p k ->segment_apart b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low & Tx0 & Msg & Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart in *;lia.
- destruct(Shield p k J)as(Cov & Rec & Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_pieces_apart s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold segment_apart in *;lia.
- pose proof(Clear ix N R p k b len J I);unfold segment_apart in *;lia.
- assert(oo=os)by(apply(reusable_bound_rows_agree s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(reusable_bound_rows_agree s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(reusable_bound_rows_agree s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold segment_apart in *;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k [C|(-> & ->)] Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP & EndP)|High].
+ assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(reusable_address_unique s h h index ix(fresh_instance_is_reusable s h index Ready)(fresh_instance_is_reusable s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart;lia.
* pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_read_piece_floor s h dir parts records zones floor Cat Floor b len D);right;lia.
* pose proof(ready_segments_above s h index R b len I);right;lia.
* pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq & _ & Wq & Rq).
pose proof(reusable_table_contents_segments s h _ _ _ _ Rq Bq Wq b len S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+ exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
End QaBj.

Module QbfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QaBj QczL Qa3 QcbM QHX Qas QY QT Qah QU Qbl QZ Qve QQ Qbd Qam Qar Qj3 Qasm QaJ Qad QaX.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

Theorem scan_reservation_scratch {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
mapped s ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros M (Named & Size & Live & Loc & Gap & Order & Both) Early Late Gl Dom Byte Words.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(pieces:=reserved_pieces msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=apart_from pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(registered_scratch_pieces s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt & Rest).
refine(conj _ (conj Size(conj _ (conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold heap_ptr_at in H;rewrite Gl in H.
destruct(Live h H)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes st)_ R(N.le_refl _) W eq_refl Dom Byte _).
intros b len a J [L U];apply Words;destruct(Order b len(or_introl J))as(_ & _ & _ & Of);unfold segment_apart in Of;lia.
Qed.

 
Definition scan_words {F}(s t:state 64 F)(bs msg:word 64)item:=
memaddrs t=memaddrs s /\be t=be s /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall b len a,instance_segments item b len ->w2n msg+176<=w2n b ->
contained_word b len a ->memory t a=memory s a) /\
forall h top,heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top.

Lemma scan_words_trans {F}(s t u:state 64 F)bs msg item:
(exists h,heap_ptr_at t h) ->scan_words s t bs msg item ->scan_words t u bs msg item ->
scan_words s u bs msg item.
Proof.
intros (h & Ptr)(D & B & L & A & G)(D' & B' & L' & A' & G').
split;[now rewrite D'|split;[now rewrite B'|split;[|split]]].
- intros a I J;rewrite(L' a I J);exact(L a I J).
- intros b len a I J C;rewrite(A' b len a I J C);exact(A b len a I J C).
- intros x y P Q;exact(N.le_trans _ _ _ (G x h P Ptr)(G' h y Ptr Q)).
Qed.

Lemma scan_words_scratch {F}(s t:state 64 F)(bs msg buf:word 64)item:
w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_words s t bs msg item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _ (conj _ _)))).
- intros;apply Keep;lia.
- intros b len a _ L C;apply Keep;unfold contained_word in C;lia.
- intros h top P Q;unfold heap_ptr_at in *;rewrite G,P in Q;now injection Q as <-.
Qed.

Theorem scan_reservation_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret:
mapped s ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
gas_cell s bs 72=Word tab ->gas_cell s tx 32=Word aw ->indexed_row_key s aw key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item /\
scan_words s t bs msg item.
Proof.
intros M (Named & Size & Live & Loc & Gap & Order & Both) D S I Tk K V Run.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(pieces:=reserved_pieces msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=apart_from pieces).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Q:block_set_query s tx account_index_table both key).
{ right;exists (Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt & Rest) & Keep).
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _ (conj _ _)))).
- intros a L U;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;left;do 5 right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(or_intror(conj J H)))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0 & _ & _ & _ & Ptr & A & Lim & _).
assert(h0=h)by(unfold heap_ptr_at in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(setter_layout_globals s t h ret M P A Lim Run)as(_ & u & Pu & _ & Grow & _).
unfold heap_ptr_at in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as <-. }
refine(conj _ (conj Size(conj _ (conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h & _ & _ & _ & Ptr & A & Lim & _).
destruct(setter_layout_globals s t h ret M Ptr A Lim Run)as(_ & h0 & P & _ & Grow & Cap).
assert(h0=top)by(unfold heap_ptr_at in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(table_contents_frame s t h top _ _ _ (table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(or_introl J))WordAt).
Qed.
End QbfR.

Module QczM.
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
Import QbWt Qrm QT Qdb Qay QuG Qb5 QbX Qlb QMd QFW Qh8 QJ Qac QN Qa9.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Local Abbreviation getter:=(function_body guestFn_get_pre_tx_storage).

Definition allocation_head(p:prog 64):=
match p with
|DecCall k _ f [panLang.Const w] _=>bool_decide(k=strlit "rec" /\f=strlit "alloc" /\w=n2w 32)
|_=>false end.
Definition scan_helpers:=Eval vm_compute in grow_preparation 20(source_callees index_body).
Definition scan_allowed:=member_name scan_helpers.
Example scan_allocation_checks:
forallb(excluded_entry allocation_head scan_allowed)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)scan_allowed)(functions guestAst)=true /\
excludes_site(fun _=>false)scan_allowed index_body=true /\
forallb(fun p=>negb(immediate_mark allocation_head p)||is_call_to(strlit "get_pre_tx_storage")p)(subs index_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma lexical_parent {F} root(s:state 64 F) q y mark:
lreach root s q y ->mark q=true ->mark root=false ->
exists site x,lreach root s site x /\lchild site x q y /\immediate_mark mark site=true.
Proof.
intros L A B;inversion L as[|p x q0 y0 At Edge];subst;[congruence|].
exists p,x;split;[exact At|split;[exact Edge|]].
destruct Edge;cbn[immediate_mark];try exact A;try solve[rewrite A;reflexivity|rewrite A;apply orb_true_r].
destruct(negb _)in A;rewrite A;[reflexivity|apply orb_true_r].
Qed.

Import Qaf QU Qdv QRI.
Import extra.
Local Opaque guestAst guest_table evaluate.
Theorem scan_allocation_origin {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->reached index_body s (index_record_alloc true)y ->
exists x g z v,lreach index_body s (builder_read_bind true)x /\
reached index_body s getter g /\state_frame g=state_frame x /\
evaluate(getter,g)=(Some(panSem.Return v),z) /\state_frame y=state_frame z /\has_word g(strlit "addr")addr.
Proof.
intros C Key At.
destruct scan_allocation_checks as(Closed & All & Root & Sites).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Closed All Root C At eq_refl)as L.
destruct(lexical_parent _ _ _ _ allocation_head L eq_refl eq_refl)as(p & x & Px & Step & Parent).
pose proof(Qdb.lreach_sub _ _ _ _ Px)as I.
pose proof(proj1(forallb_forall _ _) Sites p I)as Check.
cbv beta in Check;rewrite Parent in Check.
pose proof(proj1(forallb_forall _ _)scan_getter_sites p I)as Site.
change(is_call_to(strlit "get_pre_tx_storage")p=true)in Check.
cbv beta in Site;rewrite Check in Site;cbn[negb orb]in Site;apply bool_decide_spec in Site;subst p.
unfold builder_read_bind in Step;cbn[builder_read_name]in Step.
inversion Step as[| | | | | | |k sh f args q s0 bd ls rt val u En Run];subst.
assert(D:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ C Px) En D)as ->.
exists x,(set_locals ls(dec_clock x)),u,val;split;[exact Px|split].
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Px)|eapply bound_run;exact En]. }
refine(conj eq_refl(conj Run(conj eq_refl _))).
pose proof(lreach_code _ _ _ _ C Px)as Cx.
assert(A:has_word x(strlit "addr")addr).
{ unfold has_word;rewrite(lreach_lkeep (strlit "addr") index_body s (builder_read_bind true) x ltac:(vm_compute;reflexivity) Px);exact Key. }
destruct En as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cx,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem scan_allocation_cases {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->reached index_body s (index_record_alloc true)y ->
exists x,lreach index_body s (builder_read_bind true)x /\
(state_frame y=state_frame x \/
exists en fin before last rv v,
state_frame en=state_frame x /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\reached index_body s after_storage_mark before /\
evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame y=state_frame last).
Proof.
intros C Key At.
destruct(scan_allocation_origin s y addr C Key At)as(x & g & z & v & L & Hit & E & Run & Exit & Arg).
exists x;split;[exact L|].
destruct(storage_lookup_frame_reached_read _ s g z addr v Hit (path_code _ _ C _ _ Hit) Arg Run)
as[Frame|(en & fin & before & last & rv & _ & Entry & K & Mark & Back & _ & Site & Suf & End)].
- left;exact(eq_trans Exit(eq_trans Frame E)).
- right;exists en,fin,before,last,rv,v.
exact(conj(eq_trans Entry E)(conj K(conj Mark(conj Back(conj Site(conj Suf(eq_trans Exit End))))))).
Qed.
End QczM.

Module QbmN.
Import Qad.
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
Import Qaw QcA QbWt Qas QT Qah QU Qbl Qaiu QQ QFW Qab QRI QJ Qac QMS QdI Qam Qa9 Qlf QbVU Qdn.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import QcbK QcbL QUD Qd4 Qbd QZ ProtectedGlobal QaJM.

Import Qcml Qcmm Qbsp QjZ Qbe Qa3 QY Qar.
Import QbfR QaBj QczM Qrm Qhu QaQ.
Theorem reserved_scan_path {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reserve:=fun u=>scan_reservation u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u /\scan_words s u bs msg item in
mapped s ->has_word s(strlit "addr")addr ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Reserve s ->
reached index_body s (index_record_alloc true)y ->
Cache y \/ exists before last v,reached index_body s after_storage_mark before /\Cache before /\
evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame y=state_frame last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,heap_ptr_at u h).
{ intros u (_ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & _ & _ & _ & H & _);eauto. }
assert(High:w2n buf+64<=w2n msg).
{ destruct R0 as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
assert(C:Cache s).
{ split;[exact R0|exact(scan_words_scratch s s bs msg buf item ltac:(lia) High eq_refl eq_refl eq_refl (fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma (Ra & Wa) G D B W;split.
- exact(scan_reservation_scratch a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Ma Ra Before After G D B W).
- exact(scan_words_trans s a b bs msg item (Ptr a Ra)Wa(scan_words_scratch a b bs msg buf item ltac:(lia) High G D B W)). }
assert(Frame:forall a b,mapped a ->state_frame b=state_frame a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca (f_equal (@globals 64 F) E)(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(scan_allocation_cases s y addr(proj1 M)Key At)as(x & L & Cases).
assert(Base:forall u,Cache u ->runtime_tables_owning u bs tx msg fence first owns).
{ intros u ((_ & _ & _ & _ & _ & _ & R & _) & _).
exact(runtime_table_restriction u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u /\indexed_transaction_address u tx addr /\Cache u).
assert(Px:P x).
{ refine(scan_key_prefix s x buf P M KB _ _ (conj M(conj Ix C)) L).
- intros a b E (Ma & Ia & Ca).
refine(conj _ (conj(indexed_transaction_address_frame a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(state_frame b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev (_ & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (Base a Ca) Buf After Ia D Words)as Ib.
refine(conj Loc(conj(mapped_preserved _ _ _ _ Ev Ma)(conj Ib
(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx & I & Cached).
destruct Cases as[E|(en & fin & before & last & rv & v & Entry & Addr & Run & Exit & At0 & Ev & E)].
{ left;exact(Frame x y Mx E Cached). }
right;exists before,last,v;refine(conj At0(conj _ (conj Ev E))).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin before (mapped_preserved _ _ _ _ Run Me) Exit).
pose proof(Base en Ce)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark en fin bs (table_address q) rv (proj1 Me) Bs Slot Run)as(u & z & ret & key & Eu & Ez & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Eu;exact Me).
apply(Frame z fin (mapped_preserved _ _ _ _ Body Mu) Ez).
destruct(indexed_transaction_address_frame x u tx addr(eq_trans Eu Entry)I)as(aw & Cell & Index).
assert(D:gas_cell u bs 72=Word(table_address q))by(change(gas_cell(state_frame u)bs 72=Word(table_address q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru & Wu).
destruct(scan_reservation_set u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (table_address q) aw addr ret
Mu Ru D Cell Index T K V Body)as(Rz & Wz).
exact(conj Rz(scan_words_trans s u z bs msg item (Ptr u Ru)Wu Wz)).
Qed.
End QbmN.

Module QbhV.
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
Import Qaw Qby Qas QT Qbl QQ QbK QBJ QxQ Qall Qam Qar Qh5 Qad QaX QbW Qae.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).

Import alignment.

Definition allocation_ready {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64)(wanted:word 64->Prop)(X:word 64->N->Prop):=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live s hp buf X /\covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a).

Theorem allocation_ready_transfer {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
allocation_ready s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
(forall st,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b n a,instance_segments st b n ->contained_word b n a ->memory t a=memory s a) ->
allocation_ready t top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns M H P Al Span (Bounds & Gap & (st & Named & Size & Live & Sep) & Cover & Dc & Ic & Wc) G Dom Byte Keep StKeep.
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & R) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ R(proj1 Span) W eq_refl Dom Byte Kept). }
split;[intros b k B;pose proof(Bounds b k B);lia|split;[exact Gap|split]].
- exists st;split;[rewrite G by(cbn;tauto);exact Named|exact(conj Size(conj(Move st Live(StKeep st Named Live))Sep))].
- split;[|split].
+ refine(lookup_coverage_return s t bs tx msg fence first hp top owns X (proj1 Dc) H (proj1 Span) Dom Byte Cover _).
intros os fs ws B T W Gr a Cell;destruct(Cover hp os fs ws H B T W Gr a Cell)as(b & k & J & WordAt);exact(Keep b k a J WordAt).
+ exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dc H P Al Span Cover Ic
(fun k I=>G k ltac:(cbn in I|-*;tauto))Dom Byte Keep).
+ split;[|exact Wc].
destruct Dc as(_ & h & ps & rs & zs & os & fs & ix & Ptr & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros q N R;rewrite G,Name in N by(cbn;tauto);injection N as E.
pose proof(Move ix Ready(fun b k a J=>Keep b k a(Ic ix Name Ready b k J)))as Rt.
assert(ix=q)by(exact(reusable_address_unique t top top ix q(fresh_instance_is_reusable t top ix Rt)(fresh_instance_is_reusable t top q R)E)).
subst q;exact(Ic ix Name Ready).
Qed.
End QbhV.

Module Qbch.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QbhV Qby Qrm Qas QcB QT Qah Qav Qbl Qap Qak Qe8 QQ Qcb Qab Qai QRI Qan QJ Qac Qcg Qaa Qam Qar QG QamL QaKx QaeF Qad Qae.
Open Scope N_scope.

Local Abbreviation alloc_body:=(index_record_alloc true).
Import panLang.

Definition scan_and_index {F}(s:state 64 F)hp (X:word 64->N->Prop)b len:=
X b len \/exists st,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) /\
instance_ready s hp st /\instance_segments st b len.

Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute; reflexivity. Qed.
Theorem allocation_ready_suffix input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
allocation_ready s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall b n,scan_and_index s hp X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
storage_cache_sites s (scan_and_index s hp X) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall y top,state_frame y=state_frame t ->heap_ptr_at y top ->
allocation_ready y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,scan_and_index s hp X b n ->contained_word b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B & Size & End & Sponge & Nibbles);pose proof W as(L & E).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (scan_and_index s hp X) Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(heap_ptr_at(state_frame y)endp)in Heap;rewrite Exit in Heap;change(heap_ptr_at t endp)in Heap.
unfold heap_ptr_at in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(allocation_ready_transfer s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal (@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal (@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End Qbch.

Module QbWu.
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
Import Qaw QcA QbWt Qas QT Qah QU Qbl Qaiu QQ QFW Qab QRI QJ Qac QMS QdI Qam Qa9 Qlf QbVU Qdn.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import QcbK QcbL QUD Qd4 Qbd QZ ProtectedGlobal QaJM.

Import Qcml Qcmm Qbsp QjZ Qbe Qa3 QY Qar.
Theorem relocated_scan_path {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Cache:=fun u=>marked_cache_packet u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item in
mapped s ->has_word s(strlit "addr")addr ->w2n ws+40<=w2n bs ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Cache s ->
reached index_body s after_storage_mark y ->Cache y.
Proof.
intros owns Cache M Key Low KB Before After Ix C At.
assert(Frame:forall a b,mapped a ->state_frame b=state_frame a ->Cache a ->Cache b).
{ intros a b Ma E Ca.
exact(scan_cache_scratch a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item
Ma Ca Before After Low (f_equal (@globals 64 F) E)(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(scan_mark_origin s y addr(proj1 M)Key At)as(x & en & fin & rv & L & Entry & Addr & Run & Exit).
pose(P:=fun u=>mapped u /\indexed_transaction_address u tx addr /\Cache u).
assert(Px:P x).
{ refine(scan_key_prefix s x buf P M KB _ _ (conj M(conj Ix C)) L).
- intros a b E (Ma & Ia & Ca).
refine(conj _ (conj(indexed_transaction_address_frame a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(state_frame b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev (_ & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (proj1(proj2(proj2 Ca))) Buf After Ia D Words)as Ib.
refine(conj Loc(conj(mapped_preserved _ _ _ _ Ev Ma)(conj Ib
(scan_cache_scratch a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx & I & Cached).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y (mapped_preserved _ _ _ _ Run Me) Exit).
pose proof(proj1(proj2(proj2 Ce)))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark en fin bs (table_address q) rv (proj1 Me) Bs Slot Run)as(u & z & ret & key & Eu & Ez & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Eu;exact Me).
apply(Frame z fin (mapped_preserved _ _ _ _ Body Mu) Ez).
destruct(indexed_transaction_address_frame x u tx addr(eq_trans Eu Entry)I)as(aw & Cell & Index).
assert(D:gas_cell u bs 72=Word(table_address q))by(change(gas_cell(state_frame u)bs 72=Word(table_address q));rewrite Eu;exact(proj2 Slot)).
exact(scan_cache_set u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item (table_address q) aw addr ret
Mu (Frame en u Me Eu Ce) D Cell Index T K V Body).
Qed.
End QbWu.

Module QbWv.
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
Import Qaw QcA QbWt Qas QT Qah QU Qbl Qaiu QQ QFW Qab QRI QJ Qac QMS QdI Qam Qa9 Qlf QbVU Qdn.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import QcbK QcbL QUD Qd4 Qbd QZ ProtectedGlobal QaJM.
Theorem initial_scan_path {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->has_word s(strlit "addr")addr ->sourceBase<=w2n ws ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Tables s ->indexed_transaction_address s tx addr ->witness_storage_cache s bs ws item ->
reached index_body s after_storage_mark y ->
witness_storage_cache y bs ws item /\Tables y.
Proof.
intros owns Tables M Key Low KB Before After Ts Ix C.
apply(initial_scan_mark s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item M Key Low).
intros x L.
pose(P:=fun u=>Tables u /\indexed_transaction_address u tx addr /\witness_storage_cache u bs ws item).
refine(scan_key_prefix s x buf P M KB _ _ (conj Ts(conj Ix C)) L).
- intros a b E (Ta & Ia & Ca).
refine(conj(registered_scan_tables_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Ta)(conj(indexed_transaction_address_frame a b tx addr E Ia)_)).
change(witness_storage_cache(state_frame b)bs ws item);rewrite E;exact Ca.
- intros p a b Piece Ma K Ev (Ta & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Before After Ta Ev)as(Tb & _ & _).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (proj1 Ta) Buf After Ia D Words)as Ib.
refine(conj Loc(conj Tb(conj Ib(cache_regions_frame a b bs bs ws item Ca(N.le_refl _) _ D B _)))).
+ refine(ProtectedGlobal.globals_check_sound (strlit "ws") _ (routine_keeps_global_sound _ 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+ intros c len z Seg W;apply Words;destruct(cache_regions_fit a bs ws item Low Ca c len Seg)as(_ & _ & End).
unfold contained_word in W;left;lia.
Qed.
End QbWv.

Module QczN.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw Qa14 Qby Qas Qdf Qbl Qa2 Qhy QaH Qam Qar Qh5 Qtf Qab7 Qyl Qad QyJ.
Open Scope N_scope.

Import panLang.

 
Definition storage_warm_regions {F}(s:state 64 F)msg (hp:word 64) ix:=
(forall p k,instance_segments ix p k ->segment_apart msg 176 p k) /\
forall ws q,List.Forall2(represents_block_row s msg)message_access_rows ws ->
List.In q ws ->reusable_instance_ready s hp q ->apart_from(instance_segments q)ix.
End QczN.

Module QbfS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qky QczN QbHC Qbzn QaBj Q8E Qby Qas QQl Qbl Qtn Qhy Qhu QON QaQ Qam Qar Qtf Qab7 Qad QaX.
Open Scope N_scope.
Import alignment.

Definition warm_index_gap {F}(s:state 64 F)msg:=
forall h st,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s h st ->storage_warm_regions s msg h st.

Theorem scan_reservation_seed {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
w2n bs<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
storage_index_protected s bs tx buf arr ->warm_index_gap s msg ->
scan_cache_start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
exists st,scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns A B T (Base & _ & (Pair & _) & _) Prot Warm Route.
set(High:=fun p k=>instance_segments item p k /\w2n msg+176<=w2n p).
assert(Pack:cache_locations pl bs msg item /\
runtime_tables_owning s bs tx msg fence first High /\
(forall h st,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s h st ->w2n arr+128<=w2n(table_address st) ->apart_from(instance_segments st)item) /\
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->apart_from High ix) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered s bs dir packet X item)).
{ destruct Route as[(Low & _ & _ & _ & Start & Ready)|( (kb & Prefix) & Loc & Live & Index & Reg)].
- destruct Base as(Runtime & h & ps & rs & zs & os & fs & ix & P & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & Extra) & Last).
assert(Loc:forall p k,instance_segments item p k ->w2n pl+64<=w2n p /\w2n p+k<=w2n bs).
{ intros p k Seg;pose proof(ready_segments_above s bs item Ready p k Seg).
destruct Ready as(Base & _ & Str & C);pose proof(table_contents_segments s bs _ _ _ _ C Base Str p k Seg);lia. }
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _).
split;[intros p k J;left;exact(Loc p k J)|split].
+ refine(runtime_table_restriction s bs tx msg fence first owns High _ Runtime).
intros p k (J & L);pose proof(Loc p k J);lia.
+ split;[|split].
* intros hp st H N S LowSt b len p k I J;pose proof(Loc p k J);pose proof(ready_segments_above s hp st S b len I);right;lia.
* intros hp q H N S p k b len (J & L);pose proof(Loc p k J);lia.
* split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Extra|]]|exact Last].
intros p k J;left;exact(proj2(Loc p k J)).
- split;[exact Loc|split;[|split;[|split;[|exact Reg]]]].
+ refine(runtime_table_restriction s bs tx msg fence first _ High _
(cache_owns s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)).
intros p k (J & _);right;right;exact J.
+ intros h st H N S _ b len p k I;apply(Live b len p k);right;exists h,st;auto.
+ intros h ix H N R p k b len (J & L) I;pose proof(Index h ix H N R p k J L b len I);unfold segment_apart in *;lia. }
destruct Pack as(Loc & Cache & Gap & Index & Runtime & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & (_ & st & Named & Size & Live & Cover) & Far) & Last).
destruct(Prot h os fs st H Bl Tr (fun q I=>proj1(proj1 G q I)) Named Live)as(Low & Away & Buf).
destruct(Warm h st H Named Live)as(Msg & Rows).
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _).
exists st;refine(conj Named(conj Size(conj _ (conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact Live.
- intros p k [J|(_ & L)];[|unfold segment_apart;lia].
pose proof(ready_segments_above s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+ assert(Ext:runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/instance_segments st b n)).
{ refine(runtime_tables_extend s bs tx msg fence first owns(instance_segments st)Runtime _ _).
* intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst hp.
apply apart_instances;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx (fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L)))) Named Live)as(_ & Peers & _).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
* intros b len I;destruct Live as(BaseSt & _ & Str & C);pose proof(table_contents_segments s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia]]. }
refine(runtime_table_restriction s bs tx msg fence first _ _ _ (combine_runtime_regions s bs tx msg fence first _ High Ext Cache)).
intros b len [I|[I|I]];[left;now left|left;now right|now right].
+ exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
* intros p k [J|(J & L)];[exact(Cover p k J)|destruct(Far p k J)as[U|(_ & C)];[lia|exact C]].
* intros q N S p k b len [J|J] I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold segment_apart in *;lia.
Qed.
End QbfS.

Module QbhW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJg Qb1 QT Qah Qay Qak Qbb QQ Qab Qai Qdd QJ Qde Qaa Qar QG Qlf.
Open Scope N_scope.

Local Example world_keys:
keeps_key(strlit "ws")outside_state_init beacon_call_site=true /\
keeps_key(strlit "bs")after_init_name beacon_call_site=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem system_scan_world input ctxt s0 k sys lower p en bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p en ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
w2n ws+40<=w2n bs /\witness_cache_after_workspaces start ws.
Proof.
intros D start Sys At Cut U P B W.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)
as(b & h & w & base & bo & item & Root & To & _ & _ & Bs & Older & Work & (Ws & _ & _ & Low & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
pose proof(reached_trans _ _ _ _ _ _ To At)as Path.
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ Code (proj1 world_keys) Path)),Ws in W.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Code (proj2 world_keys) Path)),Bs in B.
injection W as <-;injection B as <-.
split;[|exact Work].
specialize(Older (table_address item) 88 (or_introl(conj eq_refl eq_refl)));lia.
Qed.
End QbhW.

Module Qdmk.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QJM Qaw Qa3 QY Qa2 Q4V Qar Qh5 Qa3g QaR.
Open Scope N_scope.
Lemma warm_peer_header {F}(s t:state 64 F)bs tx msg os fs ws q:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows ws ->
List.NoDup(map table_address((os++fs)++ws)) ->
owns_kept(storage_scan_peer s bs tx msg)s t ->
List.In q ws ->unchanged_index_header s t(table_address q).
Proof.
intros Bl Tr Wa ND Peer I a C.
apply(Peer (table_address q)88 a);[|exact C].
left;right;right;right;exists q;split;[reflexivity|split;[reflexivity|split]].
- destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(r & At & ((_ & Slot) & _)).
change(gas_cell s bs 72=Word(table_address r))in Slot.
rewrite Slot;intro E;injection E as E.
rewrite map_app in ND;apply(NoDup_app_disj (map table_address(os++fs))(map table_address ws) ND (table_address r)).
+ apply in_map;apply in_or_app;left;eapply List.nth_error_In;exact At.
+ rewrite E;apply in_map;exact I.
- left;exists os,fs,ws;split;[exact Bl|split;[exact Tr|split;[exact Wa|apply in_or_app;now right]]].
Qed.
End Qdmk.

Module QCP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaw Qby QdC QY QaAN Qa2 QbK QbE QdI QHK QNf Qbi QaH Q4V QaQ QHE Qam Qar QaUF Qtf Qbpq Qa3g QaJ Qad QbW QBR.
Open Scope N_scope.
Definition protected_warm_headers {F}(s:state 64 F)msg ix:=
(forall p k,instance_segments ix p k ->segment_apart msg 176 p k) /\
forall ws q,List.Forall2(represents_block_row s msg)message_access_rows ws ->List.In q ws ->
forall p k,instance_segments ix p k ->segment_apart(table_address q)88 p k.

Lemma protected_scan_peers {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first hp ix owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
88<=w2n bs ->storage_index_protected s bs tx buf arr ->scan_index_separation s bs ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->protected_warm_headers s msg ix ->
apart_from(with_builder_buffer(storage_scan_peer s bs tx msg)buf)ix.
Proof.
intros (Runtime & h & parts & records & zones & old & fresh & ac & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest)
Low Prot (Pair & _) Hp Named Live (Msg & Warm).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime Hp)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
assert(Rd:forall q,List.In q(os++fs) ->reusable_instance_ready s hp q).
{ intros q I;exact(proj1(proj1 Gr q (in_or_app _ _ _ (or_introl I)))). }
destruct(Prot hp os fs ix Hp Bl Tr Rd Named Live)as(_ & Away & Buf).
intros b len p k [Peer|Buffer] Seg;[|exact(Buf b len p k Buffer Seg)].
destruct Peer as[Row|(h & q & R & Slot & Piece)].
- destruct(storage_peer_region_cases s bs tx msg os fs ws ac b len Bl Tr Wa Name Row)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & -> & -> & _)]]]].
+ pose proof(Away (n2w 88)(w2n bs+80-88)p k(or_introl(conj eq_refl eq_refl))Seg)as E.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in E;lia.
+ exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
+ exact(Msg p k Seg).
+ exact(Pair hp ac ix Hp Name Named Ready Live _ _ p k(or_introl(conj eq_refl eq_refl))Seg).
+ apply in_app_or in I as[I|I];[apply Away;[right;right;exists q;split;[exact I|left;auto]|exact Seg]|exact(Warm ws q Wa I p k Seg)].
- destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & _)).
change(gas_cell s tx 32=Word(table_address src))in Tx.
assert(I:List.In src(os++fs))by(apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(reusable_address_unique s h hp q src R(Rd src I));congruence);subst q.
apply Away;[right;right;exists src;auto|exact Seg].
Qed.

Import Qh5 Qdmk QczN.
Definition scan_headers {F}(s:state 64 F)msg:=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->protected_warm_headers s msg ix /\storage_warm_regions s msg hp ix.




Lemma scan_headers_moved {F}(s t:state 64 F)bs tx msg fence first owns buf:
runtime_tables_owning s bs tx msg fence first owns ->scan_headers s msg ->storage_index_moved s t buf ->
owns_kept(storage_scan_peer s bs tx msg)s t ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
scan_headers t msg.
Proof.
intros (h & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Wa & Gr & ND & _)
Prev (_ & Move) Peer Words hp ix Hp Named Live.
destruct(Move hp ix Hp Named Live)as(h0 & old & Ptr & Name & R & Addr & Shift & _).
assert(h0=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
destruct(Prev h old H Name R)as((M & W) & _ & Whole).
split;split.
- intros b n Seg;destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I b n Seg.
destruct(bound_row_address_origin s t msg _ _ _ Wa Bind Words q I)as(v & InV & E);rewrite E.
destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(W ws v Wa InV b n Was)|left].
destruct(proj1(proj1 Gr v(in_or_app _ _ _ (or_intror InV))))as(L & K & Wide & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep L Wide (table_address v)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & End);lia.
- intros b n Seg;destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I Q p k b n J Seg.
destruct(bound_row_address_origin s t msg _ _ _ Wa Bind Words q I)as(v & InV & E).
pose proof(proj1(proj1 Gr v(in_or_app _ _ _ (or_intror InV))))as V.
assert(q=v)by(exact(unchanged_row_header_identity s t h hp v q V Q E
(warm_peer_header s t bs tx msg os fs ws v Bl Tr Wa ND Peer InV))).
subst q.
destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(Whole ws v Wa InV V p k b n J Was)|left].
destruct V as(L & K & Wide & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep L Wide p k J)as(_ & _ & End);lia.
Qed.
End QCP.

Module QaPV.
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
Import Qcw Qaw QCP Qby Qrm Qas Qid QT Qah Qdf Qbl Qap Qape Qtn Qbb Qal7 Qcb Qqg QRI QJ Qde QdI Qhy Q1R QxQ QN Qam Qar QG QajD Qh5 Qtf Qab7 QaeF Qad Qb0 Qdn.
Import QBJ QbdY.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Definition beacon_scan_inputs {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop)(X:word 64->N->Prop) sources:Prop:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
scan_headers en msg /\
forall hp r,heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
exists ws item,
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall before mid q,reached index_body en after_storage_mark before ->retained_read_row before mid bo bo bs q ->
table_address q=table_address r ->storage_cache_sites before(retained_read_regions bs q)) /\
sourceBase<=w2n ws /\
witness_storage_cache en hp ws item /\
(w2n ws+40<=w2n bs /\scan_cache_separated en hp bs tx arr buf msg dir packet X (scan_live_regions en sources) r item) /\
witness_cache_after_workspaces start ws.

Theorem beacon_scan_sites {F}(start mid en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
code start=guest_table ->reached QG.entry_call start storage_outer_tail mid ->
reached storage_outer_tail mid index_body en ->88<=w2n bs ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
storage_index_protected en bs tx buf arr ->
beacon_scan_inputs start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources ->
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions en sources).
Proof.
intros owns Code Root Hit Low (Reg & Cov & Sep & Floor) Prot (Warm & Inputs) hp r ix H Ret Name Size Live.
destruct(storage_index_caller start mid en Code Root Hit)as(caller & addr & slot & _ & _ & _ & A & S & _).
destruct(Inputs hp r H Ret)as(ws & item & Suffix & Alloc & Sites & WsLow & WC & (Before & Safe) & Work).
exists addr,slot,ws,item.
refine(conj A(conj S(conj Suffix(conj Alloc(conj Sites(conj WsLow(conj WC(conj (conj Before Safe)(conj _ (conj Work _)))))))))).
- intros b len p w Seg Piece.
pose proof(ready_segments_above en hp ix Live b len Seg).
pose proof(Floor hp ix H Name Live).
destruct Safe as[Bound|(_ & _ & _ & Cover & _)].
+ right;specialize(Bound p w Piece);lia.
+ exact(Cover b len ltac:(lia)(or_introl(or_intror(ex_intro _ hp(ex_intro _ ix(conj H(conj Name(conj Live Seg)))))))p w Piece).
- exact(protected_scan_peers en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp ix owns
(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg) Low Prot Sep H Name Live(proj1(Warm hp ix H Name Live))).
Qed.
End QaPV.

Module QbLV.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qaw Qa3 Qby Qas Qds Qdu QT Qdf Qbl QZ Qa2 Qbd QbK QBJ Qhy QxQ Qbi QaH Qam Qar Qab7 Qfm Qad QaX QaR QbW.
Open Scope N_scope.

Import panLang.
Import Qa14 Qh5 QdC.

 
Definition scan_prefix (pl:word 64) (lo:N) (p:word 64) (len:N):=
lo<=w2n p /\len=24 /\w2n p+24<=w2n pl+64.

Lemma scan_prefix_apart pl lo r (X:word 64->N->Prop):
(forall p k,instance_segments r p k ->w2n pl+64<=w2n p) ->
apart_from X r ->apart_from (fun p k=>X p k \/scan_prefix pl lo p k)r.
Proof.
intros Hi Old p k b n [H|H] B;[exact(Old p k b n H B)|].
left;unfold scan_prefix in H;pose proof(Hi b n B);lia.
Qed.
Local Lemma extend_reads {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Lemma scan_prefix_frame {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) P (lo:N) (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s hp ->
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->
88<=lo ->lo<=w2n pl ->w2n bs<=w2n hp ->
(forall a,wanted a ->system_early_catalog_cells pl bo a \/scan_prefix pl lo a 24) ->
(forall Y,P Y ->P (fun p k=>Y p k \/scan_prefix pl lo p k)) ->
exists X,P X /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\lo<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a).
Proof.
intros owns L A B O K T F0 Hp PropY Base Low Top Widen Extend.
destruct(scan_region_frame s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P
L A B O K T F0 Hp PropY)as(Y & PY & Bounds & Look & RC & Ix & Early).
exists(fun p k=>Y p k \/scan_prefix pl lo p k);split;[exact(Extend Y PY)|].
split.
- intros p k [C|C].
+ destruct(Bounds p k C)as(H & I & J & D & E);exact(conj H(conj I(conj J(conj (N.le_trans _ _ _ Low D) E)))).
+ unfold scan_prefix in C;repeat split;try lia;left;lia.
- split.
+ intros h os fs ws H R S U G a Rg.
destruct(Look h os fs ws H R S U G a Rg)as(b & k & J & V).
exists b,k;exact(conj(or_introl J)V).
+ split;[exact(extend_reads s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y (fun p k=>Y p k \/scan_prefix pl lo p k) RC (fun b len C=>or_introl C))|].
split;[intros r N R p k B0;left;exact(Ix r N R p k B0)|].
intros a W;destruct(Widen a W)as[H|H].
* destruct(Early a H)as(b & k & J & V);exists b,k;exact(conj(or_introl J)V).
* exists a,24;split;[right;exact H|unfold contained_word;lia].
Qed.
End QbLV.

Module QY1.
Import QbhU QuH Qpp.
Import QbmN QaBj QbhV Qbch QaX.
Import QbWu QbHC.
Import Qak QbWv Qaiu Qd4 QU QQ Qab.
Import Qbsp.
Import QbfS.
Import QbQS Qa7 Qaz Qp0.
Import QbhW.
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
Import Qcw Qaw QCP Qby Qrm Qas Qid QT Qah Qdf Qbl Qap Qape Qtn Qbb Qal7 Qcb Qqg QRI QJ Qde QdI Qhy Q1R QxQ QN Qam Qar QG QajD Qh5 Qtf Qab7 QaeF Qad Qb0 Qdn.
Import QBJ QbdY.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qaa Qa3 Qam Qa14 Qfm QaNg QaPV QjM QdJ QaY Qai QaQ Q4V QbK QaH QbW Qbi QHK QdC Qae QY Qad.
Lemma retained_scan_cover {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix fence first mid q:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
retained_read_row s mid bo bo bs q ->
forall b len,retained_read_regions bs q b len ->
scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix b len.
Proof.
intros R H (_ & (_ & Field) & _ & _ & _ & Ready & _) b len [B|Seg];[left;exact B|].
destruct(runtime_group_snapshot s bs tx msg fence first hp owns R H)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(dst & Ar & ((_ & Dst) & _)).
change(gas_cell s bs 72=Word(table_address dst))in Dst.
assert(J:List.In dst((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact Ar).
assert(q=dst)by(apply(reusable_address_unique s mid hp q dst Ready(proj1(proj1 Gr dst J)));congruence);subst q.
do 7 right;exists os,fs,ws,dst;auto 8.
Qed.

Definition beacon_scan_body {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources:=
exists ws item,scan_cache_geometry en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.

Import QbLV QcJ Qap.

Definition scan_words {F}(start:state 64 F) pl bo (a:word 64):=
system_early_catalog_cells pl bo a \/
(w2n a+24<=w2n pl+64 /\w2n sponge_frontier<=w2n a /\
forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma widen_reserved {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:
w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->heap_ptr_at s h ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs<=w2n h /\
(forall Y,storage_index_live s h buf Y /\apart_from Y item /\apart_from(instance_segments st)item ->
storage_index_live s h buf (fun p k=>Y p k \/scan_prefix pl lo p k) /\
apart_from (fun p k=>Y p k \/scan_prefix pl lo p k)item /\apart_from(instance_segments st)item).
Proof.
intros PL BA H (N & _ & S & Loc & _ & Order & (hp & _ & _ & _ & P & _ & _ & Bt & Tf & Fm & Mf & Fh & _) & _).
assert(hp=h)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y ((q & Name & Size & Ready & Away) & Old & Gap).
assert(st=q)by(apply(reusable_address_unique s h h st q(fresh_instance_is_reusable s h st(S h H))(fresh_instance_is_reusable s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k [[I|I]|I] J.
+ exact(Away b len p k (or_introl I) J).
+ left;unfold scan_prefix in I;pose proof(Order p k(or_introl J));lia.
+ exact(Away b len p k (or_intror I) J).
- split;[apply(scan_prefix_apart pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem scan_inputs_of_operations input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
account_scan_workspace en bs tx buf arr msg (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(exists addr,has_word en(strlit "addr")addr /\indexed_transaction_address en tx addr) ->
storage_index_protected en bs tx buf arr ->builder_storage_peer_facts en bs bo buf(storage_iterator_segments sources) ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
(scan_headers en msg /\beacon_scan_body en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources) ->
beacon_scan_inputs start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (scan_words start pl bo) X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord KeyBound Workspace KB (addr & Key & ArgIx) Prot Peers LoopU (Heads & ws & item & Geometry).
split;[exact Heads|].
intros hp r H Ret.
assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ destruct Geometry as[(_ & W & _)|((h0 & _ & W & _) & _)];exact W. }
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(system_scan_world input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair (proj1 Ret)World)as(End & Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n sponge_frontier)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(scan_cache_geometry_start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia) Prot Peers H Ret Geometry)as Route.
destruct(scan_reservation_seed en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia) A K LoopU Prot (fun h q P N R=>proj2(Heads h q P N R)) Route)as(st & Res).
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 LoopU))as Initial.
assert(Floor:w2n bs<=floor)by lia.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(scan_cache_start_split en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Route)as(Entry & Cases).
destruct(scan_cache_at_entry en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r Workspace Ord KeyBound ltac:(lia) ArrFloor A K H Ret Entry)as(WC & Safe).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N)as N0.
set(low:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(LL:88<=low)by(unfold low;change(w2n sponge_frontier)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->system_early_catalog_cells pl bo a \/scan_prefix pl low a 24).
{ intros a [I|(Hi & Sp & Lo)];[now left|right;unfold scan_prefix,low;specialize(Lo nib N);lia]. }
assert(LocAll:forall p k,instance_segments item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_ & _ & _ & Loc & _ & _ & (hp1 & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _) & _).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Cache:forall u,reached index_body en after_storage_mark u ->
exists h,heap_ptr_at u h /\witness_storage_cache u h ws item /\
scan_region_property u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item)).
{ intros u Hit;destruct Cases as[(Early & Cold)|Moved].
- assert(Low:sourceBase<=w2n ws)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(initial_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key Low KB ltac:(lia) K Initial ArgIx Cold Hit)as(C & Tables).
exact(initial_marked_cache_cover u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor L Early C Tables).
- exact(marked_cache_cover u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor (relocated_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key End KB ltac:(lia) K ArgIx Moved Hit)). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n sponge_frontier)with 2701132496 in Low;unfold sourceBase;lia|exact(conj WC(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Cache u Hit)as(top & Ptr & Ready & Regions).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top & _ & _ & _ & P0 & _ & _ & Bt0 & Tf0 & Fm0 & Mf0 & Fh0 & _).
assert(top=h)by(unfold heap_ptr_at in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(scan_prefix_frame u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low (scan_words start pl bo) L PL B O A K Floor Hu Regions LL LP ltac:(lia) Wide (fun Y=>scan_prefix_apart pl low item Y LocAll))
as(Y & Away & Bounds & Look & RC & Ix & Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark u D Sys Site)as Eq.

unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top & os & fs & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(cache_sites_from_owned_storage input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(reserved_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx Res Hit)
as[(Here & _)|(before & last & v & Seen & (Before & _) & Run & Exit)].
+ destruct(widen_reserved u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia) Hu Here)as(TopLow & Widen).
destruct(scan_prefix_frame u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low (scan_words start pl bo) L PL B O A K Floor Hu
(reserved_scan_cover u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) LL LP TopLow Wide Widen)
as(Y & (Live & _) & Bounds & Look & RC & Ix & Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+ destruct(Cache before Seen)as(top & Ptr & Ready & _).
destruct(widen_reserved before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia) Ptr Before)as(TopLow & Widen).
destruct(scan_prefix_frame before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low (scan_words start pl bo) L PL B O A K Floor Ptr
(reserved_scan_cover before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) LL LP TopLow Wide Widen)
as(Y & (Live & Away & Gap) & Bounds & Look & RC & Ix & Early).
destruct Before as(Named & Size & St & Loc & _ & Order & (hp0 & _ & _ & _ & P & Al & Lim & Bt & Tf & Fm & Mf & Fh & _) & _).
assert(hp0=top)by(unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,scan_and_index before top Y b len ->Y b len \/instance_segments st b len).
{ intros b len [C|(q & Nq & Rq & S)];[now left|right].
assert(st=q)by(apply(reusable_address_unique before top top st q(fresh_instance_is_reusable before top st St)(fresh_instance_is_reusable before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(allocation_ready_suffix input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y (scan_words start pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq) _ _ _ Run _ u h Exit Hu).
* split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
* intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base & _ & Str & R).
pose proof(table_contents_segments before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
* refine(cache_sites_from_owned_storage input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
* rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Cache u Hit)as(h & Hu & Ready & Runtime & top & ps & rs & zs & os & fs & ix & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & R & Apart & Scratch & Safe0 & Fl & Bound & Reg & (Heat & Protect) & Last).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top & os0 & fs0 & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(cache_sites_from_owned_storage input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(retained_scan_cover u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End QY1.

Module Ql9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QmJ QhR QbCY Qq9 QY1 Q8E Qby Qas Qdu QY QT QYk Qbl QZ Qape Qtn QaD Qai QRI QJ Qde Qvh Qhy QaQ Qam Qar QG Qp0 Qh5 Qad QaX Qae Qdn.
Open Scope N_scope.
Import alignment.

Import Parameters.

 
Definition scan_cache_data {F}(s:state 64 F) ws bs pl msg (X:word 64->N->Prop) item:=
w2n pl+64<=w2n ws /\cache_placed s ws bs /\
leaf_table_slot s ws 32(table_address item) /\table_bytes item=32 /\
w2n ws+40<=w2n(table_address item) /\(exists h,instance_ready s h item) /\
cache_locations pl bs msg item /\forall b len,scan_high_arrays msg item b len ->X b len.

Lemma scan_cache_data_kept {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept X s t ->(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early (PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold gas_cell in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold gas_cell;rewrite Early;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _ (conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P & E)|A].
+ unfold contained_word in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Lemma scan_cache_data_ready {F}(s:state 64 F)ws bs pl msg X item (top:word 64):
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
w2n bs<=w2n top ->(forall b len,X b len ->w2n b+len<=w2n top) ->
witness_storage_cache s top ws item.
Proof.
intros (_ & _ & Slot & Size & Older & (h & L & W & Wide & Min & Ak & An & Ao & End & Shape) & Loc & High) Name Fit Bound.
refine(conj Name(conj Slot(conj Size(conj Older(conj L(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj _ Shape)))))))))))).
set(a:=table_arrays_at item).
assert(J:instance_segments item(array_order a)((array_capacity a+1)*8))by(right;right;right;auto).
destruct(Loc _ _ J)as[(_ & E)|A];[exact(N.le_trans _ _ _ E Fit)|exact(Bound _ _ (High _ _ (conj J A)))].
Qed.

Import SourceSemantics.

Lemma scan_data_writer {F}(s t:state 64 F)ws bs pl msg tx buf arr owns X item:
w2n bs<=w2n arr+128 ->88<=w2n pl ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
account_scan_workspace s bs tx buf arr msg owns X ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros A L D B Keep (_ & _ & Prefix & _).
refine(scan_cache_data_kept s t ws bs pl msg X item L D B Keep _).
intros a Start End;apply(Keep _ _ a Prefix);unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Lemma scan_data_loop {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X item h:
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
heap_ptr_at s h ->witness_storage_cache s h ws item.
Proof.
intros ((Runtime & top & ps & rs & zs & os & fs & ix & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (origin & registry & regions & ((_ & XS & _) & _) & _) & _) & _) & _) Data Name H.
assert(top=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Runtime as(h0 & _ & _ & _ & P & _ & _ & Bt & Tf & Fm & Mf & Fh & _).
assert(h0=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst h0.
refine(scan_cache_data_ready s ws bs pl msg X item h Data Name ltac:(lia) _).
intros b len I;exact(proj1(proj2(proj2(XS b len I)))).
Qed.




Theorem scan_data_entry {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall p k,scan_high_arrays msg item p k ->
(forall b len,scan_live_regions s sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) ->
((exists p k,scan_high_arrays msg item p k) ->
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p k,scan_high_arrays msg item p k ->catalog_protected_region ps rs zs p k)) ->
beacon_scan_body s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Gap More.
pose proof Data as(PW & _ & _ & _ & _ & _ & Loc & High).
exists ws,item;destruct(classic(exists p k,scan_high_arrays msg item p k))as[SomeHigh|NoneHigh].
- destruct(More SomeHigh)as(Rt & Runtime & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Index & Width & Lo & R & Apart & Scratch & Safe & Floor & Bd & Regions & (Heat & Reg & Protect) & Last).
right;split;[exists h;exact(conj H(scan_data_loop s ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X item h Loop Data Name H))|].
refine(conj Loc(conj Rt(conj Gap(conj Runtime _)))).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Reg|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_ & E)|A];[now left|right].
exact(conj(High p k(conj J A))(Protect p k(conj J A))).
- left;split;[exact PW|].
refine(scan_cache_data_ready s ws bs pl msg (fun _ _=>False)item bs _ Name (N.le_refl _) ltac:(intros b k K0;contradiction)).
destruct Data as(_ & Placed & Slot & Width & Older & Live & _).
refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Live(conj Loc _))))))).
intros p k J;apply NoneHigh;exists p,k;exact J.
Qed.

Import Qac.
Lemma scan_data_frame {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->state_frame t=state_frame s ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros Low E;refine(scan_cache_data_kept s t ws bs pl msg X item Low
(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E) _ _).
- intros b len a _ _;exact(f_equal(fun z=>memory z a)E).
- intros a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Ql9.

Module QaIM.
Import Qdg.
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
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaA Ql9 Qq9 Qrm QUD QaAi Qd4 QT QYk QU QqN QaL QQ QFW Qab QJ Qac Qeu QN QaT Qam Qcs.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Definition cache_scratch_frame (s t:state 64 F):=
memaddrs t=memaddrs s /\be t=be s /\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Definition index_exit (t:state 64 F) rv:=
exists u last,reached index_body en (index_record_alloc true)u /\has_word u(strlit "kb")buf /\
evaluate(index_record_alloc true,u)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\clock t=clock last.
Local Definition complete p:=forall s t rv,reached index_body en p s ->
has_word s(strlit "addr")addr ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->cache_scratch_frame s t \/index_exit t rv.

Local Lemma complete_key p q:index_key_piece p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & Put & Tail).
destruct(builder_key_piece_frame s u buf p Piece(proj1 Ms)K Fit Put)as(Loc & Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))
ltac:(unfold has_word;rewrite Loc;exact A) ltac:(unfold has_word;rewrite Loc;exact K) Tail)as[(D & B & Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom & _ & Byte & _).
split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.

Local Lemma complete_lookup retshape args g e:
complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(function_body guestFn_htab_get).
pose proof(get_return_frame(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
exact(conj(f_equal (@memaddrs 64 F)E)(conj(f_equal (@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(builder_after_getter true index_body en pre last addr buf rv(proj1 M)Visit
ltac:(unfold has_word;rewrite Loc by discriminate;exact A)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Body)
as(g0 & mid0 & u & z & val0 & _ & _ & _ & _ & AtU & _ & KB & Alloc & Ez & Cz & _).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.

Theorem scan_completed t rv:
has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
cache_scratch_frame en t \/index_exit t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
change(FLOOKUP(globals en)builder_key=Some x)in Read;rewrite Key in Read;injection Read as <-.
assert(Ex:state_frame t=state_frame last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q);
[|destruct(P st last rv Visit ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])
ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]) Tail)as[(D & B & Keep)|(u & z & Au & Ku & Ev & Ez & Cz)]] end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold index_key_piece;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj D(conj B Keep)).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.

Lemma scan_data_extend {F}(s:state 64 F)ws bs pl msg X (Y:word 64->N->Prop) item:
scan_cache_data s ws bs pl msg X item ->
(forall b len,scan_high_arrays msg item b len ->X b len ->Y b len) ->
scan_cache_data s ws bs pl msg Y item.
Proof.
intros (P & C & S & W & O & R & L & High) Ext.
refine(conj P(conj C(conj S(conj W(conj O(conj R(conj L _))))))).
intros b len J;exact(Ext b len J(High b len J)).
Qed.

Lemma scan_data_scratch {F}(s t:state 64 F)ws bs pl msg X item buf:
88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
scan_cache_data s ws bs pl msg X item ->cache_scratch_frame buf s t ->
scan_cache_data t ws bs pl msg X item.
Proof.
intros L A B Data (Dom & Byte & Words).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>High b len J)).
refine(scan_cache_data_kept s t ws bs pl msg _ item L Dom Byte _ _
(scan_data_extend s ws bs pl msg X (scan_high_arrays msg item) item Data(fun b len J _=>J))).
- intros b len a (_ & M0) C;apply Words;right;unfold contained_word in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.

Theorem scan_completed_data {F}(en t:state 64 F)ws bs pl msg X item addr buf rv:
mapped en ->88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
scan_cache_data en ws bs pl msg X item ->
has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
(forall u last,reached index_body en (index_record_alloc true)u ->has_word u(strlit "kb")buf ->
evaluate(index_record_alloc true,u)=(Some(panSem.Return rv),last) ->state_frame t=state_frame last ->clock t=clock last ->
exists next,scan_cache_data last ws bs pl msg (read_mark_regions en t X) next) ->
exists next,scan_cache_data t ws bs pl msg (read_mark_regions en t X) next.
Proof.
intros M L A B Data Addr Key Run Alloc.
destruct(scan_completed en addr buf M ltac:(pose proof(w2n_lt msg);lia) t rv Addr Key Run)as[Scratch|(u & last & At & K & Ev & E & Cl)].
- exists item;exact(scan_data_extend t ws bs pl msg X _ item (scan_data_scratch en t ws bs pl msg X item buf L A B Data Scratch)
(fun b len _ J=>or_introl J)).
- destruct(Alloc u last At K Ev E Cl)as(next & New);exists next;exact(scan_data_frame last t ws bs pl msg _ next L E New).
Qed.
End QaIM.

Module QbfT.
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
Import Ql9 QaIM Qac Qh5 Qp0.
Open Scope N_scope.

 
Definition scan_payload {F}(mid u:state 64 F)bs pl msg X:=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data u ws bs pl msg X item.

Lemma scan_payload_extend {F}(mid u:state 64 F)bs pl msg X (Y:word 64->N->Prop):
scan_payload mid u bs pl msg X ->(forall b len,X b len ->Y b len) ->scan_payload mid u bs pl msg Y.
Proof.
intros(L & ws & item & N & D) Ext;split;[exact L|exists ws,item].
exact(conj N(scan_data_extend u ws bs pl msg X Y item D(fun b len _=>Ext b len))).
Qed.

Lemma scan_payload_frame {F}(mid u v:state 64 F)bs pl msg X:
state_frame v=state_frame u ->scan_payload mid u bs pl msg X ->scan_payload mid v bs pl msg X.
Proof.
intros E (L & ws & item & N & D);split;[exact L|exists ws,item].
exact(conj N(scan_data_frame u v ws bs pl msg X item L E D)).
Qed.

Lemma scan_payload_writer {F}(mid u v:state 64 F)bs pl msg tx buf arr owns X:
w2n bs<=w2n arr+128 ->memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->
account_scan_workspace u bs tx buf arr msg owns X ->
scan_payload mid u bs pl msg X ->scan_payload mid v bs pl msg X.
Proof.
intros A D B W Work (L & ws & item & N & Data);split;[exact L|exists ws,item].
exact(conj N(scan_data_writer u v ws bs pl msg tx buf arr owns X item A L D B W Work Data)).
Qed.
End QbfT.

Module QczO.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import Qb9W QPr.

Import QbB8 QgX QMa QagD.
Import Qjd Qkq QaH Qar.
Import Qaz.
Import Qb2 Qe2 Qaw Qbd.

 
Theorem registered_read_mark_word_x {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret(x:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
block_environment_rows s bs bo ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x ->memory t x=memory s x.
Proof.
intros owns M Inv Addr Run Env K88 KBo XGap.
pose proof(proj1 Inv)as(h & os & fs & ws & Hh & _ & Hlim & _ & _ & _ & _ & _ & Bs & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2 Inv)as(hp & segments & records & zones & old & fresh & index & Hp & _ & OldRows & _ & Grp & ReadyC & _).
assert(Eh:hp=h)by(unfold heap_ptr_at in Hp,Hh;rewrite Hh in Hp;injection Hp as ->;reflexivity).
subst hp.
pose proof(Env h old OldRows(fun r In=>ReadyC r(List.in_or_app _ _ _(or_introl In))(or_introl In)))as Apart.
destruct(row_binding_member s bs _ _ account_index_table OldRows ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & q & post & EqO & (Slot & _)).
assert(InOld:List.In q old)by(rewrite EqO;apply List.in_or_app;right;left;reflexivity).
assert(InAll:List.In q(old++fresh))by(apply List.in_or_app;left;exact InOld).
destruct(returning_block_mark s t bs(table_address q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ready:reusable_instance_ready en h q).
{ destruct(proj1 Grp q InAll)as((LowQ & WidthQ & WideQ & ContentQ) & _).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(reusable_contents_frame s en h h(table_address q)(table_bytes q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(state_frame en)cellQ=memory s cellQ);now rewrite Entry. }
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Hh).
assert(OwnBo:owns bo 72)
by(left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_ & _ & BoHp).
pose proof(proj1(apart_as_segments _ q)(Apart q InOld)_ _(conj eq_refl eq_refl))as Outside.
change(memory(state_frame t)x=memory s x);rewrite Exit;change(memory fin x=memory s x).
rewrite(reusable_set_segment en fin h q key(n2w 1)rv Ready He Hlim Me T K V Body(block_key_address bs)(w2n bo-w2n(block_key_address bs))x K88 ltac:(lia) ltac:(lia) Outside XGap).
change(memory(state_frame en)x=memory s x);now rewrite Entry.
Qed.
End QczO.

Module QcSs.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl.
Import Qve QUw QbH QcQ.
Local Abbreviation setter := (function_body guestFn_htab_set).

Import QHX Qauj QoC QfU QUw.
Import Qaz.
Import Qg5 QaX Qar.

 
Theorem bound_block_query_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) br dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
rows_at_base s bs arr ->owns arr 128 ->w2n(block_key_address bs)<=w2n arr+128 ->
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\rows_at_base t bs arr.
Proof.
intros BsO TxO FenceO R0 ArrO KeyArr M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin D Operand ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\reusable_instance_ready s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(block_query_at_row s hp tx br owns key owns (pre++tail) target fresh Operand Dw (fun _ _ H=>H) Tx FreshPeer)as(Fit & Q).
destruct(mixed_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
assert(BindPost:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])(pre++replace_arrays target arrays::post)).
{ apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(SepOld:forall m,List.In m old ->forall c k,instance_segments m c k ->
segment_apart(block_key_address bs)(receipt_region_size(block_key_address bs)arr)c k).
{ intros m Im c k Seg.
destruct(aligned_rows s s bs _ old os(fun _ _=>eq_refl)Block CatalogB m Im)as(i & Ii & Ai).
assert(Gm:reusable_instance_ready s hp m).
{ assert(Im3:List.In m(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;left;exact Im).
exact(proj1(proj1 Gr m Im3)). }
assert(Emi:m=i).
{ apply(reusable_address_unique s hp hp m i Gm(fresh_instance_is_reusable s hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp os CatalogB(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c k Seg). }
assert(InT:List.In target old)by(rewrite Old;apply in_elt).
destruct(Bounds arr 128 ArrO)as(_ & _ & ArrHp).
assert(RowsT:rows_at_base t bs arr).
{ intros hp' xs BindT ReadyT q Inq c k Seg.
destruct(aligned_rows t t bs _ xs _(fun _ _=>eq_refl)BindT BindPost q Inq)as(m & Im & Am).
assert(Im2:List.In m(pre++replace_arrays target arrays::tail)).
{ apply in_app_or in Im as[Ip|[Ew|Ip]];apply in_or_app;[left;exact Ip|right;left;exact Ew|right;right;unfold tail;apply in_or_app;left;exact Ip]. }
assert(Eqm:q=m).
{ apply(reusable_address_unique t hp' top q m(fresh_instance_is_reusable t hp' q(ReadyT q Inq))(proj1(proj1 Group m Im2)));exact(eq_sym Am). }
subst q.
apply in_app_or in Im as[Ip|[Ew|Ip]].
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;left;exact Ip)c k Seg).
- subst m;destruct Origin as[SameA|Above].
+ rewrite SameA in Seg;exact(SepOld target InT c k Seg).
+ pose proof(proj1(proj1 Group _ ltac:(apply in_elt)))as RN.
destruct RN as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Rn & Ro & _) & Rk & KN & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
* apply(SepOld target InT);left;split;reflexivity.
* unfold segment_apart,receipt_region_size;change(table_arrays_at(replace_arrays target arrays))with arrays in *.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|exact Above].
* unfold segment_apart,receipt_region_size;change(table_arrays_at(replace_arrays target arrays))with arrays in *.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(replace_arrays target arrays))with arrays in KN,Ro;lia.
* unfold segment_apart,receipt_region_size;change(table_arrays_at(replace_arrays target arrays))with arrays in *.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(replace_arrays target arrays))with arrays in KN,Ro;lia.
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;right;right;exact Ip)c k Seg). }
split;[|exact(conj W RowsT)].
exists top,(pre++replace_arrays target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++replace_arrays target arrays::post)++fresh)++warm=pre++replace_arrays target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QcSs.

Module Qcmn.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.

Import QaEm QHX QcSs QoC Qaz.
Import Qb2 Qe2 Qaw Qbd.

 
Theorem bound_block_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
rows_at_base s bs arr ->w2n(block_key_address bs)<=w2n arr+128 ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\rows_at_base t bs arr.
Proof.
intros owns R0 KeyArr M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(bound_block_query_set_rows s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ R0 _ KeyArr M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;right;split;reflexivity.
- right;exists tr,src;auto.
Qed.

Theorem registered_account_read_mark_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
rows_at_base s bs arr ->w2n(block_key_address bs)<=w2n arr+128 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\rows_at_base t bs arr.
Proof.
intros owns M Inv Addr Aw Indexed R0 KeyArr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(registered_indexed_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(registered_scan_packet_view en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(bound_block_set_rows en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv(represented_rows_frame s en bs _ Entry R0)KeyArr Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words & RowsF).
split;[exact(registered_scan_tables_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
split;[intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell)|].
exact(represented_rows_frame fin t bs _ Exit RowsF).
Qed.
End Qcmn.

Module QczP.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qep QbPS.
Import QPr QbK QaJ QU QY QZ Qbw Qbe.

Import QbyB QHX Qauj QoC Qjd Qbi Qaz.

 
Theorem account_witness_rows input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
rows_at_base en bs arr ->rows_at_base last bs arr.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time R0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
pose proof(proj2 Inv)as(h2 & parts & records & zones & old & fresh & index & H2 & _ & OldRows & _ & _ & Strong & _).
assert(Eh:h2=hp)by(unfold heap_ptr_at in H2,Hp;rewrite Hp in H2;injection H2 as ->;reflexivity).
subst h2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,instance_segments m c kl ->w2n bs+80<=w2n c /\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V & Wd & Wide & Live) & Apart).
destruct(reusable_table_contents_segments en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
assert(BlockT:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])os).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|]|exact Br].
- intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Ir)|reflexivity].
- intros x Cx;apply Old;unfold contained_word in Cx;unfold lo in *;lia. }
intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(aligned_rows last last bs _ items os(fun _ _=>eq_refl)BindT BlockT q Inq)as(m & Im & Am).
assert(ImAll:List.In m((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Im).
assert(Rm:reusable_instance_ready last hp m).
{ destruct(proj1 Gr m ImAll)as((LowQ & WidthQ & WideQ & ContentQ) & _).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(reusable_contents_frame en last hp hp(table_address m)(table_bytes m)(table_stride m)(table_lanes m)(table_arrays_at m)ContentQ(N.le_refl _)WidthQ eq_refl Dom Byte).
intros b0 n0 cellQ SegQ CellQ;destruct(SegLo m ImAll b0 n0 SegQ)as(SLo & SHi).
unfold contained_word in CellQ;apply Old;unfold lo in *;lia. }
assert(Eqm:q=m).
{ apply(reusable_address_unique last hp' hp q m(fresh_instance_is_reusable last hp' q(ReadyT q Inq))Rm);exact(eq_sym Am). }
subst q.
destruct(aligned_rows en en bs _ os old(fun _ _=>eq_refl)Br OldRows m Im)as(i & Ii & Ai).
assert(Emi:m=i).
{ apply(reusable_address_unique en hp hp m i(proj1(proj1 Gr m ImAll))(fresh_instance_is_reusable en hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp old OldRows(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c kl Seg).
Qed.
End QczP.

Module QcbN.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QaEm Qhw Qb6.
Import SourceSemantics Parameters.
Import QabU QaMs QKy QcJ QbF Qcb Qap Qak.
Import Qep Q1p QbB7 QaEm QaVt QMS Qhw.
Import QbyB QbB8 QPr.

Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qdl QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qgr Qc4 QcV QdN Qac.
Import QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT QeM Qdq.
Import QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ QaH Qas Qbl QnR QnW Qn6.
Import Qep QbPS.
Import QPr Qbi QbK QaJ QU QY QZ Qbw Qbe.
Import QbGT QbyB QczO Qcmn QczP QoC Qaz.
Import Qb2 Qe2 Qaw Qbd.

 
Theorem account_witness_word input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall x:word 64,lo<=w2n x ->w2n x+8<=w2n bo ->memory last x=memory en x.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time x Lo Hx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(OwnBo:owns bo 72)
by(left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_ & _ & BoHp).
apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia) Nib);unfold lo in *;try assumption;lia.
Qed.

 
Theorem initialized_prior_account_rows input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
rows_at_base s bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->
rows_at_base t bs arr /\forall x:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut R0 K88 KBo BoArr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(represented_rows_frame s t bs _ Eq R0)|intros x _ _;exact(f_equal(fun z=>memory z x)Eq)].
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
pose proof(represented_rows_frame s en bs _ Entry R0)as Ren.
assert(KeyArr:w2n(block_key_address bs)<=w2n arr+128)by lia.
destruct(registered_account_read_mark_rows en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Ren KeyArr Exec)as(Tf & _ & RowsF).
pose proof(environment_rows_from_receipt_base en bs bo arr ltac:(lia) BoArr Ren)as Env.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(represented_rows_frame fin before bs _ Next RowsF)as Rb.
pose proof(account_witness_rows input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)Rb)as RowsL.
split;[exact(represented_rows_frame last t bs _ Exit RowsL)|].
intros x XGap Lo.
assert(XBo:w2n x+8<=w2n bo)by(unfold contained_word in XGap;lia).
change(memory(state_frame t)x=memory s x);rewrite Exit;change(memory last x=memory s x).
rewrite(account_witness_word input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)x Lo XBo).
change(memory(state_frame before)x=memory s x);rewrite Next;change(memory fin x=memory s x).
rewrite(registered_read_mark_word_x en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv x Me Te In Exec Env K88 KBo XGap).
change(memory(state_frame en)x=memory s x);now rewrite Entry.
Qed.
End QcbN.

Module QbhX.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaEj Qcw QhU Qn6 QgA QanE Qb1R QNQ QiP Qdf QF9 Qjd Qva QfF Qef Qdu QgX QaiY.

Import QaZe QbW QoC Qaz.

 
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s hp r) ->(forall r,List.In r old ->instance_ready t top r) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(bound_instance_list_unique t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.

 
Theorem registered_account_index_allocation_rows {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
Tables s ->index_message_separation s msg ->rows_at_base s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t /\rows_at_base t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final & MsgWords & WarmWords).
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=directory_read_piece s hp dir parts records zones).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/pieces b k \/(b=packet /\k=bytes)).
assert(PacketRange:88<=w2n packet /\24<=bytes /\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(r & I & S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S).
- exact(directory_piece_bounds s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [[A|[P|(-> & ->)]]|S] Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov & Rows & Lists).
exact(catalog_pieces_apart s hp dir parts records zones q m (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(more:=external_regions parts hp top).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> & _)];[exact P|left;exact P]).
assert(Ret:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more records zones b k).
{ intros b k ((p & n0 & P & L & U) & Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Dt:catalog_directory t top dir more records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts more records zones Dir (path_mapped _ _ _ _ M Root) Dom Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(allocation,s) C (proj2 fill_preserves_account_directory) _ _ Run) _).
intros b k P a Cell;apply(Words b k a (or_intror(or_introl P)) Cell).
destruct Regions as(_ & _ & _ & (Cov & Rows & Lists) & _).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(OwnBuf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a (or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg))))) Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold contained_word in Cell;[right|left];lia. }
assert(Fb:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a (or_introl(or_introl(conj eq_refl eq_refl))));unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Cell);unfold contained_word in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->reusable_instance_ready s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
assert(HeatT:catalog_warm_rows t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+ destruct(WarmReady r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+ intros b k Seg;apply Ret;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(replace_arrays index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- exact(runtime_group_data_frame s t hp top _ _ G (proj1 Span) Dom Byte (fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:instance_ready s hp r).
{ apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Ft;unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte (RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m (or_introl(or_introl O)) Seg).
- intros b k q m O Seg;exact(Kept b k q m (or_intror O) Seg).
- exact(catalog_relocated_table s t hp top dir parts records zones index (replace_arrays index arrays) Dir Safe New eq_refl Origin).
- destruct Regions as(B & T & X & S & K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End QbhX.

Module Qdml.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa3 QcbM QHX Qas Qdu QY QT QU Qbl QbT Qve QQ Qbd Qhy Qam QaJ QaR.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
 
Theorem registered_block_query_set_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M (Rt & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Slab) & Last) Bin D Q Tk K V Run.
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns
(fun p k=>p=fence0 /\k=len0)(fun _=>True)Cover M ltac:(split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);
split;[split;[exact Heat|split;[intros p k (-> & ->);exact Slab|intros;exact I]]|exact Last]) Bin D Q Tk K V Run)as((Final & h & ps & rs & zs & os & fs & ix & P & Cat & B & T & Gr & St & Sp & N & W & Lo & R & Ap & Sc & Sa & Fl & Bd & Reg & (Heat0 & Shield & _) & End) & Keep).
- split;[split;[exact Final|exists h,ps,rs,zs,os,fs,ix]|exact Keep].
do 17(split;[assumption|]).
exact(conj(conj Heat0(Shield fence0 len0(conj eq_refl eq_refl)))End).
Qed.

Theorem registered_indexed_block_set_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret(fence0:word 64)(len0:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros owns M Init Bin Tin Sz D S Row Tk K V Run.
refine(proj1(registered_block_query_set_slab s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns fence0 len0(fun _ _ H=>H)M Init Bin D _ Tk K V Run)).
right;exists tr,src;auto.
Qed.
End Qdml.

Module Qdmm.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QgX.
Import QaiJ Qhy.

Import Qpp Qh5 QadJ QHX QcQ.

 
Theorem block_set_sources {F}(b s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (sources:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b0:word 64)(n0:N)=>owns b0 n0 \/sources b0 n0 in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
runtime_tables_owning s bs tx msg fence first ext ->owns_kept(sources)b s ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first ext /\owns_kept(sources)b t.
Proof.
intros owns ext M Init Ext Kb Bin D Q Tk K V Run.
assert(Q2:block_set_query s tx br ext key).
{ destruct Q as[(Fit & Cov)|R];[left;split;[exact Fit|intros a W;destruct(Cov a W)as(b0 & n0 & O & C);exists b0,n0;exact(conj(or_introl O)C)]|right;exact R]. }
destruct(registered_block_query_set_mode true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret ext
(fun b0 n0 H=>or_introl H) M (conj Ext(proj2 Init)) Bin D Q2 Tk K V Run)as((Rt & _) & Keep).
split;[exact Rt|].
intros b0 n0 a S C;rewrite(Keep b0 n0 a(or_intror S)C);exact(Kb b0 n0 a S C).
Qed.
End Qdmm.

Module QbWw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaui Qfe Qa0 QaS Qbh Qh1 Qas Qbk Qcn Qbl Qaw Qpx Qby QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qasp QgX QrN QaQ QjX Qad.
Import Qbi QiB QX4 QaH Qar QacR Qby.
Import QdI Qn6 QfF Qhh.
Import QMS Qhy Qdu.

 
Lemma registered_scan_slab_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fence0:word 64)(len0:N):
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ =>split;[|exact SlabE] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End QbWw.

Module Qdmn.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.

Import QaEm QcSs QoC Qaz.
Import Qb2 Qe2 Qaw Qbd.

 

Import Qcmn Qdml Qdmm QbWw QE2 Qhy Qdu Qpp Qh5 QHX.

 
Theorem read_mark_triple {F}(s t b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(k:N)=>owns b1 k \/sources b1 k in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
runtime_tables_owning s bs tx msg fence first ext ->owns_kept(sources)b0 s ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning t bs tx msg fence first ext /\owns_kept(sources)b0 t.
Proof.
intros owns ext M SlabS ExtS Kb Addr Aw Indexed Run.
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabS)as Inv.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(registered_scan_slab_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry SlabS)as SlabEn.
pose proof(registered_scan_with_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(runtime_tables_frame s en bs tx msg fence first ext Entry ExtS)as ExtEn.
assert(KbEn:owns_kept(sources)b0 en).
{ intros b1 k a Sg C;change(memory(state_frame en)a=memory b0 a);rewrite Entry;exact(Kb b1 k a Sg C). }
pose proof(registered_indexed_block_set_slab en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv fence0 len0
Me SlabEn Member InSpec eq_refl D S I T K V Body)as SlabFin.
destruct(block_set_sources b0 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table _ addr (n2w 1) rv sources
Me Ie ExtEn KbEn Member D ltac:(right;exists spec,aw;split;[exact InSpec|split;[reflexivity|split;[exact S|exact I]]]) T K V Body)as(ExtFin & KbFin).
split;[exact(registered_scan_slab_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit SlabFin)|split].
- exact(runtime_tables_frame fin t bs tx msg fence first ext Exit ExtFin).
- intros b1 k a Sg C;change(memory(state_frame t)a=memory b0 a);rewrite Exit;exact(KbFin b1 k a Sg C).
Qed.
End Qdmn.

Module QcSt.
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
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdh QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QdI Qn6 QHK Qdh Qjd.
Import Qbl.
Import QdB QgX.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
(runtime_tables_owning s bs tx msg fence first owns /\
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s h parts records zones msg
else catalog_protected_region parts records zones packet bytes)).
Import QadJ Qhy Qdu.

 
Theorem registered_interval_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (bytes:N) msg fence first hp top lo (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros OldPrefix M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Extra & IX) H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg [L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a [L U];pose proof(catalog_read_piece_floor s hp dir parts records zones floor (proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b k Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b k Piece)as(_ & _ & End);apply Keep;lia. }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a S [L U];pose proof(instance_span s hp index b k Ready S).
destruct Ready as(Base & W & Wide & Live);pose proof(table_contents_segments s hp _ _ _ _ Live Base Wide b k S)as(_ & _ & End);apply Keep;lia. }
assert(ExtraT:(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
catalog_protected_region parts records zones fence0 len0).
{ destruct Extra as((Packet & Heat) & SlabE);split;[split;[exact Packet|]|exact SlabE].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.

Qed.
End QcSt.

Module Qdmo.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qadc.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QabU QcSt Qhy Qdu.

 
Theorem account_witness_slab body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (bytes:N) nib rv (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity) _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(registered_interval_slab en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns fence0 len0 Prefix (path_mapped _ _ _ _ M At) Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
Qed.
End Qdmo.

Module Qdmp.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qadc.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode (warm:bool) body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (bytes:N) nib rv (owns:word 64->N->Prop):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity) _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(registered_interval_by_mode warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix (path_mapped _ _ _ _ M At) Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
Qed.

Import QabU Qpp Qh5.

 
Theorem witness_source_keep input ctxt s0 k en last lower nib rv(hp bs arr:word 64)(floor:N)(b0:state 64 HostMemory.HostMemory)(sources:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
(forall b len,sources b len ->lo<=w2n b /\w2n b+len<=w2n hp) ->
owns_kept(sources)b0 en ->owns_kept(sources)b0 last.
Proof.
intros D start At Nib lo L F I U P Hp Hi Run Time Inside Kb.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
intros b len x S(Lo & Up);destruct(Inside b len S)as(Lb & Ub).
rewrite <-(Kb b len x S(conj Lo Up)).
apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia) Nib);unfold lo in *;try assumption;lia.
Qed.
End Qdmp.

Module Qdmq.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qadc.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QabU QcSt Qhy Qdu.

Import Qdmo Qdmp Qpp Qh5 Qad.

 
Theorem witness_triple input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)
(b0:state 64 HostMemory.HostMemory)(hp:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
runtime_tables_owning en bs tx msg fence first ext ->owns_kept(sources)b0 en ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
(forall b1 m,sources b1 m ->lo<=w2n b1 /\w2n b1+m<=w2n hp) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning last bs tx msg fence first ext /\owns_kept(sources)b0 last.
Proof.
intros owns ext D start At Nib lo L F I U P SlabEn ExtEn Kb Hp Hi Inside Run Time.
pose proof(registered_scan_with_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Ie Run Time)as Ord.
assert(Pre:ext(n2w 88)(w2n bs+80-88))by(left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(account_witness_slab after_block_read input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)nib rv ext fence0 len0
(or_introl eq_refl)Pre D At Nib L F I U P(conj ExtEn(proj2 SlabEn))Run Time)as WS.
split;[exact(conj(proj1 Ord)(proj2 WS))|split;[exact(proj1 WS)|]].
exact(witness_source_keep input ctxt s0 k en last lower nib rv hp bs arr floor b0 sources D At Nib L F I U P Hp Hi Run Time Inside Kb).
Qed.
End Qdmq.

Module QczQ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QaEm Qhw Qb6.
Import SourceSemantics Parameters.
Import QabU QaMs QKy QcJ QbF Qcb Qap Qak.
Import Qep Q1p QbB7 QaEm QaVt QMS Qhw.
Import QbyB QbB8 QPr.

Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qdl QaD QcF QG Qcr.
Import Qdi QdP Qb9.
Import QdA.
Import Qav Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qgr Qc4 QcV QdN Qac.
Import QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import QbT QeM Qdq.
Import QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaH Qas Qbl QnR QnW Qn6.
Import Qep QbPS.
Import QPr Qbi QbK QaJ QU QY QZ Qbw Qbe.
Import QbGT QbyB QczO Qcmn QczP QoC Qaz.
Import Qb2 Qe2 Qaw Qbd.

 

Import Qdmn Qdmq QbWw QE2 Qhy Qdu Qpp Qh5 Qad QaQ.

 
Lemma triple_frame {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns ext:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
state_frame v=state_frame u ->
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning u bs tx msg fence first ext /\owns_kept(sources)b0 u ->
registered_scan_with v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning v bs tx msg fence first ext /\owns_kept(sources)b0 v.
Proof.
intros E(Sl & Ex & Kb);split;[exact(registered_scan_slab_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Sl)|split;[exact(runtime_tables_frame u v bs tx msg fence first ext E Ex)|]].
intros b1 m a S C;change(memory(state_frame v)a=memory b0 a);rewrite E;exact(Kb b1 m a S C).
Qed.

 
Theorem prior_account_triple input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\runtime_tables_owning s bs tx msg fence first ext /\owns_kept(sources)b0 s ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
(forall b1 m,sources b1 m ->lo<=w2n b1) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\runtime_tables_owning t bs tx msg fence first ext /\owns_kept(sources)b0 t.
Proof.
intros owns ext D start Root At Nib lo L F I U P Tri Arg Slot Row SegLo Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(triple_frame s t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Eq Tri).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(triple_frame s en b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Entry Tri)as(SlE & ExE & KbE).
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(read_mark_triple en fin b0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv fence0 len0 sources Me SlE ExE KbE In SlotE RowE Exec)as(SlF & ExF & KbF).
pose proof(triple_frame fin before b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Next(conj SlF(conj ExF KbF)))as(SlB & ExB & KbB).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof ExB as(hb & _ & _ & _ & Hb & _ & Hmax & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BoundsB).
assert(Inside:forall b1 m,sources b1 m ->lo<=w2n b1 /\w2n b1+m<=w2n hb).
{ intros b1 m S;split;[exact(SegLo b1 m S)|exact(proj2(proj2(BoundsB b1 m(or_intror S))))]. }
destruct(witness_triple input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret fence0 len0 sources b0 hb
D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P SlB ExB KbB Hb Hmax Inside RunW ltac:(lia))as(SlL & ExL & KbL).
exact(triple_frame last t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Exit(conj SlL(conj ExL KbL))).
Qed.
End QczQ.

Module QcSu.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaEj Qcw QhU Qn6 QgA QanE Qb1R QNQ QiP Qdf QF9 Qjd Qva QfF Qef Qdu QgX QaiY.

Import QaZe QbW QoC Qaz.

 
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s hp r) ->(forall r,List.In r old ->instance_ready t top r) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(bound_instance_list_unique t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.

 
Import QbhX Qhy Qdu.

 
Theorem registered_account_index_allocation_slab {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
Tables s ->index_message_separation s msg ->rows_at_base s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t /\rows_at_base t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Disjoint Run)as(Final & MsgWords & WarmWords).
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=directory_read_piece s hp dir parts records zones).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/pieces b k \/(b=packet /\k=bytes)).
assert(PacketRange:88<=w2n packet /\24<=bytes /\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(r & I & S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S).
- exact(directory_piece_bounds s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [[A|[P|(-> & ->)]]|S] Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov & Rows & Lists).
exact(catalog_pieces_apart s hp dir parts records zones q m (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(more:=external_regions parts hp top).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> & _)];[exact P|left;exact P]).
assert(Ret:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more records zones b k).
{ intros b k ((p & n0 & P & L & U) & Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Dt:catalog_directory t top dir more records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts more records zones Dir (path_mapped _ _ _ _ M Root) Dom Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(allocation,s) C (proj2 fill_preserves_account_directory) _ _ Run) _).
intros b k P a Cell;apply(Words b k a (or_intror(or_introl P)) Cell).
destruct Regions as(_ & _ & _ & (Cov & Rows & Lists) & _).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(OwnBuf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a (or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg))))) Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold contained_word in Cell;[right|left];lia. }
assert(Fb:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a (or_introl(or_introl(conj eq_refl eq_refl))));unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Cell);unfold contained_word in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->reusable_instance_ready s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
assert(HeatT:catalog_warm_rows t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+ destruct(WarmReady r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+ intros b k Seg;apply Ret;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(replace_arrays index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- exact(runtime_group_data_frame s t hp top _ _ G (proj1 Span) Dom Byte (fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:instance_ready s hp r).
{ apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Ft;unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte (RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m (or_introl(or_introl O)) Seg).
- intros b k q m O Seg;exact(Kept b k q m (or_intror O) Seg).
- exact(catalog_relocated_table s t hp top dir parts records zones index (replace_arrays index arrays) Dir Safe New eq_refl Origin).
- destruct Regions as(B & T & X & S & K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(conj(Ret _ _ Packet)HeatT)(Ret _ _ SlabE)).
Qed.
End QcSu.

Module QcSv.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qbvn.

Import QcwD QHK Qpp Qad.

 
Theorem allocation_ext_runtime {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->runtime_tables_owning s bs tx msg fence first(fun b k=>owns b k \/X b k) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp,heap_ptr_at s hp ->exists top,heap_ptr_at t top /\w2n hp<=w2n top) ->
runtime_tables_owning t bs tx msg fence first(fun b k=>owns b k \/X b k).
Proof.
intros owns M Base Root Low Before Hi Align KB Init Sep Ext Run Grow.
destruct(registered_allocation_runtime_with_words initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv
M Base Root Low Before Hi Align KB Init Sep Run)as(Words & Rt & _).
pose proof Ext as(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & BsS & TsS & _).
destruct(runtime_group_snapshot s bs tx msg fence first h _ Ext H)as(old & fresh & warm & Bl & Tr & Wa & Gr & Rec).
destruct(Grow h H)as(top & Ht & Le).
pose proof Rt as(h2 & _ & _ & _ & H2 & Al2 & Max2 & _ & _ & _ & _ & _ & BsT & TsT & _).
unfold heap_ptr_at in Ht,H2;rewrite Ht in H2;injection H2 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Rec t top Ht Al2(conj Le Max2));[rewrite BsT,BsS;reflexivity|rewrite TsT,TsS;reflexivity|exact Dom|exact Byte|].
intros a C;apply(Words h old fresh warm H Bl Tr Wa);[|exact C].
split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & A);split;[exact R|intros b k c m O S;exact(A b k c m(or_introl O)S)].
Qed.
End QcSv.

Module QcSw.
Import Base Classical.
Import words.
Import panSem.
Import QjX QdH Qd7 Qds Qcw QgA Qas Qad Qac QiB QSq.

Open Scope N_scope.

Import finite_map.
Import Qby QiM QiP.
Import Qpx QgA Qd7 QaH QaQ Qcn QaR Qa2 QaJ Qar Qbj Qad Qae QbT Qbd Q8b Qa3 QY.

Import QrN QjX QanE Qpp Qam QdC.

 
Theorem index_seed_apart {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,storage_iterator_segments sources b len ->ceiling<=w2n b) ->
exists hp index,heap_ptr_at s hp /\FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\instance_ready s hp index /\apart_from(with_builder_buffer(storage_iterator_segments sources)buf)index.
Proof.
intros(hp & segments & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SepI & Floor & FB & Regions & Reads)Above.
exists hp,index;split;[exact H|split;[exact Name|split;[exact Width|split;[exact Ready|]]]].
intros b len c k[Sg|Sb]Seg.
- pose proof(proj2 Reads index Name Ready c k Seg);pose proof(Above b len Sg);unfold segment_apart;lia.
- exact(Scratch b len c k Sb Seg).
Qed.
End QcSw.

Module QaJV.
Import Base Classical.
Import words.
Import panSem.
Import QjX QdH Qd7 Qds Qcw QgA Qas Qad Qac QiB QSq.

Open Scope N_scope.

Import finite_map.
Import Qby QiM QiP.
Import Qpx QgA Qd7 QaH QaQ Qcn QaR Qa2 QaJ Qar Qbj Qae QbT Qbd Q8b Qa3 QY.

Import QrN QjX QanE Qpp Qam.

Import QcSw QVt QbK QbW QdC Qad.

 
Definition index_apart_kai {F}(s:state 64 F)(segs:word 64->N->Prop)(buf:word 64):=
forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
apart_from(with_builder_buffer segs buf)r.

Lemma kai_origin {F}(s t:state 64 F)segs buf:
builder_index_origin s t ->index_apart_kai s segs buf ->index_apart_kai t segs buf.
Proof. intros O K h r H R N;destruct(O h r H R N)as(hp & Hs & Rs & Ns);exact(K hp r Hs Rs Ns). Qed.

 
Lemma same_index_origin {F}(s t:state 64 F)hp top ix:
heap_ptr_at s hp ->instance_ready s hp ix ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
heap_ptr_at t top ->instance_ready t top ix ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->
builder_index_origin s t.
Proof.
intros H R N Ht Rt Nt h q P Rq Nq.
assert(A:table_address q=table_address ix)by(rewrite Nt in Nq;injection Nq as E;symmetry;exact E).
assert(E:q=ix)by exact(reusable_address_unique t h top q ix(fresh_instance_is_reusable t h q Rq)(fresh_instance_is_reusable t top ix Rt)A).
subst q;exists hp;exact(conj H(conj R N)).
Qed.

 
Lemma kai_seed {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,storage_iterator_segments sources b len ->ceiling<=w2n b) ->
index_apart_kai s(storage_iterator_segments sources)buf.
Proof.
intros C Above h r Hh Rr Nr.
destruct(index_seed_apart s bs pl rows n bo arr tx log buf cell directory floor ceiling sources C Above)as(hp & ix & H & N & _ & R & Ap).
assert(h=hp)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:table_address r=table_address ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(reusable_address_unique s hp hp r ix(fresh_instance_is_reusable s hp r Rr)(fresh_instance_is_reusable s hp ix R)A).
subst r;exact Ap.
Qed.
End QaJV.

Module QcSx.
Import Base Classical.
Import words.
Import panSem.
Import QjX QdH Qd7 Qds Qcw QgA Qas Qad Qac QiB QSq.

Open Scope N_scope.

Import finite_map.
Import Qby QiM QiP.
Import Qpx QgA Qd7 QaH QaQ Qcn QaR Qa2 QaJ Qar Qbj Qae QbT Qbd Q8b Qa3 QY.

Import QrN QjX QanE Qpp Qam.

Import QcSw QVt QbK QbW QdC Qad.

Import QaJV.

 
Lemma kai_unique {F}(t:state 64 F)(segs:word 64->N->Prop)(buf:word 64)top ix:
heap_ptr_at t top ->instance_ready t top ix ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->
apart_from(with_builder_buffer segs buf)ix ->index_apart_kai t segs buf.
Proof.
intros H R N Ap h r Hh Rr Nr.
assert(h=top)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:table_address r=table_address ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(reusable_address_unique t top top r ix(fresh_instance_is_reusable t top r Rr)(fresh_instance_is_reusable t top ix R)A).
subst r;exact Ap.
Qed.
End QcSx.

Module QcSy.
Import QanE.
Import Qas.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import QCf QbW Qby QiM.
Import QgA Qvc.
Import QadJ QdI QaQ Qaw QaH Qas Qbl QnR QnW Qn6.
Import Qbi Qbe QanE Qrm QG QPr QZ Qac Qab.
Import Qdh QkL Qep Qah QHK.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaEj Qcw QhU Qn6 QgA QanE Qb1R QNQ QiP Qdf QF9 Qjd Qva QfF Qef QgX QaiY.

Import QaZe QbW QoC Qaz.

Import QbhX Qhy Qdu.


Import QcSu QcSv QcxY QaJV QcSx Qpp Qh5 QdC.
 
Theorem allocation_carry {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
let segs:=sources in
let ext:=fun p k=>owns p k \/ segs p k in
Tables s ->index_message_separation s msg ->rows_at_base s bs arr ->
runtime_tables_owning s bs tx msg fence first ext ->owns_kept segs b0 s ->
index_apart_kai s segs buf ->(forall p k,segs p k ->w2n buf+64<=w2n p) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
Tables t /\rows_at_base t bs arr /\runtime_tables_owning t bs tx msg fence first ext /\
owns_kept segs b0 t /\index_apart_kai t segs buf.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB segs ext Init Sep R0 Ex Keep Kai Above Run.
destruct(registered_account_index_allocation_slab initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv fence0 len0 M Base Root Low Before Hi Align KB Init Sep R0 Run)as(Final & Rows).
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Init)as Plain.
pose proof Plain as(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & SX & Name & Width & Order & Ready & _).
pose proof Ex as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
assert(h=hp)by(unfold heap_ptr_at in Ph,H;rewrite H in Ph;now injection Ph);subst h.
assert(Range:forall p n,with_builder_buffer segs buf p n ->88<=w2n p /\24<=n /\w2n p+n<=w2n hp).
{ intros p len [S|(-> & ->)];[exact(Bounds p len (or_intror S))|unfold sourceBase in Low;lia]. }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv segs M Base Root H Al ltac:(lia) Max Width Ready
(Kai hp ix H Ready Name) Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Ap & Origin & Words).
pose proof(proj1 Span)as Grow.
assert(Kt:owns_kept segs b0 t).
{ intros b len a S C;pose proof(Above b len S);destruct C as(Lo & End).
rewrite(Words b len a S(conj Lo End)ltac:(right;lia));exact(Keep b len a S(conj Lo End)). }
refine(conj Final(conj Rows(conj _(conj Kt _)))).
- apply(allocation_ext_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv segs M Base Root Low Before Hi Align KB Plain Sep Ex Run).
intros p P;unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-;exists top;auto.
- refine(kai_unique t segs buf top (replace_arrays ix arrays) Ptr New _ Ap).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
Qed.
End QcSy.

Module QuA.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuM QeM Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrg QbI QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnn.
Open Scope N_scope.
Import QQk QgA QiP QfF QNQ Qd7 Qcw QiM Qby QbW Qxy.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QYL QqG QaQ QaH Qaw QuW QQD QbK QbW Qbl QBA Qio QkL Qdu QdH.
Import Qve QHX QXY.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QYM Qn6 QaAO.
Import QaiJ QMS QjZ Qou Qve Qh2 Qac QaJ QU.
Import QaEm Qhw Qb6.
Import SourceSemantics Parameters.
Import QabU QaMs QKy QcJ QbF Qcb Qap Qak Qai QaY.
Import QaUB QFW Qrm.
Import alignment.
Import QaZe QbGS Qav.

Import Qa3h QcbN QbhX QoC Qaz.

Import Qrt Qa6V QbGT.
Import QVs Qb2g QbW QbK QVt QbQa Qhy Quj QYk Qbvs Qep Q1p.
Import QauP Qb2h QxQ.
Import Qayt QFY Qvh QazW QaEn QHE Qtx QbE Qcaf.
Import Qjd Qbb1 Qh5 Qcg QbR Qcx Qay Qgh QgV Qhw Qkq Qe3 Qfg QanE QdC.

Import QczQ QcSy QaJV Qpp Qdu.

Definition source_carry {F}(b0 u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 (sources:word 64->N->Prop) :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let segs:=sources in
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning u bs tx msg fence first(fun b k=>owns b k \/ segs b k) /\
owns_kept segs b0 u /\ index_apart_kai u segs buf.

Lemma source_carry_frame {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 (sources:word 64->N->Prop):
state_frame v=state_frame u ->
source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
source_carry b0 v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros E (S & Ex & K & A).
destruct(triple_frame u v b0 bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ _ fence0 len0 sources E (conj S(conj Ex K)))as(Sv & Ev & Kv).
exact(conj Sv(conj Ev(conj Kv(kai_origin _ _ _ _ (builder_index_origin_frame u v E) A)))).
Qed.

Theorem miss_carry input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop) prefix (fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation s msg ->
rows_at_base s bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(index_separation_same_frame m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(initialized_prior_account_rows input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia)(represented_rows_frame s g bs _ En R0)K88 KBo BoArr)as(RowsM & XM).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

destruct(source_carry_frame s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl & Ex & Ke & Ka).
destruct(prior_account_triple input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (conj Sl(conj Ex Ke)) Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia) Read ltac:(lia))as(Sm & Em & Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(kai_origin _ _ _ _ Origin Ka)))).
destruct(source_carry_frame m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA & Ea & Ka0 & Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M
(declaration_base _ _ _ D) AR B Low Hi Align Key SlA Sa (represented_rows_frame m a bs _ After RowsM) Ea Ka0 Ka1 Above Alloc)
as(Sz & _ & Ez & Kz & Iz).
exact(source_carry_frame z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit (conj Sz(conj Ez(conj Kz Iz)))).
Qed.
End QuA.

Module QbmO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QmJ Ql9 Qq9 QaIM QbfT Qas Qid QY Qah Qbl QZ QbT Qrt QQ Qbd QJ Qam Qar Qlf Qh5 QbY QaX.
Open Scope N_scope.
Import alignment.

Import Parameters.

Lemma scan_data_above_payload {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept X s t ->(forall a,w2n pl+64<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early (PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold gas_cell in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold gas_cell;rewrite Early;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _ (conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P & E)|A].
+ unfold contained_word in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Definition scan_input_words (pl bs a:word 64):=w2n pl+64<=w2n a /\w2n a+8<=w2n bs.

Lemma scan_input_word_owned bs pl rows n bo arr tx log buf fence first packet stop lo a:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n a ->lo<=w2n a ->w2n bs<=w2n buf ->
scan_input_words pl bs a ->index_scan_word owns lo bs arr buf a.
Proof.
intros owns L A B (Start & End);split;[lia|split;[lia|split;[now left|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- unfold owns,add_interval,message_table_regions,plus_tx_record,withdrawal_block_regions.
left;left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Lemma scan_payload_handoff {F}(s t:state 64 F)bs pl msg X tx:
scan_payload s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
index_scan_observations s t tx (scan_input_words pl bs) ->
(forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->scan_cache_data s ws bs pl msg X item ->owns_kept(scan_high_arrays msg item)s t) ->
scan_payload t t bs pl msg X.
Proof.
intros(L & ws & item & W & Data) Dom Byte G (_ & Keep) Fields.
split;[exact L|exists ws,item;split;[now rewrite G|]].
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>High b len J)).
refine(scan_data_above_payload s t ws bs pl msg _ item L Dom Byte (Fields ws item W Data)
(fun a A E=>Keep a(conj A E)) (scan_data_extend s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.

Lemma payload_at_tail {F}(s t:state 64 F)bs pl msg X tx:
mapped s ->reached builder_incorporation_call s storage_outer_tail t ->
scan_payload s s bs pl msg X ->memaddrs t=memaddrs s ->be t=be s ->
index_scan_observations s t tx (scan_input_words pl bs) ->
(forall ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data s ws bs pl msg X item ->owns_kept(scan_high_arrays msg item)s t) ->
scan_payload t t bs pl msg X.
Proof.
intros M At Payload D B Obs Fields.
refine(scan_payload_handoff s t bs pl msg X tx Payload D B _ Obs Fields).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) builder_incorporation_call s _ _ (proj1 M)
ltac:(vm_compute;reflexivity) At)).
Qed.
End QbmO.

Module QbhY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbO QkL QaQ QN Qad.
Open Scope N_scope.
Import Ast.
Import Qiz Qq9 Ql9 QbfT QuA Qh5 Qar Qby QaJV QdC Qaw Qbl Qas.
Local Opaque guestAst guest_table.

Definition initial_scan_cache {F}(s:state 64 F)bs pl tx msg fence first X:=
88<=w2n pl /\exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item).

Definition account_ceiling {F}(s:state 64 F)(fence:word 64):=
forall h ix,heap_ptr_at s h ->instance_ready s h ix ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
forall p k,instance_segments ix p k ->w2n p+k<=w2n fence.

Lemma carry_cache_arrays {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 X R (Used:Prop):
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 R ->
account_ceiling s fence ->(forall hp,heap_ptr_at s hp ->w2n hp<=w2n fence+len0) ->
(Used ->initial_scan_cache s bs pl tx msg fence first X) ->
exists Y:word 64->N->Prop,
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 (fun b len=>R b len \/Y b len) /\
(forall p k,Y p k ->w2n fence<=w2n p /\w2n p+k<=w2n fence+len0) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\Y=scan_high_arrays msg item).
Proof.
intros (Slab & RT & Keep & Kai) Ceiling Limit Seed.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Choose:exists Y:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first Y /\
(forall p k,Y p k ->w2n msg+176<=w2n p) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\Y=scan_high_arrays msg item)).
{ destruct(classic Used)as[A|No].
- destruct(Seed A)as(_ & ws & item & W & Data & Live).
exists(scan_high_arrays msg item);split;[exact Live|split;[intros p k J;exact(proj2 J)|]].
intros _;exists ws,item;auto.
- exists(fun _ _=>False);split;[exact(runtime_subset s bs tx msg fence first (fun _ _=>False) _ RT ltac:(intros p k C;contradiction))|].
split;[intros p k C;contradiction|contradiction]. }
destruct Choose as(Y & Live & Start & Bind).
pose proof Live as(h & os & fs & ws & H & _ & _ & _ & _ & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exists Y;split;[|split;[|exact Bind]].
- refine(conj Slab(conj(runtime_combine s bs tx msg fence first owns R Y RT Live)(conj(fun _ _ _ _ _=>eq_refl)_))).
intros hp ix P Ready Named b len c k [[S|Z]|B] J.
+ exact(Kai hp ix P Ready Named b len c k(or_introl S)J).
+ right;pose proof(Ceiling hp ix P Ready Named c k J);pose proof(Start b len Z);lia.
+ exact(Kai hp ix P Ready Named b len c k(or_intror B)J).
- intros p k Z;pose proof(Start p k Z);pose proof(Bounds p k Z);pose proof(Limit h H);lia.
Qed.

Import Qac QqI Qab7 QbK QbW QrN QbmO Qrt.

Lemma initial_cache_enter {F}(s t:state 64 F)bs pl tx msg fence first X:
state_frame t=state_frame s ->initial_scan_cache s bs pl tx msg fence first X ->
initial_scan_cache t bs pl tx msg fence first X.
Proof.
intros E (L & ws & item & W & Data & RT).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F) E).
split;[exact L|exists ws,item;split;[now rewrite G|]].
split;[exact(scan_data_frame s t ws bs pl msg X item L E Data)|].
refine(runtime_tables_heap_frame s t bs tx msg fence first _ RT (f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E) _ _).
- intros k _;now rewrite G.
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.

Lemma account_ceiling_entry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence:
state_frame t=state_frame s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
account_ceiling t fence.
Proof.
intros E (hp & segments & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SepI & Floor & FB & Regions & Reads)
h ix P R N.
rewrite(f_equal (@globals 64 F) E:globals t=globals s),Name in N;injection N as A.
assert(ix=index)by exact(reusable_address_unique s h hp ix index
(fresh_instance_is_reusable _ _ _(Qab7.ready_frame t s h ix (eq_sym E)R))
(fresh_instance_is_reusable _ _ _ Ready)(eq_sym A)).
subst ix;exact(proj2 Reads index Name Ready).
Qed.

Import QaIM QQ QJ Qid QbY Qah Qlf.
Lemma scan_arrays_after_accounts {F}(s t:state 64 F)bs pl tx msg X ws item:
mapped s ->reached builder_incorporation_call s storage_outer_tail t ->
88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data s ws bs pl msg X item ->memaddrs t=memaddrs s ->be t=be s ->
index_scan_observations s t tx (scan_input_words pl bs) ->
owns_kept(scan_high_arrays msg item)s t ->scan_payload t t bs pl msg X.
Proof.
intros M At L W Data Dom Byte (_ & Keep) High.
split;[exact L|exists ws,item;split].
- rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) builder_incorporation_call s _ _ (proj1 M)
ltac:(vm_compute;reflexivity) At));exact W.
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>InX b len J)).
exact(scan_data_above_payload s t ws bs pl msg _ item L Dom Byte High
(fun a A E=>Keep a(conj A E))(scan_data_extend s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
End QbhY.

Module QcbO.
Import list.
Import pan_commonProps.
Import QHK Qdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QajB Qam QaD Qad QZ Qar QaG QbA QbY QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaqO QanD Q94 Qao8 QRb Qam0 Qao7 Qdu Qcw Qd7 QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Open Scope N_scope.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QaD QdH QaiY Qdu Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QY QbW Qbd.
Import Qnz QPr Qat2 Qarg.
Import Qaux Qap0 QIF QfF QiB Q94.
Import QgX QF9 Qaso Qao9 Qid Qby QarH Qho Qds.
Import Qn6 QawK Qaw QiP.
Import QdI QMS Qatg Qaxu Qkj QgS Qa9 QdK QeT.
Import Qatv QaFD Qep Q1p.
Import Qhy Quj.
Import QapK.
Import QVs QaDO.
Import QauP QaFE.
Import Qp0 Qall QNf QJM Qaj.
Import QaX.
Import Qd4 Qb8 Qbmw Q1R QYk Qah Qtj QaIB.
Import QbdC.
Import Qbi Qbl QbT Qas Qbpq QiM QbmM Qe2.
Import QbaE Q4V Qbvn.
Import Qjd Qve Qbps.

Import QaDU QxQ Qdh Qar Qam Qh5 QZ.

 
Lemma lookup_cells_apart_packet {F}(s:state 64 F)bs tx msg(owns:word 64->N->Prop)(packet:word 64)(len:N):
owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->
covers_runtime_lookup s bs tx msg owns(fun b n=>segment_apart b n packet 96).
Proof.
intros Own Len Bs Tx Msg hp old fresh warm _ _ _ _(Ready & _) a Cell.
destruct Cell as[C|[C|[C|(r & b & k & I & S & W)]]].
- exists bs,80;split;[unfold segment_apart;lia|exact C].
- exists tx,72;split;[unfold segment_apart;lia|exact C].
- exists msg,176;split;[unfold segment_apart;lia|exact C].
- exists b,k;split;[|exact W].
destruct(Ready r I)as(_ & Ap);specialize(Ap packet len b k Own S);unfold segment_apart in *;lia.
Qed.

 
Theorem publish_outer_words {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):
runtime_tables_owning tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->
w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
transaction_outer_words tailfin before tx.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Keep.
apply(transaction_outer_from_workspace tailfin before bs tx msg fence first owns _ Tables
(lookup_cells_apart_packet tailfin bs tx msg owns packet len Own Len Bs Tx Msg)).
intros b n a Ap(Lo & Hi);apply Keep;intros i Li E;subst a.
rewrite frame_slot_offset in Lo,Hi by lia;unfold segment_apart in Ap;lia.
Qed.
End QcbO.

Module QaX5.
Import list.
Import pan_commonProps.
Import QHK Qdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QajB Qam QaD Qad QZ Qar QaG QbA QbY QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaqO QanD Q94 Qao8 QRb Qam0 Qao7 Qdu Qcw Qd7 QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Open Scope N_scope.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QaD QdH QaiY Qdu Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QY QbW Qbd.
Import Qnz QPr Qat2 Qarg.
Import Qaux Qap0 QIF QfF QiB Q94.
Import QgX QF9 Qaso Qao9 Qid Qby QarH Qho Qds.
Import Qn6 QawK Qaw QiP.
Import QdI QMS Qatg Qaxu Qkj QgS Qa9 QdK QeT.
Import Qatv QaFD Qep Q1p.
Import Qhy Quj.
Import QapK.
Import QVs QaDO.
Import QauP QaFE.
Import Qp0 Qall QNf QJM Qaj.
Import QaX.
Import Qd4 Qb8 Qbmw Q1R QYk Qah Qtj QaIB.
Import QbdC.
Import Qbi Qbl QbT Qas Qbpq QiM QbmM Qe2.
Import QbaE Q4V Qbvn.
Import Qjd Qve Qbps.

Import QaDU QxQ Qdh Qar Qam Qh5 QZ.

Import QcbO QHK Qad.

 
Theorem publish_runtime_tables {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):
runtime_tables_owning tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->
w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals tailfin)(strlit "heap_ptr") ->
FLOOKUP(globals before)(strlit "bs")=FLOOKUP(globals tailfin)(strlit "bs") ->
FLOOKUP(globals before)(strlit "ts")=FLOOKUP(globals tailfin)(strlit "ts") ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
runtime_tables_owning before bs tx msg fence first owns.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Kh Kbs Kts Dom Byte Keep.
pose proof Tables as(h & os & fs & ws & H & Ah & Hi & _).
destruct(runtime_group_snapshot tailfin bs tx msg fence first h owns Tables H)as(old & fresh & warm & Bl & Tr & Wa & G & Rec).
assert(Hb:heap_ptr_at before h)by(unfold heap_ptr_at in *;rewrite Kh;exact H).
apply(Rec before h Hb Ah(conj(N.le_refl _)Hi)Kbs Kts Dom Byte).
intros a C;destruct(lookup_cells_apart_packet tailfin bs tx msg owns packet len Own Len Bs Tx Msg h old fresh warm H Bl Tr Wa G a C)as(b & k & Ap & W).
apply Keep;intros i Li E;subst a;destruct W as(Lo & Up);rewrite frame_slot_offset in Lo,Up by lia;unfold segment_apart in Ap;lia.
Qed.
End QaX5.

Module Qbj9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QkG QhR Qiz Ql9 Qq9 QaIM QbhY Q8E Qas QT Qah Qbl QV0 QZ QQ QaX5 Qyu Qaf QJ QeA QaQ Qam Qlf QbA Qad QaX.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Definition scan_exit_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet :=
exists ws item kb,w2n pl+64<=w2n ws /\cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed s ws bs /\cache_locations pl bs msg item /\
forall b len,scan_high_arrays msg item b len ->segment_apart b len packet 96.

Lemma publish_scan_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet (stop dir:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning s bs tx msg fence first owns ->
88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
scan_exit_cache s bs pl rows n bo arr tx log buf msg fence first packet ->
initial_scan_cache t bs pl tx msg fence first (first_beacon_physical_regions t dir buf packet).
Proof.
intros owns RT L B Packet End D Byte Keep Keys World
(ws & item & kb & PW & (Live & _ & _ & hp & old & fresh & warm & Layout & Away) & Placed & Loc & Gap).
pose proof Live as(h & Ptr & _ & _ & _ & W & Slot & Width & Older & Ready).
destruct Layout as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Wa & G & ND & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
assert(Bounds:forall b len,scan_high_arrays msg item b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Ready as(Base & _ & Wide & R).
intros b len (J & _);exact(table_contents_segments s hp _ _ _ _ R Base Wide b len J). }
assert(RH:runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item)).
{ exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|exact(conj ND Bounds)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b len c k (J & _) C;exact(Away r I b len c k(or_intror J)C). }
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
assert(RU:=runtime_combine s bs tx msg fence first owns (fun _ _=>False) (scan_high_arrays msg item)
(runtime_subset s bs tx msg fence first (fun p k=>owns p k \/False) _ RT ltac:(intros b k [J|[]];exact J)) RH).
pose proof(publish_runtime_tables s t bs tx msg fence first _ packet (w2n stop-w2n packet) RU
(or_introl(or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) Packet Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto))
(Keys (strlit "ts") ltac:(cbn;tauto)) D Byte Keep)as After.
split;[exact L|exists ws,item;split;[now rewrite World|split]].
- assert(Data:scan_cache_data s ws bs pl msg (scan_high_arrays msg item) item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ hp Ready)(conj Loc(fun _ _ J=>J)))))))). }
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) _ item _ _).
+ refine(scan_cache_data_kept s t ws bs pl msg _ item L D Byte _ _ Data).
* intros b len a J C;apply Keep;intros i I E;subst a.
pose proof(Gap b len J)as Apart;unfold contained_word in C;unfold segment_apart in Apart.
rewrite frame_slot_offset in C by lia;lia.
* intros a _ E;apply Keep;intros i I Eq;subst a;rewrite frame_slot_offset in E by lia;lia.
+ intros b len J _;destruct(Bounds b len J)as(Start & Size & Top).
left;refine(conj Start(conj Size(conj _ (conj(Gap b len J)_)))).
* intros q Q;unfold heap_ptr_at in Q,H;rewrite Keys in Q by(cbn;tauto);rewrite H in Q;injection Q as <-;exact Top.
* right;pose proof(proj2 J);lia.
- exact(runtime_subset t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma publish_world_key {F}(sys after tailfin before:state 64 F) child:
mapped sys ->reached sys_body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached sys_body sys system_incorporate_then_mark before ->
FLOOKUP(globals before)(strlit "ws")=FLOOKUP(globals tailfin)(strlit "ws").
Proof.
intros M At Child Tail.
destruct(reached_keeps_key _ _ (proj1 decoder_keeps_ws) sys_body sys _ _ (proj1 M)
ltac:(vm_compute;reflexivity) At)as(Safe & Key).
rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws)(process_child_tail,after)
(path_code _ _ (proj1 M) _ _ At) Safe _ _ Child);cbn [snd];rewrite Key.
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) sys_body sys _ _ (proj1 M)
ltac:(vm_compute;reflexivity) Tail)).
Qed.
End Qbj9.

Module Qdmr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw QkG QhR Qiz Ql9 Qq9 QaIM QbhY Q8E Qas QT Qah Qbl QV0 QZ QQ QaX5 Qyu Qaf QJ QeA QaQ Qam Qlf QbA Qad QaX.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Import Qbj9 Q1i QmJ QeO Qah Qu4 QDI Qac QQ QkG Qby.

Lemma scan_exit_root {F}(s t last:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
scan_exit_cache s bs pl rows n bo arr tx log buf msg fence first packet ->
scan_exit_cache last bs pl rows n bo arr tx log buf msg fence first packet.
Proof.
intros M Run E (ws & item & kb & PW & Prefix & Placed & Loc & Gap).
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists ws,item,kb;split;[exact PW|split;[|split;[|exact(conj Loc Gap)]]].
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s last
(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl)) _ _ _ Prefix).
+ exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
+ exact(eq_trans(f_equal (@be 64 F) E)B).
+ intros a _;now rewrite Mem.
- destruct Placed as(lo & hi & L & Forest).
destruct Prefix as((_ & _ & _ & _ & _ & _ & (_ & Slot) & _ & Older & _) & _).
exists lo,hi;split;[exact L|].
refine(cache_bounded_frame s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
Qed.
End Qdmr.

Module QczR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpw QT QboN QaU Qe6 Qbf Qa0 QaO QaB QJ Qac QbN QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Section Resume.
Context {F:Type}.
Definition resumed (p:prog 64)(x t:state 64 F):Prop:=
exists y,evaluate(p,x)=(None,y) /\state_frame y=state_frame t /\clock y=clock t /\
forall name,name=strlit "done" \/name=strlit "go" ->
FLOOKUP(locals y)name=FLOOKUP(locals x)name.

Lemma resume_if g p q x z t:
child_run(If g p q)x q z ->resumed q z t ->resumed(If g p q)x t.
Proof.
intros Edge (y & Eval & Fr & T & Keys).
inversion Edge;subst;exists y;split;[|auto].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_ |- _=>rewrite H end.
cbn;destruct(negb _);congruence.
Qed.

Lemma resume_decl key sh e p x z t:
key<>strlit "done" ->key<>strlit "go" ->
child_run(Dec key sh e p)x p z ->resumed p z t ->resumed(Dec key sh e p)x t.
Proof.
intros D G Edge (y & Eval & Fr & T & Keys).
inversion Edge;subst;exists(leave_local x y key);split.
- rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_ |- _=>rewrite H end.
match goal with |- context[bool_decide ?D]=>rewrite (proj2(bool_decide_spec D)eq_refl) end.
unfold set_var in Eval;now rewrite Eval.
- split;[exact Fr|split;[exact T|]].
intros name I;assert(N:key<>name)by(destruct I as[-> | ->];assumption).
specialize(Keys name I);unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals x)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
rewrite Keys;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
repeat destruct(decide _);congruence.
Qed.

Lemma resume_dispatch (x t:state 64 F):
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,t) ->resumed frame_dispatch_call x t.
Proof.
intros C Run;exists t;split;[exact Run|split;[reflexivity|split;[reflexivity|]]].
intros key I.
destruct(source_work_total statement_steps frame_dispatch_call x)as(k & W).
destruct(frame_fetch_byte x t Run)as(b & B).
destruct(frame_call_execution _ _ _ _ C B Run W)as(z & j & J & [(rv & R & -> & _)|(exn & h & R & Handler & H & _)]).
- reflexivity.
- destruct(discard_returned_grade _ _ _ _ _ Handler H)as(vs & pc & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[-> | ->];reflexivity.
Qed.
End Resume.

Lemma resume_before {F}(x z:state 64 F) p:
child_run(Dec(strlit "done")One(Const(n2w 0))p)x p z ->z=before_selection x.
Proof. intros Edge;inversion Edge;subst;match goal with H:eval _ _=_ |- _=>injection H as <-;reflexivity end. Qed.

Lemma resume_selection {F}(u x y:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->
resumed frame_step_select (before_selection u) y.
Proof.
intros R Code Run.
destruct R as(q & a & Q & A & R);injection Q as <-.
destruct R as(q & b & Q & B & R);injection Q as <-.
assert(a=before_selection u).
{ exact(resume_before _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct R as(q & c & Q & C & R);injection Q as <-.
destruct R as(q & d & Q & D & R);injection Q as <-.
destruct R as(q & e & Q & E & R);injection Q as <-.
destruct R as(q & f & Q & F0 & R);injection Q as <-.
destruct R as(q & g & Q & G & _ & ->);injection Q as <-.
pose proof(resume_dispatch _ _ Code Run)as L0.
pose proof(resume_decl (strlit "err") _ _ _ _ _ y ltac:(discriminate) ltac:(discriminate) G L0)as L1.
pose proof(resume_if _ _ _ _ _ y F0 L1)as L2.
pose proof(resume_decl (strlit "pc") _ _ _ _ _ y ltac:(discriminate) ltac:(discriminate) E L2)as L3.
pose proof(resume_if _ _ _ _ _ y D L3)as L4.
exact(resume_if _ _ _ _ _ y C L4).
Qed.
End QczR.

Module QbvM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeD QaY QczR QT QU Qba QboN QaU Qe6 Qbf QbM Qa0 Qb3 QbB QaS QdL QaO QaB Qaf QJ Qac QadW Qaa QN QG QaF Qaqj QSd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma resume_iteration {F}(u x y:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->
exists z,evaluate(frame_iteration,u)=(None,z) /\state_frame z=state_frame y /\
clock z=clock y /\eval z frame_guard=eval u frame_guard.
Proof.
intros Path Code Call.
destruct(resume_selection u x y Path Code Call)as(v & Step & Frame & T & Keys).
assert(Done:has_word v(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(Keys _ (or_introl eq_refl));apply bind_same. }
assert(Skip:evaluate(frame_finish_select,v)=(None,v)).
{ cbv [frame_finish_select frame_iteration function_body guestFn_run_frames body].
rewrite evaluate_eqn;cbn[evaluate_body].
lazymatch goal with |- context[eval v ?g]=>assert(Off:eval v g=Some(ValWord(n2w 0)))by
(cbn[eval];rewrite Done;reflexivity);rewrite Off end.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false.
rewrite evaluate_eqn;reflexivity. }
exists(leave_local u v(strlit "done"));split.
- change(evaluate(Dec(strlit "done")One(Const(n2w 0))(Seq frame_step_select frame_finish_select),u)=(None,leave_local u v(strlit "done"))).
assert(Both:evaluate(Seq frame_step_select frame_finish_select,before_selection u)=(None,v)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Step;exact Skip. }
rewrite evaluate_eqn;cbn[evaluate_body eval].
unfold before_selection,set_var in Both;rewrite Both;match goal with |- context[bool_decide ?D]=>rewrite (proj2(bool_decide_spec D)eq_refl) end;reflexivity.
- split;[exact Frame|split;[exact T|]].
cbn[frame_guard eval];unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals u)(strlit "done"));rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
rewrite(Keys _ (or_intror eq_refl));cbn[before_selection set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma prefix_trace {F}(head last x:state 64 F) j:
frame_trace (initial_frames head) last j ->Qb3.driver_prefix head x ->
exists k,frame_trace x last k.
Proof.
intros Trace P;induction P as[|a b P IH On Step];[now exists j|].
destruct IH as(k & T);inversion T;subst.
- unfold enters_loop in On.
match goal with H:eval _ frame_guard=_ |- _=>rewrite H in On end;discriminate On.
- match goal with H:frame_trace ?u _ _ |- _=>assert(u=b)by congruence;subst u;eauto end.
Qed.

Theorem system_dispatch_successor {F}(start sys head x y last:state 64 F) rv:
code start=guest_table ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->
exists z,Qb3.driver_prefix head z /\enters_loop frame_guard z=true /\state_frame z=state_frame y /\clock z=clock y.
Proof.
intros C Base Hd Drive At Run.
destruct(recover_relative_route _ _ _ _ system_body start sys x dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & I & R).
destruct(system_iteration_prefix start sys iter C Base I)as(h & pre & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter.
destruct(resume_iteration _ x y R (path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Base (reached_trans _ _ _ _ _ _ Hd At))) Run)
as(z & Step & Frame & T & Guard).
pose proof(prefix_next head pre z Past On Step)as Next.
exists z;split;[exact Next|split;[|auto]].
destruct(source_work_total statement_steps driver head)as(k & Work).
destruct(run_frames_trace _ _ _ _ Drive Work)as(fin & j & Trace & _).
destruct(prefix_trace head fin z j Trace Next)as(cost & Rest).
inversion Rest;subst;try assumption.
destruct(frame_loop_enter pre On)as(w & G & Pos & _).
change(eval(dec_clock pre)frame_guard=Some(ValWord w))in G.
match goal with H:eval _ frame_guard=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.

Lemma successor_above_cut {F}(head z:state 64 F) lower:
lower<=clock(snd(evaluate(driver,head))) ->
Qb3.driver_prefix head z ->enters_loop frame_guard z=true ->lower<clock z.
Proof.
intros Time Prefix On.
destruct(frame_loop_enter z On)as(w & G & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head z Prefix)(while_body_run _ _ _ w G Pos Tick))as Iter.
pose proof(reached_return_time _ _ _ _ Iter)as End.
destruct(evaluate(frame_iteration,dec_clock z))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock z-1)in Le.
change(clock(snd(evaluate(driver,head)))<=clock last)in End;lia.
Qed.
End QbvM.

Module Qbka.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QbrP Qb3 QbM Qbf QbB Qc5 Qe6 QaS Qaf QJ QT QN Qay QMd Qan Qa9 QcM Qb5 Qdb QkV Q1d Qac.
Open Scope N_scope.
Definition finish_header(p:prog 64):bool:=match p with
|If(Cmp NotEqual(Var Local x)(panLang.Const _))(Seq panLang.Skip(Seq(panLang.Call _ f [])_))_ =>
bool_decide(x=strlit "done" /\f=strlit "frame_epilogue")
|_=>false end.
Definition iteration_callees:=Eval vm_compute in call_closure 5000 [](QcM.callees frame_iteration).
Definition iteration_member:=member_name iteration_callees.
Local Example iteration_scope:
forallb(excluded_entry finish_header iteration_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)iteration_member)(functions guestAst)=true /\
excludes_site(fun _=>false)iteration_member frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma no_finish_inside {F} p (s t:state 64 F):
forallb(fun q=>negb(finish_header q))(subs p)=true ->lreach p s frame_finish_select t ->False.
Proof.
intros Check L;pose proof(proj1(forallb_forall _ _)Check _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
Qed.

Theorem reached_finish_selection {F}(head mid:state 64 F):
code head=guest_table ->reached driver head frame_finish_select mid ->
exists x,Qb3.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid).
Proof.
intros C At;destruct(driver_site_split head _ mid At)as[(Bad & _)|[(Bad & _)|[Bad|[(Bad & _)|(x & Past & On & Inside)]]]];try discriminate Bad.
destruct iteration_scope as(Marks & Calls & Safe).
assert(Cx:code(dec_clock x)=guest_table).
{ change(code x=guest_table);clear Inside On At;induction Past as[|a b P IH G E];[exact C|].
exact(eq_trans(evaluate_code_invariant _ _ _ _ E) IH). }
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Marks Calls Safe Cx Inside eq_refl)as L.
change(lreach(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))(dec_clock x)frame_finish_select mid)in L.
apply lreach_dec_inv in L as[(Bad & _)|(v & V & _ & L)];[discriminate Bad|].
change(Some(ValWord(n2w 0))=Some v)in V;injection V as <-.
apply lreach_seq_inv in L as[(Bad & _)|[Wrong|(u & Step & End)]];[discriminate Bad|exfalso;eapply no_finish_inside;[|exact Wrong];vm_compute;reflexivity|].
apply lreach_if_inv in End as[(_ & ->)|(w & Guard & Child)].
- exists x;auto.
- destruct(negb(bool_decide(w=n2w 0)));exfalso;refine(no_finish_inside _ _ _ _ Child);vm_compute;reflexivity.
Qed.
End Qbka.

Module Qdms.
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
Import Qb3 QI0 QJV QjJ.

Lemma frame_trace_supplies_prefix {F}(s x z:state 64 F) j:
frame_trace x z j ->driver_prefix s x ->driver_prefix s z.
Proof.
intros T;induction T;intro P;[exact P|apply IHT;eapply prefix_next;eassumption].
Qed.
End Qdms.

Module QaJW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbvM QjL QT Qg1 QU Qe6 Qbf QbM Qb3 QXp QbB QaS QdL QaO QaB Qbka QJ Qac QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Import QaU Qdms Qu4 QaY QeD Q9k Qc5 QiO Qaf.

Lemma leave_go {F}(s t:state 64 F) k:k<>strlit "go" ->
FLOOKUP(locals(leave_local s t k))(strlit "go")=FLOOKUP(locals t)(strlit "go").
Proof.
intros D;unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals s)k);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
repeat match goal with |- context[decide ?P]=>destruct(decide P);[congruence|] end;reflexivity.
Qed.

Lemma terminal_root_iteration {F}(head last:state 64 F)rv:
code head=guest_table ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
exists x mid ep fin,Qb3.driver_prefix head x /\enters_loop frame_guard x=true /\
clock last<clock x /\state_frame mid=state_frame x /\
evaluate(Qg1.epilogue_call,mid)=(None,ep) /\
evaluate(root_finish,ep)=(None,fin) /\state_frame last=state_frame fin.
Proof.
intros C Run;destruct(source_work_total statement_steps driver head)as(k & Work).
destruct(run_frames_trace _ _ _ _ Run Work)as(z & j & Trace & E & _).
assert(Off:eval z frame_guard=Some(ValWord(n2w 0))).
{ clear E;induction Trace;assumption. }
pose proof(frame_trace_supplies_prefix head (initial_frames head) z j Trace (prefix_entry head))as Past.
clear Trace;inversion Past as[|x v Prefix On Step];subst.
- cbn[frame_guard eval initial_frames set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate Off.
- destruct(frame_loop_enter x On)as(w & Guard & Pos & Cl).
pose proof(buffer_prefix_reached head _ Past)as Here.
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run in Time.
destruct(evaluate(frame_loop,z))as[res final]eqn:Loop;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Loop).
pose proof(evaluate_clock _ _ _ _ Step)as Clock;change(clock z<=clock x-1)in Clock.
assert(Cx:code(dec_clock x)=guest_table)by exact(path_code _ _ C _ _ (buffer_prefix_reached head x Prefix)).
assert(NotGo:FLOOKUP(locals z)(strlit "go")<>FLOOKUP(locals x)(strlit "go")).
{ intros Q;cbn[frame_guard eval]in Off,Guard;rewrite Q,Guard in Off;injection Off as Eq;contradiction. }
destruct(normal_iteration_output (dec_clock x) z Cx Step)as[(mid & fin & Sel & Done & Frame & Finish & Eq)|(pc & u & _ & Call & Eq)].
+ destruct(finish_branches_root mid fin Done Finish)as(ep & _ & Epi & [(_ & Root)|(_ & _ & Arm)]).
* exists x,mid,ep,fin;split;[exact Prefix|split;[exact On|split;[lia|]]].
refine(conj Frame(conj Epi(conj Root _)));rewrite Eq in E;exact E.
* exfalso;apply NotGo;rewrite Eq;unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];rewrite(framed_h_sound (strlit "go") child_arm eq_refl _ _ _ Arm Logic.I),
(framed_h_sound (strlit "go") Qg1.epilogue_call eq_refl _ _ _ Epi Logic.I),
(framed_h_sound (strlit "go") frame_step_select eq_refl _ _ _ Sel Logic.I);
cbn[before_selection set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ exfalso;apply NotGo;rewrite Eq;unfold leave_dispatch.
do 3(rewrite leave_go by discriminate).
rewrite(framed_h_sound (strlit "go") frame_dispatch_call eq_refl _ _ _ Call Logic.I);
cbn[frame_call_state before_selection set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaJW.

Module QbQT.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QayX Qar QeM QcQ QjS QiK QaX Qam QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Q0H QadY QaH QuF.
Import QNq.
Import QqG QbH.
Import QaD QY Qdt.
Import Qve.
Import lemmas.
Import Qbi Qef QZ.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
memaddrs t=memaddrs s ->(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
indexed_row_key t(table_address r)key.
Proof.
intros(Base & Width & Wide & Rep)(i & count & keys & stride & ord & j & C & I & K & S & O & L & ->) Dom Keep.
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Head).
destruct Rep as(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _).
destruct Lay as((_ & _ & _) & _ & _ & Pc & _ & _ & _ & _ & _ & Count & Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as <-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Keep (table_address r) 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia) C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia) K)|split;[exact(Slot 8 _ ltac:(lia) S)|split;[exact(Slot 48 _ ltac:(lia) O)|split;[|reflexivity]]]]]].
rewrite(Keep (array_order(table_arrays_at r)) ((array_capacity(table_arrays_at r)+1)*8) _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));[exact L|]. unfold contained_word,order_slot;rewrite Eq;split;rewrite <-(n2w_w2n i) at 1;rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.


Import panLang.
Import QbY Qid QwW Qbyz.
End QbQT.

Module Qsu.
Import panProps.
Import QaJ.
Import Qam.
Import QY Qad Qef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QajD Qays Qamk QaDN QaIz QaHQ QaHe Qid QwW Qar QaX QaD Qdt Qdw QcQ Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import QaIA Qbyz QadY QaH QaoD QjS.
Import QbQT Qve QbY Q8d QaD.
Import Q3l QavR Qbps QaDU Qaiu QaQ Q4V QaR Qef.
Definition storage_outer_snapshot {F}(s t:state 64 F)tx:=
memaddrs t=memaddrs s /\be t=be s /\transaction_outer_words s t tx.
Lemma storage_outer_snapshot_start {F}(s:state 64 F)tx:storage_outer_snapshot s s tx.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|intros h r R B p n a S W;reflexivity]]]. Qed.
Lemma storage_outer_snapshot_frame {F}(s u v:state 64 F)tx:state_frame v=state_frame u ->storage_outer_snapshot s u tx ->storage_outer_snapshot s v tx.
Proof. intros E (D & B & Field & Keep);split;[exact(eq_trans(f_equal (@memaddrs 64 F)E) D)|split;[exact(eq_trans(f_equal (@be 64 F)E)B)|split]].
- exact(eq_trans(f_equal(fun z=>gas_cell z tx 32)E)Field).
- intros hp src R Slot p n a Seg W;exact(eq_trans(f_equal(fun z=>memory z a)E)(Keep hp src R Slot p n a Seg W)).
Qed.
Lemma storage_outer_snapshot_step {F}(s u v:state 64 F)p res tx:storage_outer_snapshot s u tx ->evaluate(p,u)=(res,v) ->transaction_outer_words u v tx ->storage_outer_snapshot s v tx.
Proof. intros (D & B & O) Run Next;destruct(evaluate_invariants _ _ _ _ Run)as(Dv & _ & Bv & _);exact(conj(eq_trans Dv D)(conj(eq_trans Bv B)(transaction_outer_trans s u v tx O D B Next))). Qed.
Lemma storage_outer_key_between {F}(s u v:state 64 F)bs tx msg fence first owns addr:
runtime_tables_owning s bs tx msg fence first owns ->storage_outer_snapshot s u tx ->storage_outer_snapshot s v tx ->
indexed_transaction_address u tx addr ->indexed_transaction_address v tx addr.
Proof.
intros(hp & os & fs & ws & H & Al & Lim & Block & Tx & Bound & Top & Fit & Bs & Ts & Bl & Tr & Wa & G & _) (Du & Bu & U) (Dv & Bv & V) (tab & Slot & Key).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & J & (Cell & _)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(leaf_table_slot s tx 32(table_address src))in Cell;pose proof(proj2 Cell)as Fld.
assert(tab=table_address src)by(rewrite(proj1 U),Fld in Slot;now injection Slot);subst tab.
pose proof(proj1(proj1 G src Member))as Ready.
exists(table_address src);split;[exact(eq_trans(proj1 V)Fld)|].
apply(Qbps.indexed_row_key_segment_frame u v hp src addr(transaction_outer_ready s u tx hp src U Du Bu Ready Fld) Key (eq_trans Dv(eq_sym Du))).
intros b n a R W;exact(eq_trans(proj2 V hp src Ready Fld b n a R W)(eq_sym(proj2 U hp src Ready Fld b n a R W))).
Qed.
End Qsu.

Module QczS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qays QaDN QaaS Qay QcU QbX QwW Qid QbY Qck Qa0 QAg QPK Qbc QJ QN QT Qaf Qaa QG Qac QU QaHe Qbyz Qve Qad Qef QaX Qar QaD QaIA QadY QaH QaoD QjS QaUw QajD QaHQ QaIz Q3l QavR Qdt Qdw QcQ Qam QY.
Open Scope N_scope.

Lemma reusable_item_returns_indexed_address {F}(s t:state 64 F)hp item index addr value:
reusable_instance_ready s hp item ->has_word s(strlit "t")(table_address item) ->has_word s(strlit "ordinal")index ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct [ValWord(n2w 1);addr;value])),t) ->
exists key,addr=ValWord key /\indexed_row_key s(table_address item)key.
Proof.
intros Ready T I Run;destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)];[change(w2n index<0)in Below;lia|].
destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(storage_item_returns_live_row _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value;exists (array_keys(table_arrays_at item)+leaf*n2w(Qar.table_stride item))%w;split;[exact Key|].
exists index,count,(array_keys(table_arrays_at item)),(n2w(Qar.table_stride item)),(array_order(table_arrays_at item)),leaf.
exact(conj Count(conj Below(conj Keys(conj Stride(conj Order(conj Selected eq_refl)))))).
Qed.
End QczS.

Module QaO4.
Import QaJ.
Import Qam.
Import QY Qad Qef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QajD Qays Qamk QaDN QaIz QaHQ QaHe Qid QwW Qar QaX QaD Qdt Qdw QcQ Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import QaIA Qbyz QadY QaH QaoD QjS.
Import QbQT Qve QbY Q8d QaD.
Import Q3l QavR Qsu QaDU Qaiu QaQ Q4V QaR Qef.
Import QczS.
Definition reusable_item_returns_indexed_address {F}:=@QczS.reusable_item_returns_indexed_address F.

Theorem started_storage_inner_address {F}(initial s scan:state 64 F)bs tx msg fence first owns:
code initial=guest_table ->reached QG.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s builder_storage_scan scan ->runtime_tables_owning s bs tx msg fence first owns ->
storage_outer_snapshot s scan tx ->
exists addr,eval scan(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\indexed_transaction_address scan tx addr.
Proof.
intros Code Root At (hp & os & fs & ws & H & Al & Lim & Block & Tx & Bound & Top & Fit & Bs & Ts & Bl & Tr & Wa & G & _) (D & B & Snapshot).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & J & (Slot & _)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(leaf_table_slot s tx 32(table_address src))in Slot.
pose proof(transaction_outer_ready s scan tx hp src Snapshot D B (proj1(proj1 G src Member))(proj2 Slot))as R.
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(scoped_storage_inner_table_from_outer storage_outer_tail initial s scan storage_outer_scan_scope Code Root At)
as(y & en & done_ & a & ptr & Y & (ls & rt & Call & ->) & Row & Address & Ptr & Frame).
pose proof(captured_storage_outer_table s y tx(table_address src)C Ts Slot Y)as Tab.
destruct(storage_item_call_words y (strlit "outer")(strlit "i")ls rt (table_address src)
(path_code _ _ C _ _ Y) Tab Call)as(i & Arg & Ord).
assert(View:reusable_instance_ready(set_locals ls(dec_clock y))hp src).
{ apply(ready_same_memory scan _ hp src R);[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|exact(f_equal (@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_item_returns_indexed_address _ _ hp src i a ptr View Arg Ord Row)as(addr & -> & Indexed).
exists addr;split;[exact Address|exists(table_address src);split;[exact(eq_trans(proj1 Snapshot)(proj2 Slot))|]].
change(indexed_row_key(state_frame scan)(table_address src)addr);rewrite Frame;exact Indexed.
Qed.
End QaO4.

Module QqW.
Import Qam Qj1 Qb0.
Import QY Qad Qef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QajD Qays Qamk QaDN QaIz QaHQ QaHe Qid QwW Qar QaX QaD Qdt Qdw QcQ Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.

Import QaIA Qbyz QadY QaH QaoD QjS.
Import QbQT Qve QbY Q8d QaD.
Import QaO4 Qsu QaDU Qrh Qht Qd1 QoG Qtc Qaiu QaQ.
Definition storage_iterator_directory {F}(s:state 64 F)tx hp outer sources :=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot s tx 32(table_address outer) /\
truncate_row s hp outer /\owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w (registered_storage_table sources).

Lemma transaction_iterator_directory {F}(s:state 64 F)tx hp log kbuf outer sources:
transaction_storage_directory s tx hp log kbuf outer sources ->storage_iterator_directory s tx hp outer sources.
Proof.
intros(Ts & Slot & _ & _ & _ & _ & _ & _ & (R & _) & T).
exact(conj Ts(conj Slot(conj R T))).
Qed.

Lemma storage_iterator_directory_snapshot {F}(s t:state 64 F)tx hp outer sources:
storage_iterator_directory s tx hp outer sources ->storage_outer_snapshot s t tx ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->storage_iterator_directory t tx hp outer sources.
Proof.
intros(_ & Slot & R & Terminal)(Dom & Byte & Outer)Ts.
pose proof(proj2 Outer hp outer (proj1 R)(proj2 Slot))as Words.
split;[exact Ts|split].
- destruct Slot as(D & Field);split;[rewrite Dom;exact D|exact(eq_trans(proj1 Outer)Field)].
- exact(conj(truncate_row_segments s t hp outer R Dom Byte Words)(owned_terminal_segments s t hp outer _ _ R Dom Words Terminal)).
Qed.
Theorem selected_iterator_directory_row {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:
code initial=guest_table ->reached QG.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s builder_storage_scan scan ->runtime_tables_owning s bs tx msg fence first owns ->
storage_iterator_directory s tx hp outer sources ->storage_outer_snapshot s scan tx ->
has_word scan(strlit "inner")inner ->
exists row,List.In row sources /\table_address row=inner /\table_bytes row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(started_storage_inner_address initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr & Addr & _).
destruct Directory as(Ts & Slot & Row0 & Terminal).
destruct Snap as(Dom & Endian & Kept).
pose proof(proj2 Kept hp outer (proj1 Row0)(proj2 Slot))as Words.
pose proof(truncate_row_segments s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(owned_terminal_segments s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(indexed_values_of_terminals scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(scoped_storage_inner_table_from_outer storage_outer_tail initial s scan storage_outer_scan_scope Code Root At)
as(y & en & done_ & a & ptr & Y & (ls & rt & Call & ->) & Row & Address & Ptr & Frame).
rewrite Addr in Address;injection Address as <-;unfold has_word in Inner;rewrite Inner in Ptr;injection Ptr as <-.
pose proof(captured_storage_outer_table s y tx(table_address outer)C Ts Slot Y)as Tab.
destruct(storage_item_call_words y (strlit "outer")(strlit "i")ls rt (table_address outer)
(path_code _ _ C _ _ Y) Tab Call)as(i & Arg & Ord).
assert(View:reusable_instance_ready(set_locals ls(dec_clock y))hp outer).
{ apply(ready_same_memory scan _ hp outer Ready);[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|exact(f_equal (@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_storage_item _ _ hp outer i addr inner View Arg Ord Row)as(count & leaf & Count & Ix & Selected & Key & Value & _).
assert(Entry:exists count i leaf,leaf_table_slot scan(table_address outer)24 count /\w2n i<w2n count /\memory scan(order_slot(array_order(table_arrays_at outer))i)=Word leaf /\memory scan(node_field_word(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(storage_row_selected(state_frame scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt & ord & j & Rd & Lt & Order & V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row & Member & Place & Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
End QqW.

Module QcbP.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Import QaLV QbjB QPY ProtectedGlobal.
Import Qbvm QbK6 QbrP Qr0 Qbyy Qa8t QjL Qg1 QaSM Qb3 QbM QbB Qc5 QaS Qbf QhS.
Import panLang.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Qcu Qlj Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w QxP.
Import QJ1 Qaj QNH Qt3 Q5M Q5v.
Import Qsw.
Import QbGw Qbvl QCx QpI Quq Qbhd QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ QEi QY.
Import Q0s Qbn Qao.
Import Qc1 Qaj.
Import Qay.
Import Qe6 QeW Qbf Qc5 Qec QbM QmT Qbc Qaa.
Import QaO QLk Q9F Qac QaU QaF QeP Qag.
Import QF8.
Import QbG Qnd QjL Qj4 QaP Qcm Qah Qau.
Import QpT QaZ QbQ Qba Qg1 QaB QDI.
Import QaUz QbPU Qu4 QDJ QeH QC6.
Import QbGA Q9k Qa8t.
Import Base.
Import panSem.
Import Qr0 QvM Qbi Qbd QV0 Q0x Qdh QaG Qas Qaw QbW QbK Qae.
Import Qn8 QaHh.
Import Qa0A.
Import Qv0.
Import Qjd Qh5.
Import Qam Qj1 Qb0.
Import QY Qad Qef.
Import QajD Qays Qamk QaDN QaIz QaHQ QaHe Qid QwW Qar QaX Qdt Qdw QcQ Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaIA Qbyz QadY QaH QaoD QjS.
Import QbQT Qve QbY Q8d QaD.
Import QaO4 Qsu QaDU Qrh Qht Qd1 QoG Qtc Qaiu QaQ.
Import panProps.
Import QaJ.
Import Qam.
Import Q3l QavR Qbps QaDU Qaiu QaQ Q4V QaR Qef.
Import list.
Import pan_commonProps.
Import QHK Qdh.
Import lemmas.
Import alignment.
Import QajB Qam Qad Qar QaG QbA QbY QG Qaa Qab Qae QaqO QanD Qao8 QRb Qam0 Qao7 Qcw QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QdH QaiY Qdu Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QbW Qbd.
Import Qnz QPr Qat2 Qarg.
Import Qaux Qap0 QIF QfF QiB Q94.
Import QgX QF9 Qaso Qao9 Qid Qby QarH Qho Qds.
Import Qn6 QawK Qaw QiP.
Import QdI QMS Qatg Qaxu Qkj QgS Qa9 QdK QeT.
Import Qatv QaFD Qep Q1p.
Import Qhy Quj.
Import QapK.
Import QVs QaDO.
Import QauP QxQ QaFE.
Import Qp0 Qall QNf QJM.
Import QaX.
Import Qd4 Qb8 Qbmw Q1R QYk Qah Qtj QaIB.
Import QbdC.
Import Qbi Qbl QbT Qas Qbpq QiM QbmM Qe2.
Import QbaE Q4V Qbvn.
Import Qjd Qve Qbps.
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.
Import Qc5 QLk QaZ.
Import Qbf QfG QbB.
Import QbM Qe6 QbeX.
Import Qfr QdG QG1.
Import Qu4 QbBf QbG QaW Qaf ProtectedGlobal QpO QJ.
Import Qb1Q Qpp QqW Qsu QaDU Qh5 QDI Qa0A.

Section DriverReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

 



 


End DriverReturnLive.
End QcbP.

Module QcSz.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeH QdB QW0 QaU Qbf Qaq QQ Qcu Qlj Q2i Q2j QG6 Qql Q2w Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZc Qalk QG QJ Qab QaQ Qhh QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qd8 Qel QdU QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvv Qee QXB Qei QaU Qe6 Qp8.
Import Qah.
Import Ast.
Import QN QT.
Import Qfd.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QF2 QZn QaE QiL Qel Qir Qas QeO.
Import QPA Qhp QaW Qbt Qe6 Qec QY QU Qaf.
Import QaLV QbjB QPY ProtectedGlobal.
Import Qbvm QbK6 QbrP Qr0 Qbyy Qa8t QjL Qg1 QaSM Qb3 QbM QbB Qc5 QaS Qbf QhS.
Import panLang.
Import QG QT QN QQ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Qcu Qlj Q2i Q2j Qae Qad Qel.
Import QG6 Qql Q2w QxP.
Import QJ1 Qaj QNH Qt3 Q5M Q5v.
Import Qsw.
Import QbGw Qbvl QCx QpI Quq Qbhd QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import asm.
Import Ql7 QcX.
Import QDz QcB.
Import QDu QG.
Import QlR Qru QEr.
Import QjK Qan QlA.
Import QiQ QEi QY.
Import Q0s Qbn Qao.
Import Qc1 Qaj.
Import Qay.
Import Qe6 QeW Qbf Qc5 Qec QbM QmT Qbc Qaa.
Import QaO QLk Q9F Qac QaU QaF QeP Qag.
Import QF8.
Import QbG Qnd QjL Qj4 QaP Qcm Qah Qau.
Import QpT QaZ QbQ Qba Qg1 QaB QDI.
Import QaUz QbPU Qu4 QDJ QeH QC6.
Import QbGA Q9k Qa8t.
Import Base.
Import panSem.
Import Qr0 QvM Qbi Qbd QV0 Q0x Qdh QaG Qas Qaw QbW QbK Qae.
Import Qn8 QaHh.
Import Qa0A.
Import Qv0.
Import Qjd Qh5.
Import Qam Qj1 Qb0.
Import QY Qad Qef.
Import QajD Qays Qamk QaDN QaIz QaHQ QaHe Qid QwW Qar QaX Qdt Qdw QcQ Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaIA Qbyz QadY QaH QaoD QjS.
Import QbQT Qve QbY Q8d QaD.
Import QaO4 Qsu QaDU Qrh Qht Qd1 QoG Qtc Qaiu QaQ.
Import panProps.
Import QaJ.
Import Qam.
Import Q3l QavR Qbps QaDU Qaiu QaQ Q4V QaR Qef.
Import list.
Import pan_commonProps.
Import QHK Qdh.
Import lemmas.
Import alignment.
Import QajB Qam Qad Qar QaG QbA QbY QG Qaa Qab Qae QaqO QanD Qao8 QRb Qam0 Qao7 Qcw QTE QbH QEm Qakg QyI QaiZ Qaba Qh2 Qrm Qdg.
Import QatM QaQ QuW QaR Qa2 QaJ Qbe QdH QaiY Qdu Qbj Qa3 QaH QcQ Qk8 Qd7 QbK QbW Qbd.
Import Qnz QPr Qat2 Qarg.
Import Qaux Qap0 QIF QfF QiB Q94.
Import QgX QF9 Qaso Qao9 Qid Qby QarH Qho Qds.
Import Qn6 QawK Qaw QiP.
Import QdI QMS Qatg Qaxu Qkj QgS Qa9 QdK QeT.
Import Qatv QaFD Qep Q1p.
Import Qhy Quj.
Import QapK.
Import QVs QaDO.
Import QauP QxQ QaFE.
Import Qp0 Qall QNf QJM.
Import QaX.
Import Qd4 Qb8 Qbmw Q1R QYk Qah Qtj QaIB.
Import QbdC.
Import Qbi Qbl QbT Qas Qbpq QiM QbmM Qe2.
Import QbaE Q4V Qbvn.
Import Qjd Qve Qbps.
Import Qa8 QGC QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty Qez QPQ QPW QEI Qc0.
Import QiG QbO Qgz Qpw QgT.
Import QaU QG9 Qcs.
Import Qac QbQ.
Import Qc5 QLk QaZ.
Import Qbf QfG QbB.
Import QbM Qe6 QbeX.
Import Qfr QdG QG1.
Import Qu4 QbBf QaW Qaf ProtectedGlobal QpO QJ.
Import Qb1Q Qpp QqW Qsu QaDU Qh5 QDI Qa0A.
Import Qg9 Qya Qjr QhL Qay QgV Qcg QaN QA4 Qbh QbG.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcn Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeO Qjf Qee QbL.
Import Qfd QaF QaO Qaj Qez Qim Qa4 Qiw QiD Qei.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdU Qir QbC Qag Qii QiR QdM Qhp Qbp Qm4 Qnf PlacedSites.
Import QpR QnP Qox Qg0 Qmu Qd6 Qa6 Qc0 Qbz QpM RunInvCont Qov.
Import QeJ QmA SiteEm QoH QoJ QoN QpW Qic Qf3.
Import Qog Qpa Qki QnV QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoE CoreSites2 Qon QoL Qkx Qm6 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qod QhI QnF QgR QnU QdR QkJ Qls QjR.
Import Qpn Qoy QeE QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qs9 Qte Qk9 QxO Qu6 QbA Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgh QAO QwQ QAo QAD Qr5 QcU QAG QA3 QsR.
Import QrF Qs1 Qe9 Qcr Quy Qgt Qga QbF Qh2 QwV.
Import QvO Qwd Qwr Qse Qp2 Qba QqL Qp9 Qea Qap.
Import QaV Qak QaP QbX Qbb QpG Qbc Qoa Qpf QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtq Qkk Qcb Qwf Qdx.
Import Qxt Qai Qnq Qh8 QfE QcL QeG Qxa QjK QbN.
Import QwC QeT Qes Qbm QgG QaH Qf0 Qq5 Qqt Qwn Qch QjE.
Import QAr Qx8 QAx Qnd Qau Qpi QsM Qwb Qhe Qw2.
Import QxM QzV Qbn Qda Qdj QhS Qcs Qn4 QlF QaM QcY QlO.
Import QkH Qhb Qca QnT Qff Qcm QtB QqR Qr6 QpQ Qr8.
Import QwL Qj8 QnX QnS QuU QxE QwM QxS Qg8 Qw1 QdT QqD.
Import Quu QvP QxF Qy0 Qo4 Qzr LowCells Qzy Qzz Qy1 Qy5 Qi6.
Import QbE QyE QzP QyF Qh1 QuD QAn Qav QcI.
Import QdX QAV QAP QzW QAm QmD Qk7 QyM QA2 QA1 QcC.
Import Qd3 Qbd QbI QbT Qas Qaz Qik Qbx Qeu QkA QaY Qfx.
Import QzQ QxT Qb6 Qqw Qdu QfF Qcd Qbr Qbv Qoj Qn3 QtI.
Import QvB Qn7 Qmw QwF Qx0 QdH QnW QnR Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdq QvY Qhw QpA Qvc Qlr Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrl Qwy Qar QaD QbH QAT Qfq QeB.
Import QfV QfN QaL QbY Qfa QbJ Qcz Qew Qfc Qa0 Qa5 QcH.
Import QdF Qbw Qdl Qdi QdP Qb9 QdA QdZ Qdd QcN QeK.
Import QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5.
Import QeV Qgd Qge Qf8 Qgg Qgn Qgl Qgm Qfs Qek Qgp Qgi.
Import Qc2 QfX QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb4 Qf9 Qfz QgH Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeQ Qb2 Qgr Qc4 QcV QdN QeI Qet QdC Qe2.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeM Qfk Qb8 Qil Qe8.
Import QcB QcX Qe3 Qfg Qia Qfy QjM QcJ QqA QbQ QAU Qla.
Import QAs QqO.
Import Qlb.
Import words alignment.
Import QAS QBq QBG QBl QCv QC0.
Import QBY QCC QvC QCE QC1 QCF QDe.
Import QkX QDq Qpl QCD QCZ QDa.
Import QnL QCs QCr QCY Qjn QkV QiU QbV Qko Qdy QBk.
Import QeU QkT QgP QdS Qhn QaB QjG Qiv Qig Qkm Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 QeC Qgb.
Import Qj5 QiY QlD Qkn QaI QeR QdQ QkU QaC Ql4 Qmv.
Import QaZ Qd0 Qci Qld QjD Qjh Qer QlY QlS Qk5 Qmi.
Import Qmh QmW Qmk Qmr Qmm QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlV QjY Qmq Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM Qie Qiu Qkt Qjl Qjs QlR Qtt QlA.
Import Qih Qsa Qsr QgZ QbM QsZ Qsl QtG Quh QuP.
Import QBx QBD QrH QBP QlT QBF QCe QDb QlQ QhT QCJ QDo.
Import Qj4 Qco QeW Qck QgN QeP Qcy Qcv QkN QbD Qfe.
Import QgO Qlo Qm2 Qna QhX QcD Qk0 Qjb QeZ QoK Qn1 Qu1.
Import QmX QmV Qns Qhk Qri QrJ QpL QdK Qem Qqd Qpc.
Import QDK QDF.
Import QCV Qtp Qs8 QDf QDp Qlv QCi QBH Qmg QDg QmS.
Import QhN Qly Qso Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCK QoW QCa Qdb QBf QAZ QAu Qzo Qtu QAL Qo7 Qlx.
Import Qbs Qyz QuR Qut QAY Qcc QsE QCI Qjt Qli QtQ Qq1.
Import Qvt Qzl QCp QCQ QsF Qsv.
Import QrP Qx4 QCH QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfY Qjc Qgc QjC Qj9 Qka QhE Qe7 Qcf.
Import QcE QcS Qib Qfp QhO Qg3 QeN Qkb Qg2 QjQ Qke Qeb.
Import Qgf QiK QjN Qkg Qkh QjS Qej Qe4 QcQ.
Import Qdt QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qlk QmO QkO Qj1 Qrb QjB Qqh Qi7 Qoc QiS.
Import Qt7 Qps Qwu QwJ QwK QwO Qwq Qwl QDP.
Import Qno QqQ Qc2.
Import QsO QrY Qrv QpH.
Import Qy6 QDX.
Import QDG Qne Ql6 QnQ Qjg QDr LinRel Qxh Qvs QwR Qx1 LinDom.
Import Qyp Qzi QDh.
Import QD7 Quv Qr3 QBg Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qww QyW QzY QAI QjT QqF QxU.
Import QeL Qm7 QrI Qu5 QCw QBB RmdEffect ShaEffect.
Import QD8.
Import QDY QCA Qlt Qno QqQ Qc2 Qpl.
Import Qvb Qyk Qx6 Qmb QCu QDv QmK Qwg Qp5 QyQ Qor.
Import Qpv QyB Qyw QC2 QA0 QCS Qyg QDw QCR QDx QyR.
Import QDS QBO Qqy QAB QDR QtU QDE QC9 QD9.
Import Qn5 Qui QD3 QEa QCL QEk Qyd QEo QpS QEb.
Import QoW Qg9 Qk9 QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB QnZ Qji QjP QcS Qad QaD Qi1 Qgz Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw Qat Qa1 Qha QcP Qbn QlQ QdR Qn5 Qdv Qcj Qjg.

Import QbU QlG QeE QdD Qap.
Import QnM Qez QhI QkJ Qjv Qaj QhC Qbp.
Import QxN QEc Qa3.
Import QBh QAe Qvo Qc6 QbE Qaq Qjk Qay Qbh QBI Qa7 Qbv QaE.
Import QBQ Qwj Qzw QDi Qzm Qvq Qau Qf7 Qpg Qof Qa8 Qt5 Qqf.
Import QsP Qxd QxV Qr9 QpS Qdb Qlp Qas QgW.
Import QFF QBc QFa QaB QzG QcR QCh QB5 QCq Qab QAN Qrh.
Import QxG.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEg.
Import QCg QiS.
Import Qhq QyA QAH Qxg QfL Qbb Qah QFb QaA Qws.
Import QE7.
Import Qs3 QzD QsA Qj3.
Import QFX.

Import Qd1 Qh3.
Import Qyh.
Import QC3 Qxz QlK.


Import QEX QGt Qbe.
Import QGO.
Import QG3 QDT QBU.
Import Qtc QzX.
Import QF2 QHk.
Import QzL QGL Qjq.
Import QFe Qfw QlH.
Import QGM QHl QBz Qag.
Import QGS QiX Qlw Qh4 QaG.
Import QH8 QHo QHb QoG.
Import Qdl Qb9 Qps.
Import QIc QvM QCM Qn8 Qdh.
Import QIv Qv0 Qw6 Qwp QkV QuG QFM QiL.
Import QaSM QIA QG7 QGA QAC Qht QyG Qam1 QzR Qos Qbk.
Import Qr0 QagC.
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdw.
Import Qacr QalB Qef QcE.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG.
Import QcbP Qq6 QagC Qa0A.

 
Theorem rollback_iterator_separation_w_reg {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0:
rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0 ->
exists hp outer sources,transaction_storage_directory s tx hp log kbuf outer sources /\
(forall ptr,registered_storage_table sources ptr <->registered_storage_table prior ptr) /\
(forall row,List.In row sources ->table_bytes row=32 ->List.In row L) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(table_address row)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
forall h old fresh warm,runtime_lookup_layout s bs pl rows count bo arr tx log builder msg fence first h old fresh warm ->
forall row,List.In row sources ->table_bytes row=32 ->reusable_instance_ready s h row /\
apart_from(layout_regions(message_table_regions bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row /\
forall b len,instance_segments row b len ->w2n bs+80<=w2n b.
Proof.
intros(_ & _ & (hp & outer & sources & Reg & _ & _ & Dir & _ & _ & Hist) & _ & Lay0 & _ & Ext & Cv).
exists hp,outer,sources;split;[exact Dir|split;[exact Reg|split;[|split;[intros row I;exact(proj1(Hist row I))|split;[pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Pw) & _);exact Pw|]]]]].
- intros row I Width;destruct(Cv _ (proj1(Reg _)(ex_intro _ row(conj I(conj eq_refl Width)))))as(q & J & Addr).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _).
destruct(inner_extended_sep s bs pl rows count bo arr tx log builder msg fence first L q Ext J heap old0 fresh0 warm0 Lay0)as(Rq & _).
assert(q=row)by exact(reusable_address_unique s heap hp q row Rq (proj1(proj1(Rows row I))) Addr);now subst q.
-
intros h old fresh warm Lay row I Width.
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _).
assert(Registered:registered_storage_table prior(table_address row)).
{ apply(proj1(Reg _));exists row;auto. }
destruct(Cv _ Registered)as(q & J & Addr).
destruct(inner_extended_sep s bs pl rows count bo arr tx log builder msg fence first L q Ext J h old fresh warm Lay)as(Rq & Aq).
pose proof(proj1(proj1(Rows row I)))as R.
assert(q=row)by exact(reusable_address_unique s h hp q row Rq R Addr);subst q.
split;[exact Rq|split;[exact Aq|]].
intros b len Seg;exact(extended_row_above_block s bs pl rows count bo arr tx log builder msg fence first h old fresh warm L row b len Lay Ext (in_or_app _ _ _ (or_introl J)) Seg).
Qed.

Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).

 


End FlooredReturnLive.
End QcSz.

Module QaZv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY Qdh QDI Qn8 Qac Qh5 QcSz QpF Qq6 QqW Qpp Qsu Qa0A QagC QoG Qas Qu4 Qad QJ Qah QQ Qaw QaH Qam Qar QcbP Qv0.
Open Scope N_scope.

 
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).


Variable Good : table_instance ->Prop.
Definition selected_live (live:state 64 F)(lo:N):=
exists L,floored_rows live bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L /\
forall r,List.In r L ->Good r.

Theorem selected_return_extract(t live:state 64 F)(lo:N):selected_live live lo ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
exists hp0 outer sources hp old fresh warm,
heap_ptr_at live hp0 /\storage_iterator_directory t tx hp0 outer sources /\storage_iterator_rows t hp0 sources(storage_iterator_segments sources) /\
(forall row,List.In row sources ->table_bytes row=32 ->Good row) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(table_address row)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout live bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall row,List.In row sources ->table_bytes row=32 ->
lo<=w2n(table_address row) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))row /\
forall b len,instance_segments row b len ->w2n bs+80<=w2n b.
Proof.
intros(L & (prior & (rn & Nk & Cap & D & Tg & (hp & old & fresh & warm & Lay0) & O & E & Cv) & Fl) & All) Mem Dom Byte Ts.
assert(W:rollback_live_w live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by exact(conj Nk(conj Cap(conj D(conj Tg(conj Lay0(conj O(conj E Cv))))))).
pose proof W as W2.
destruct(rollback_iterator_separation_w_reg live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm W)as(hp0 & outer & sources & Dir & Reg & Included & Floor & Pair & Sep).
destruct W2 as(_ & _ & _ & _ & Lay & _).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(Kept:forall X:word 64->N->Prop,owns_kept X live t)by(intros X b len a _ _;rewrite Mem;reflexivity).
assert(Snap:storage_outer_snapshot live t tx).
{ split;[exact Dom|split;[exact Byte|split]].
- unfold gas_cell;rewrite Mem;reflexivity.
- intros hq src _ _;exact(Kept _). }
split;[pose proof Dir as(_ & _ & _ & _ & HpL & _);exact HpL|].
split;[exact(storage_iterator_directory_snapshot live t tx hp0 outer sources(transaction_iterator_directory _ _ _ _ _ _ _ Dir)Snap Ts)|].
split;[exact(storage_iterator_rows_kept live t hp0 sources _
(storage_iterator_rows_seed live tx hp0 log kbuf outer sources _ Dir(fun row I B b len S=>ex_intro _ row(conj I(conj B S))))Dom Byte(Kept _))|].
split;[intros r I B;exact(All r(Included r I B))|].
split;[exact Floor|split;[exact Pair|split;[exact Lay|]]].
intros row I B;destruct(Sep hp old fresh warm Lay row I B)as(_ & A & Lo);split;[|exact(conj A Lo)].
apply Fl;apply(proj1(Reg _));exists row;auto.
Qed.
Lemma selected_live_heap (t:state 64 F) (lo:BinNums.N):
(selected_live t lo \/exists ep fin,mapped ep /\selected_live ep lo /\evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin) ->
exists live:state 64 F,selected_live live lo /\memory t=memory live /\memaddrs t=memaddrs live /\be t=be live /\
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals live)(strlit "heap_ptr").
Proof.
intros[Pt|(ep & fin & Me & Pe & RunR & E)];[exists t;split;[exact Pt|split;[reflexivity|split;[reflexivity|split;reflexivity]]]|exists ep;split;[exact Pe|]].
destruct(evaluate_invariants _ _ _ _ RunR)as(Dom & _ & Byte & _).
assert(KK:keeps_key(strlit "heap_ptr")(fun _=>false)root_finish=true)by reflexivity.
assert(Hk:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(run_keeps_key(strlit "heap_ptr")(fun _=>false)_ (root_finish,ep)(proj1 Me) KK _ _ RunR).
apply forallb_forall;intros item _;reflexivity. }
split;[exact(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory _ _ RunR))|split;[|split]].
- refine(eq_trans(f_equal (@memaddrs 64 F) E)_);first[exact Dom|exact(eq_sym Dom)].
- refine(eq_trans(f_equal (@be 64 F) E)_);first[exact Byte|exact(eq_sym Byte)].
- exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))(f_equal (@globals 64 F) E))Hk).
Qed.
End FlooredReturnLive.
End QaZv.

Module QbHD.
Import Qcu Qag.
Import Qdm.
Import Qb2o QbjM QamQ.
Import QckC QRL.
Import QalO.
Import QaeJ.
Import QboV.
Import QMJ.
Import Qdc.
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
Import QN QQ QpX Qas QT Qc1 Qlj QeO.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QaQ QaQM QgQ QY QmN QFm QaE QbV0 Qac QJ QUG QdO QjL Qbf Qg1 Q9k QeH QU QpT.
Import QbyO Qrp Q0A Qa5T Qcyx.
Import QcyA QBW Qatj QFR Qau7 QF5 Qc6 QcY QrZ QaG QpV.
Import Qaw QbhI.
Import Qdmr QaJW Qbj9 Qq9 Qh6 QcA Qam Qb3 QaS QeD Qab QbB Qaa QbM QdL QaF.

Import QaZv Qar Q1i Qah QDI QeO Qu4 QkG Qby.
Definition cache_safe_row {F}(last:state 64 F) row:=
forall ws item,live_cache last ws item ->apart_from(instance_segments row)item.
Lemma root_keeps_cache {F}(s t last:state 64 F)ws item kb bs pl rows n bo arr tx log buf msg fence first:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
live_cache last ws item.
Proof.
intros M Run E Prefix.
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(proj1(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s last
(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl)) _ _ _ Prefix)).
- exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
- exact(eq_trans(f_equal (@be 64 F) E)B).
- intros a _;now rewrite Mem.
Qed.

Section Exit.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Layout := (fun x kb=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).

Theorem selected_scan_driver_exit endrun tailfin ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->
state_frame tailfin=state_frame endrun ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,Qb3.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
G x /\beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x /\exists kb,Layout x kb) ->
(forall x,Qb3.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->forall b len,scan_high_arrays msg item b len ->segment_apart b len packet 96) ->
scan_exit_cache tailfin bs pl rows n bo arr tx log buf msg fence first packet /\
exists ep fin,mapped ep /\
selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first
(cache_safe_row tailfin) ep (w2n packet+96) /\
evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready Away.
destruct(terminal_root_iteration head endrun ret (proj1 Mh) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Gx & Live & kb & Cx).
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) mid).
{ eapply beacon_live_frame;[exact Frame|exact Live]. }
pose proof(storage_layout_frame start x mid bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After Frame Cx)as Cm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
destruct(storage_epilogue start mid ep bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
M Low Before After Addr Epi High Pass Pres Cm)as(Ce & ws & item & Old & New & Loc).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
split.
2:{ exists ep,fin;split;[exact Me|split;[|exact(conj Root(eq_trans Exit End))]].
destruct Ce as(w & q & L & _ & _ & _ & _ & Prefix & Gap & Rows).
exists L;split;[exact Rows|].
intros r I w' q' Fresh.
pose proof(root_keeps_cache ep fin tailfin w q kb bs pl rows n bo arr tx log buf msg fence first
Me Root(eq_trans Exit End)Prefix)as Here.
destruct(live_cache_unique tailfin w q w' q' Here Fresh)as(-> & ->).
intros p l c m S T;apply(Gap p l c m);[|exact T].
do 7 right;exists r;exact(conj I S). }
apply(scan_exit_root ep fin tailfin bs pl rows n bo arr tx log buf msg fence first packet
(mapped_preserved _ _ _ _ Epi M) Root (eq_trans Exit End)).
destruct Ce as(w & q & _ & _ & PW & Placed & Location & Prefix & _).
destruct(live_cache_unique ep ws item w q New(proj1 Prefix))as(-> & ->).
exists ws,item,kb;refine(conj PW(conj Prefix(conj Placed(conj Loc _)))).
apply(Away x Pr On ltac:(lia) ws item).
change(live_cache(state_frame x) ws item);rewrite <-Frame;exact Old.
Qed.


End Exit.
End QbHD.

Module QaO5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qad7 Qkk Q1y QboR Qam Qcn Qaw Qpx Qas Qyu ProtectedGlobal Qah QaW Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamM QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg.

 

Theorem wrapper_results_keep_catalog_pair {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owned_message_region_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align (conj(N.le_refl _)High) _ _ Domain Byte Owned Low End _ _ _ _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ intros a _;exact(Keep a).
- refine(catalog_outside_message_region_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ _ Owned ltac:(lia) Low End Keep).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ exact(full_globals_sound(Qby.builder_index_name true)_ (preserves_key_sound _ 5) frame_results ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run).
Qed.
End QaO5.

Module QaRQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdH Qbab QxH Qcn Q8b Qby QbI Qas Qn7 Qpx QaD QvB Qaw Qbk QiI Qeq Qk3 Qe0 Qh0 QeA QaS Qxk QAh QrO Qbz Qpj QgC QaW Qd2 Qca QaK Qag QHL Qbs Qad QY QN QT QJ Qaf QQ QG Qab Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qbfo QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5.

 

Theorem system_prepare_dispatch_with_outcome_pair {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
(reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before_pair dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M (Rec & Ev & _) Link (Size & Gap & Env & Zero) Inputs Handle Cover Warm C Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:heap_ptr_at depth hp)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(QHL.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_before_pair s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name true))Globals))as Kept.
destruct(@catalog_message_before_at_frame_pair F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE & Bound).
pose proof(message_group_block_rows dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite Frame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in *;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in *;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first).
{ intros Slot;change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite Frame.
change(leaf_table_slot depth msg 152 first).
destruct Slot as [D F'];split;[now rewrite Domain|unfold gas_cell in *;now rewrite Mem]. }
assert(ChildFinish:active_child finish child).
{ unfold active_child.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ed. }
assert(DepthSlots:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite <-Globals;apply(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End QaRQ.

Module QaVB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6Q Qla QbZ QdH Qn7 QbI Qas Qaw Qxb Qby Qa7 Qn3 QbF Qbb QLs QGr QJT QKY QbJ Qhk QcU Qa0 Qbs QHL QG QN QT QJ Qaf QQ Qab Qaa Qak QaA Qai QU Qaz Qac Qad Qav Qap Qpx QaD QY QadW Qc4 Qbq QaPD.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Q4v QarI QaxS Qayd QayH Qay1 Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
End QaVB.

Module QaWN.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbd.
Import Qlg QboO QiM Qbj Qby.
Import alignment.
Import Qho QjV Qcw Qds Qdu Qaz Qap.


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0G QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4G Qns QmX QCX Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Q0G QcOm QcjT QbGy Qawl QarI.


 
Theorem first_beacon_catalog_pair input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first bo arr pl rows n bs,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\
indexed_block_tables first bs pl rows n bo arr /\
indexed_storage_block first bs arr /\builder_indices_apart first /\
exists hp directory parts buf,
block_storage_view first hp parts(fun _=>False)(fun _ _ _ _=>False) /\
catalog_directory first hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views first hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & _ & _ & _ & Rlow & Rhi & _);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & After & _).
pose proof(prepared_indexed_block first bs pl rows n bo arr ltac:(lia) ltac:(lia) Builder Prepared)as Indexed.
destruct(prepared_block_catalog_storage first bs pl rows n bo arr ltac:(lia) Gap ltac:(lia) Prepared)as(front & directory & last & buf & Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
split;[exact(proj1(prepared_indexed_storage first bs pl rows n bo arr ltac:(lia) ltac:(lia) Prepared))|].
split;[exact(proj2(prepared_indexed_storage first bs pl rows n bo arr ltac:(lia) ltac:(lia) Prepared))|].
exists front,directory,(QYK.directory_segments directory last front),buf;exact Catalog.
Qed.
End QaWN.

Module QaZw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qx0 Qpx Qwy QbI Qar Qas Qhj Qaz QfB Qbe QbT Qbd QaR Qa2 QaJ Qa3 Qad QbH Qam Qdq QjZ QaD Qac QY QU QN QT QJ Qaf QQ QG.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaAj QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1.

 

Theorem catalog_code_mark_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(withdrawal_catalog_before_same_frame_pair s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_before_pair en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_before_same_frame_pair fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End QaZw.

Module QaX6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qjy QJq QfC Qbab Qcn Qpx Qaw QbI Qas Qby Q8b Qbk Qad Qaq QbL QQ QN QT Qaf QJ ProtectedGlobal Qah QaW Qfd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qyu Qaou QaHg Qau8 QaJg QaNX.
Definition startup_catalog_keys_pair:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";builder_index_name false;builder_index_name true].
Example handler_catalog_keys_pair:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_catalog_keys_pair=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet_start_retains_owned_catalog_pair {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(quiet_start_heap_frame s t child rec ret hp startup_catalog_keys_pair handler_catalog_keys_pair
ltac:(intros k I;cbn[startup_table_keys startup_catalog_keys_pair List.In List.map]in *;tauto)
M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame & Keys).
apply(owned_catalog_heap_frame_pair s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QaX6.

Module QaX7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcNR Qco QaL QaA Qbab Qcn Qby Qpx Qaw QbI Qas Q8b Qbk Qad QeA QaS Qak Qab QN QT Qaf QJ QQ QG Qac Qaa Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QbGm Qaou QaHg Qau8 QaJg QaNX.
Theorem snapshot_launch_owned_catalog_pair input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
globals u=globals s /\
message_tables_owning u bs tx msg fence first owns /\
withdrawal_catalog_before_pair u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(snapshot_table_heap_frame input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl & Frame).
split;[exact Gl|].
exact(owned_catalog_heap_frame_pair s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Gl)
(f_equal(fun g=>FLOOKUP g(builder_index_name true))Gl)).
Qed.
End QaX7.

Module QaZx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaij QaFy QboR Qpx Qn7 Qaw QbI Qas Qby Qai QaK Qavy Qd2 QuV Qae Qad Qaq QZ Qcn QaW ProtectedGlobal Qah QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbdz Qaou QaHg Qau8 QaJg QaNX.
Definition cleanup_catalog_keys_pair:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false;builder_index_name true].
Example cleanup_checks_catalog_pair:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)cleanup_catalog_keys_pair=true.
Proof. vm_compute;reflexivity. Qed.
End QaZx.

Module QaX8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaMq QNO Qn7 QbI Qpx QdH Qas Qaq QZ QaT Qad Qae QQ QG QN QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.

Import QbKQ QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Theorem returning_delegation_fee_catalog_before_pair {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_before_pair s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaX8.

Module Qa15.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QboR Qpx Qby Qaqc QaxN QaCD QajS Qe0 Qca Qaq QZ QNO QQ5 Qah ProtectedGlobal QaW QY Qcn Qaw Qas Qbs Qad Qae Qac Qai QaA QaG Qab QN QT QJ Qaf QQ QG Qaa QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qbyp QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaZw QaXO QaX6 QaX7 QaZx QaX8 QaNX.

 

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false;builder_index_name true].
Example delegated_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame (s t:state 64 F) p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k depth) p (Check k In) s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(catalog_outside_message_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover (path_mapped _ _ _ _ M At) G Bound Ptr Top Domain Byte
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl)))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem delegated_result_catalog_before_pair (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(delegated_result_tables en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem final_dispatch_catalog_before_pair (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qa15.

Module Qa4J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ5 Qla QaAj Qnz Qbu8 Qd7 QdH QjX Qpx Qdf Qcw QgA Qby Qdu QfB QbI Qas Qaz Qbj QaX Qar Qam Qa8 Qad Qn3 QbF Qak Qag QN QT QJ Qaf QU QQ QG Qab Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qbvb QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaZw QaXO QaX6 QaX7 QaZx QaX8 QaNX Qa15.

 

Lemma active_catalog_storage_key_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H).
pose proof(catalog_pieces_apart s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered (proj1 Disjoint) (proj2 Disjoint) b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(catalog_directory_storage_key_frame s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(catalog_snapshot_frame s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(separated_storage_key_index_frame_pair s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(proj1 Ix hp os fs (proj1 Dir) Bs Tx Full)as(item & Name & _ & Order & Ready & _).
destruct(proj1(proj2 Ix) hp os fs (proj1 Dir) Bs Tx Full)as(sitem & SName & _ & SOrder & SReady & _).
refine(catalog_reads_before_frame_pair s t hp hp directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _ SName ltac:(now rewrite Globals) SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes sitem) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp sitem b len SReady Seg)as(L & H).
apply Around;right;lia. }
Qed.
Theorem output_active_catalog_get_code_before_pair input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t (block_key_address bs) rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(active_catalog_storage_key_before_pair s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_before_pair s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_before_pair u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_before_pair mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qa4J.

Module Qa4K.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnW QnR QdH Qpx QjX Qds Qdf Qcw Qd7 QgA Qby QbI Qas Qar Qam QaX Qad Qae Qcb Qe3 Qfg Qb6 Qvc Qlr Qap Qak Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa Qah.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qcwr QbB0 QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaZw QaXO QaX6 QaX7 QaZx QaX8 QaNX Qa15.

 

Theorem returning_catalog_witness_before_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_before_pair en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_before_pair last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,directory_read_piece en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,directory_read_piece en hp directory parts records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a (Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(directory_piece_bounds en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(proj1 Ix hp os fs (proj1 Dir) Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
destruct(proj1(proj2 Ix) hp os fs (proj1 Dir) Bs Tx Group)as(sitem & SName & _ & _ & SReady & SApart & _).
assert(SameName:FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) Code
(proj2 witness_preserves_index) _ _ Run). }
assert(SameNameS:FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_storage_index)(after_block_read,en) Code
(proj2 witness_preserves_storage_index) _ _ Run). }
refine(catalog_reads_before_frame_pair en last hp top directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name SameName Ready _ SName SameNameS SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes item) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes sitem) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(SApart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
Qed.
End Qa4K.

Module Qa5Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QxH Qaw Qas Qdq Qaz QvY Qb6 Qhw QaA QaY Qac Qa1 QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qazv QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,state_frame t=state_frame s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F) addr rv:
mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm (AtFrame u m Frame U) Ticket Key Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me (AtFrame z en Entry Zt) Ticket Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.


Theorem owned_catalog_optional_account_before_pair ceiling(s t:state 64 F) addr rv:
mapped s ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer (catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(catalog_message_before_at_frame_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(owned_catalog_mark_transaction_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(owned_catalog_mark_block_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.
End OwnedAccountLookup.
End Qa5Z.

Module Qa7e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxH Qazv QbB0 Qaw Q8b QGl QdH QnW QnR Qds Qdf Qcw Qas QbI QgA Qd7 Qaz Qb6 QpA QbF Qak Qap Qcb Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import QbGi QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K QaZw QaXO QaNX QaX6 QaX7 QaZx Qa5Z.

 

Theorem system_owned_catalog_optional_before_pair input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before_pair input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qa7e.

Module Qa8U.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbGi QxH Qn7 Qmw Qeu QwF Qav QdH Qaw Qul Qbk Q8b Qas QbI Qaz QbF Qak Qap QbQ Qac Qfx Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qbyo QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Theorem system_owned_catalog_account_before_pair input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame_pair HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_before_pair input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame_keys5 start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before_pair b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
End Qa8U.

Module QbaF.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbyo QxH Qbvb Qpx QIY QdH Qaw Qa7 QNA Qe0 Q8b Qas Qaz QbF Qak Qap Qeu Qfx Qac Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Import Qa0v QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Theorem system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame_pair HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_before_pair input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_before_pair input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame_pair post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QbaF.

Module QbfU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3n Qa5v QbKR Q8b Qcn Qaw QbI Qas QdH Qcw QhU Qdf QgA QjX Qpx Qd7 Qds QiP QNp QbW Qa2 Qa3 Qbd QaR QbT Qbe Qar QaX QbH Qam Qad Qae QaD QNO Qg2 Qn0 QdS QaN Qah Qby Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbGj QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qah.entry_ok k warm_catalog_family)(functions guestAst) &&
keeps_key k warm_catalog_family delegated_warm)
[strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem warm_message_retains_fenced_catalog_pair {F}(s t:state 64 F) child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:allocated_through(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Hp|lia]. }
destruct(setter_keeps_frontier (w2n hp) setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(run_keeps_key _ _ C (delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(warm_message_observes_segment s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:active_block_transaction_tables s bs pl rows n bo arr tx log builder)
by(exact(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:instance_group s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item (in_or_app _ _ _ (or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q (in_or_app _ _ _ (or_introl R)) (in_or_app _ _ _ (or_introl Q)) Ne). }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->table_address r<>tab).
{ destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell s msg 152=Word(table_address selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite (map_app table_address pre) in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh)++map table_address pre)
(map table_address post)(table_address selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(table_groups_data_frame s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a (in_or_app _ _ _ (or_introl In)) (OldPeers r In) Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(directory_piece_bounds s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads) b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:instance_ready t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads) item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix) hp old fresh Hp Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(SIndexName:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:instance_ready t top sitem).
{ pose proof SReady as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes sitem) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _ (or_introl eq_refl)) DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(apart_kept s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold heap_ptr_at in H';unfold heap_ptr_at in Top;
rewrite Top in H';injection H' as <-;
destruct(record_groups_agree t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(catalog_reads_before_frame_pair s t hp top directory segments segments records zones ceiling item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End QbfU.

Module Qbsq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaHN QdH QbI Qas Qn7 Qpx QaD QZ QiI Qaq Qbz Qby QEQ Q2I QNO Qahh Qaq7 QapF Qbl Qh0 QajS Qo8 Qa8 Qac Qaa QJ Qaf QQ QG QN QT QbVf Qcn QbH Qaw QY Qad Qae QHL Qbs QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa0w QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QbfU QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Definition dispatch_catalog_after_address_copy_pair {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End Qbsq.

Module QbQU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qa0w Qa6J QWA Qo8 Qpx Qn7 Qaw QbI Qas Qcn Q8b Qad Qae QG Qab QQ QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbdy QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QbfU QaST QaZw QaXO QaNX QaX6 QaX7 QaZx Qbsq.

 

Theorem exceptional_delegation_owned_catalog_pair {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->dispatch_catalog_after_address_copy_pair s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M (gate & ended & Here & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns).
rewrite Exit;exact(raised_delegation_tables gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & ws & Ptr & Al & High & _).
assert(Top:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Globals;exact Ptr).
pose proof(proj2(active_catalog_older_frame_before_pair copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Mc Block Catalog Ptr Top Al (conj(N.le_refl _)High) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(withdrawal_catalog_before_same_frame_pair last t bs pl rows n bo arr tx log buf cell directory floor _ (eq_trans Exit End) Last).
Qed.
End QbQU.

Module QbLW.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbyo Qbvb Qpx QIY Qa7 QNA Qe0.
Import Qbys QxT Qla Qn3 Qbv.
Import QbGi Qn7 Qmw Qeu QwF Qav Qul Qbk QbQ Qfx.
Import Qbyr.
Import QxH Qazv QbB0 Qaw Q8b QGl QdH QnW QnR Qds Qdf Qcw QbI QgA Qd7 Qaz Qb6 QpA QbF Qak Qap Qcb Qai QaA Qaf Qab Qaa.
Import Qb1 QbPD QaUy Qe3 Qfg QaP Qbd QbT Qa1.
Import Qas.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx.
Import QbKT Qbys Qbyr QxT QbT Qbd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
 
Theorem active_code_region_operand_tx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret (a:word 64):
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base bytes ->contained_word base bytes a ->
(w2n a+8<=w2n buf \/ w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Keep).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QbLW.

Module QbLX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qat1 QbKQ QbGj Qpx Qn7 Qaw Qcn Q8b Qas Qaq QaD QNO Qo8 QdH Qad QbH Qam QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import QbVf QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QbfU QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Import Parameters.
Import Qam Qaq QCL QZ QaX8 QbfU QbBQ QaMq Q3n.
 
Lemma tx_below_child {F}(s:state 64 F)bs tx msg fence first owns child a off:
message_tables_owning s bs tx msg fence first owns ->frame_record child ->contained_word tx 72 a ->off<=280 ->
a<>(child+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(Lo & Hi & _)(In1 & In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof limit_scratch;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbLX.

Module QbCZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa0v QxH Qpx QajS Qahh QuI QNO Qo8 Qaw Qbl Qas Qcn QbH Qaz Qe0 Qa7 QbF Qak QaY QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaA Qap.
Import QbGk QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QaST QaZw QaXO QaNX QaX6 QaX7 QaZx QbaF.
Import words.
Import Qa0w QbGk Qbyp QaHN QQ5 Qaq7 QapF QajS QNO Qca Qbz Qe0 Qh0 Qaw Qcn Qbl Qas Qa7 Qaz QbF Qak Qav QY Qap Qai QaA QaY Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Import Qa8o QarI QaxS Qayd Qay2 QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QbfU QaST QaZw QaXO QaNX QaX6 QaX7 QaZx Qbsq.
Import QbLW Qam Qaq QCL QZ QbLX QxH Qae Qpx Qaou QbT Qbd QaCD Qaqc QWA.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
 
Lemma tx_below_msg {F}(s:state 64 F)bs tx msg fence first owns a off:
message_tables_owning s bs tx msg fence first owns ->contained_word tx 72 a ->off<=176 ->
w2n a<scratchStart /\a<>(msg+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(In1 & In2)Off.
pose proof limit_scratch;pose proof(w2n_lt(heap_limit:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
Qed.
Lemma pair_to_base_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segs & recs & zns & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End QbCZ.

Module QcbQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qazg QaB6 Qazf Qavy Qad4 QuV Qd2 QaK Qai Qaq QaW ProtectedGlobal Qah QeT QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import Qkz QbE QZ Qcn QaFy Q2I QEQ Qa6J Qaq7 Qo8 Qh0 QaHN QY Qad Qam.
Lemma warm_frame_slots {F}(s t:state 64 F)msg:
(forall i: N,152<=i<=160 ->gas_cell t msg i=gas_cell s msg i) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(gas_cell t msg 152)) /\w2n(theWord(gas_cell t msg 152))+88<=w2n(theWord(gas_cell t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.

Lemma exceptional_warm_order {F}(s t:state 64 F)rv bs tx msg fence first owns:
mapped s ->has_word s(strlit "msg")msg ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome true rv,t) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros M Msg Group Run Order.
destruct(exceptional_delegation_guard _ s s t msg rv (proj1 M)(reached_root code_resume_tail s)Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:message_tables_owning gate bs tx msg fence first owns).
{ change(message_tables_owning(state_frame gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(finished_delegated_buffer gate ended true rv bs tx msg fence first owns Mg Gate Eval)
as[(Bad & _)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
change(message_warm_order(state_frame t)msg);rewrite Exit,End.
refine(warm_frame_slots gate last msg _ _).
- intros i R;unfold gas_cell;rewrite Memory;apply Keep;left.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- change(message_warm_order(state_frame gate)msg);now rewrite Frame.
Qed.

Lemma handler_warm_order {F}(start h t:state 64 F) lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_warm_order h msg ->message_warm_order t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(matched_handler_footprint start h t lower child msg rv [] eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_ & Words).
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
change(w2n hp<=scratchStart)in Hi.
apply warm_frame_slots;intros i R;unfold gas_cell;apply Words.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcbQ.

Module QcSA.
Import QcbQ Qkz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qla QvB QdH QbI Qas Qxk QYs Qe0 Qh0 QGq QpB Qhk Qaq QaD Qbz QbF Qap Qaz QY Qac QaA Qai QaY Qak QU QN QT QJ Qaf QQ QG Qab Qaa Qaw QIY Qa0v QxH Q8b Qpx QZ Qjk QiI QhF QtR Qcm Qah Qcn Qa7 QbT Qbs Qfk QbH Qam Qbe.
Open Scope N_scope.
Import Qb9R Qbhx QaGL Qam.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import QaHN QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QaST QaZw QaXO QaNX QaX6 QaX7 QaZx QbaF.

 

 
Theorem system_dispatch_recipient_owned_txh input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
(message_warm_order s msg ->message_warm_order post msg) /\
(forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before_pair ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame_pair s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame_pair ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(TxRecip:forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(withdrawal_catalog_before_forget_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(ext_code_keeps_txh input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt
Base Front Lo ltac:(lia) Addr U P Call Cut)as(_ & TxK).
intros a In;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':contained_word tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(state_frame ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:message_warm_order s msg ->message_warm_order post msg).
{ apply warm_frame_slots;intros i RangeI;unfold gas_cell;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcSA.

Module Qdmt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qat1 QbKQ QbGj Qpx Qn7 Qaw Qcn Q8b Qas Qaq QaD QNO Qo8 QdH Qad QbH Qam QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import QbVf QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QbfU QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Import Parameters.
Import QbLX QaGL Qbhw Qbhx QbKR Qa2 QaR Qaw Qbe Qar QaJ Qa3.
Import Qam Qaq QCL QZ QaX8 QbfU QbBQ QaMq Q3n.
 
Theorem finished_warming_catalog_txh {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(active_catalog_older_frame_before_pair copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(returning_delegation_fee_catalog_before_pair s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(tx_below_child s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(tx_below_child s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(warm_message_retains_fenced_catalog_pair s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write))|].
destruct(warm_message_table s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(warm_message_retains_peers s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(row_binding_member s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(gas_cell s msg 152=Word(table_address w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(table_address q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(nodup_app_disjoint _ _ (table_address q) NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End Qdmt.

Module Qcmo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaHN QdH QbI Qas Qn7 Qpx QaD QZ QiI Qaq Qbz Qby QEQ Q2I QNO Qahh Qaq7 QapF Qbl Qh0 QajS Qo8 Qa8 Qac Qaa QJ Qaf QQ QG QN QT QbVf Qcn QbH Qaw QY Qad Qae QHL Qbs QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa0w QarI QaxS Qayd Qay2 Qaou QazU QaDe QaE3 QaGM QaIC Qawl QaHg Qau8 QaJg QaO5 QaRQ QaVB QaWN QayH Qay1 QaX8 Qa15 Qa4J Qa4K Qa5Z Qa7e Qa8U QbaF QbfU QaST QaZw QaXO QaNX QaX6 QaX7 QaZx.

 

Import Qbsq QbLX Qdmt QaGL Qbhx Qam.
 
Definition dispatch_copy_txh {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\(forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem dispatch_through_delegation_copy_txh {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_copy_txh s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_copy_txh.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame_pair s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(state_frame gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(QHL.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before_pair gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(header_above_block gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog_txh copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.
End Qcmo.

Module Qdmu.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qrg.
Import Qaw Qbl.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import QgW Qam Qcn Qa2 QeM Qar QaR.
 
Theorem owned_message_record_set_peer {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall row' tab' x,List.In row' tx_rows ->gas_cell s tx(record_offset row')=Word tab' ->tab'<>tab ->contained_word tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->gas_cell s tx(record_offset row')=Word tab' ->tab'<>tab ->contained_word tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(row_binding_member s tx tx_rows fresh row' Tx InR)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset row')=Word(table_address q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(table_address q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists (old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(split_bound_lists old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r [<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qdmu.
