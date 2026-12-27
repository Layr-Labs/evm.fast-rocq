From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0023 ProofBatch0015 ProofBatch0035 ProofBatch0001 ProofBatch0042 ProofBatch0045 ProofBatch0024 ProofBatch0053 ProofBatch0016 ProofBatch0046 ProofBatch0069 ProofBatch0073 ProofBatch0009 ProofBatch0013 ProofBatch0004 ProofBatch0047 ProofBatch0018 ProofBatch0030 ProofBatch0005 ProofBatch0068 ProofBatch0070 ProofBatch0054 ProofBatch0043 ProofBatch0026 ProofBatch0022 ProofBatch0036 ProofBatch0056 ProofBatch0055 ProofBatch0012 ProofBatch0049 ProofBatch0038 ProofBatch0034 ProofBatch0006 ProofBatch0037 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0051 ProofBatch0044 ProofBatch0027 ProofBatch0061 ProofBatch0062 ProofBatch0058 ProofBatch0063 ProofBatch0057 ProofBatch0025 ProofBatch0003 ProofBatch0007 ProofBatch0020 ProofBatch0074 ProofBatch0059 ProofBatch0064 ProofBatch0071 ProofBatch0066 ProofBatch0019 ProofBatch0008 ProofBatch0011 ProofBatch0041 ProofBatch0028 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0067 ProofBatch0060 ProofBatch0072 ProofBatch0065 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qaay.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.
Import QcR.
Import QeY.
Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.

Import QZn QsU Qxp QdS QbV QaN.
Import QaAM Qxf QacO Q4c Qay Qb2 QmD QdA QbZ Qah ProtectedGlobal Qbt Qqa.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.


Lemma prefix_catalog_output {F}(s:state 64 F)bo arr pl rows n bs cell idx:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_output_state s bo arr idx.
Proof.
intros(_ & (j & J) & _) Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(journal_output_forget _ _ _ _ J).
Qed.
Lemma prefix_output_count {F}(s:state 64 F)bo arr idx:
request_output_state s bo arr idx ->gas_cell s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx (or_intror(or_introl eq_refl))))).
Qed.

 
Definition factory_allow f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "memzero") || bool_decide(f=strlit "htab_new").
Definition factory_names:=map strlit ["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition factory_member f:=existsb(fun k=>bool_decide(f=k))(factory_names++[strlit "trap_with"]).
Example checked_factory_family:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))factory_member)(functions guestAst)=true /\
forallb factory_member factory_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition factory_keys_ok(b:prog 64):=forallb(fun k=>forallb(Qah.entry_ok k factory_allow)(functions guestAst) &&keeps_key k factory_allow b)decoder_catalog_globals.
Example keys_alloc:factory_keys_ok(function_body guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.


Example keys_htab:factory_keys_ok(function_body guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.

Example keys_te:factory_keys_ok(function_body guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:factory_keys_ok(function_body guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
 
Definition ctor_floor:=fold_left add_arena_routine(map strlit ["memzero";"te_new";"msg_new"])block_factory_floor.
Lemma ctor_floor_sound {F} low:@credit_env(allocated_through low) F ctor_floor.
Proof. exact(fold_property add_arena_routine(@credit_env(allocated_through low) F)(@extend_credit_env _ (unrelated_heap_floor low) F)_ block_factory_floor(block_factory_floor_sound low)). Qed.


Definition ctor_name(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition ctor_body(env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
Lemma ctor_heap_prefix {F}(env:bool)(s t:state 64 F)ret:code s=guest_table ->
evaluate(ctor_body env,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\(w2n m<=w2n heap_limit ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[ctor_body]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(new_message_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.

Lemma factory_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f factory_names ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Section Factories.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(prefix_inv start bo arr pl rows n bs cells).







Definition allocator_site f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").



 





Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding(transaction_after_fresh false)).






 


End Factories.
End Qaay.

Module QKM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q84 QcC QJ2 Qaau Qau QaD Qbx Ql6 Qdp Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdh Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabS Qhk QcU.
Import Qabb.
Import QqB Qadp Qb6.
Import Qfe QaZ Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavV QdA Qbdl Qr4 Qhw Qa36 QaN Qbdm QdP QhT Qcb Qap.
Import Qoj QFp QEk Qbv.
Import Qad4 Q3T.
Import QadF.
Import QcN QAn.
Import Qak Qav QIR QbFE Qa0q QbO5 QbO6.
Import SourceSemantics.
Local Opaque guestAst.
Import QWM Qi6.
Import QaXG QbI Qi9 QXa Q2Y QIR QaiY QFp.
Import QbKt QaAh Qb01 Qao6 QSQ Q6M Qpt.
Import QHm QZ QY Qaj Qam QcLX QaNg QcLY Qce.
Import QG3 QmD Qe0 Qdr.
 
Theorem request_append_footprint {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
let slot:=(arr+idx*n2w 16)%w in
exists next,globals t=globals s |+(strlit "heap_ptr",ValWord next) /\
w2n hp+8<=w2n next<=w2n heap_limit /\
memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M Hp (oldhp & buf & bs & tab & H & Sk & Lo & Sp & (Bo & BoEnd & (old & Ptr & Fit & Hi) & Flds) & Rows) Ix Run slot.
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
rewrite Hp in Ptr;injection Ptr as <-.
destruct(Flds 56 arr (or_introl eq_refl))as(_ & A).
destruct(Flds 64 idx (or_intror(or_introl eq_refl)))as(_ & K).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(appended_payload_frame s t hp len rv M Hp Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->leaf_table_slot s bo off w ->leaf_table_slot pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }

assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(appended_descriptor_frame pub fin bo arr idx hp len rv Bp (Fields 56 arr ltac:(lia) A)(Fields 64 idx ltac:(lia) K) Blob Nn Ne Publish)as(G & Count & Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.

Import Qb2 Qa38.
Lemma journal_output_append {F}(s t:state 64 F)bo arr idx rv:
mapped s ->journal_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
journal_output_state t bo arr (idx+n2w 1)%w.
Proof.
intros M (hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap &
(B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows) Count Run.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx (or_intror(or_introl eq_refl)))as(_ & I).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(returning_append_owned s t hp bo arr idx bs tab (journal_output_regions key log bo arr)
len rv M H Hi Len B A I ltac:(lia) Fit Count (or_introl(or_intror(or_introl(conj eq_refl eq_refl))))
(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Rows Run)
as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first [split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v [E|[E|[]]];inversion E;subst;split;first [lia|assumption].
Qed.

Import QaG.
Lemma request_append_separate_words {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
forall b len,w2n b+len<=w2n hp ->segment_apart b len bo 72 ->segment_apart b len arr 128 ->
forall a,contained_word b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(request_append_footprint s t hp bo arr idx rv M H Output Ix Run)as(next & G & Span & Count & Keep).
destruct Output as(h & buf & bs & tab & Old & Sk & Lo & Gap & (B & BoEnd & top & Fields) & Rows).
destruct top as(q & Q & Fit & Hi).
unfold heap_ptr_at in H,Old;rewrite H in Old,Q;injection Q as <-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;
pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold segment_apart in Out,Arr;unfold contained_word in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.

Import Qar Qbj Qcq.
Lemma request_append_table_group {F}(s t:state 64 F)hp bo arr idx rv owns items:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
instance_group s hp owns items ->owns bo 72 ->owns arr 128 ->
exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\instance_group t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(request_append_footprint s t hp bo arr idx rv M H Out Ix Run)as(next & G & Span & Count & Frame).
exists next;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(group_data_frame s t hp next owns items Group ltac:(lia) D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready & Apart).
destruct(instance_span s hp q b len Ready Seg)as(_ & End).
apply(request_append_separate_words s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold segment_apart in *;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold segment_apart in *;tauto.
Qed.
End QKM.

Module QNt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qho QjV Qlg Qbd Qcw Qa2 QbW QbK Qby QFj QZ Qar Qbj Qcq QiM QaX QaG QbJ Qac QdA Qad Qa3 QaJ Qbw Qam QaD QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QKM Qe0 QmD Qb2 Qdr QQ QG QN QT Qae Qi9 Qaj QY QZ.

Local Lemma append_block_slots {F}(s t:state 64 F)bs (hp:word64) items:
w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[account_index_table])in *.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows account_index_table List.app List.In]in H.
repeat destruct H as[<-|H];try (vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs ((Dom & Slot) & Width & Stride) Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold gas_cell in *;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.

Theorem request_append_indexed_views {F}(s t:state 64 F)bs pl rows n bo arr idx rv:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
journal_output_state s bo arr idx ->w2n idx<8 ->
indexed_block_tables s bs pl rows n bo arr ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
indexed_block_tables t bs pl rows n bo arr /\
forall hp top segments records zones,heap_ptr_at s hp ->heap_ptr_at t top ->
block_catalog_views s hp bs segments records zones ->block_catalog_views t top bs segments records zones.
Proof.
intros M Bs J Ix (hp & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch) Run.
pose proof(journal_output_forget _ _ _ _ J)as Out.
destruct(J)as(old & key & l & bs0 & tab & Old & Sk & L & Cap & Low & Before & End & Gap & Fields & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Read as(Bs0 & Tab & Sp & Head & TabEnd & Away & Contents);rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(request_append_separate_words s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(request_append_footprint s t hp bo arr idx rv M H Out Ix Run)as(top & Gl & Grow & Count & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(BoR:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(ArrR:buffer_block_regions bs pl rows n log bo arr buf arr 128)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
destruct(request_append_table_group s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)
as(next & Next & Span & NewGroup).
unfold heap_ptr_at in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as <-.
assert(Header:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72 (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold segment_apart in *;tauto.
- specialize(Away arr 128 (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold segment_apart in *;tauto. }
assert(ReadyTop:instance_ready t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl D B _).
intros b len a Seg Cell.
destruct(instance_span s hp r b len (conj Base(conj W(conj Wide Content))) Seg)as(Begin & Bound).
apply(Keep b len Bound);[unfold segment_apart;right;lia|unfold segment_apart;right;lia|exact Cell].
}
assert(Binding:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items)
by(exact(append_block_slots s t bs hp items ltac:(lia) D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
* exact ReadyTop.
* split;[|exact Scratch].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
-- exact(Apart b len c k (or_introl Prefix) Segment).
-- right;pose proof(instance_span s hp r c k Ready Segment)as(_ & Bound);lia.
-- exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
- intros h z segments records zones Old Top (Peers & IndexView).
unfold heap_ptr_at in Old,Top;rewrite H in Old;injection Old as <-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as <-.
split.
+ intros other B' R' q In.
assert(other=items)by(exact(bound_instance_list_unique t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows (fun item InItem=>proj1(proj1 Group item InItem)) q In).
+ intros q Name Q.
assert(q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QNt.

Module QT8.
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
Import Qaj Qcp Qb2 QZ Qdr QY Qi9 QmD QaC Qa8 Qaf QU Qav QFl QaBF Qae Qam QN QaG QgZ Qad.
Open Scope N_scope.

Lemma receipt_counter_write {F}(s t:state 64 F)bo off name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
evaluate(accumulate off name,s)=(r,t) ->
globals t=globals s /\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[gas_load(strlit "bo")off;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _ <-;auto].
destruct(op_returns_word s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _ <-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QT8.

Module QcjI.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfr QaZ Q1G.
Import Qfz Qb1 QdW.
Import Qc4 QdM Qac.
Import QcV Q6M Qpt QMe QcC QaP Qai QaY.
Import QmD QG3 Qdr Qe0 Qam QlX.
Lemma ancestor_request_output {F}(s t:state 64 F)off v bo arr idx:
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->
has_word s(strlit "offset")off ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros Before O Run(hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
pose proof Rows as(B & Slot & Floor & TabGap & Fit & Sep & Shape).
pose proof(Sep bo 72 (or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold segment_apart in Apart.
pose proof(ancestor_return_frame s t bs off tab v B O ltac:(lia) Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (old & Pr & Span & Hi) & V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply frame_slot_offset;pose proof(w2n_lt old);lia).
unfold gas_cell;rewrite(proj2(ancestor_return_frame s t bs off _ v B O ltac:(rewrite Addr;lia) Run));exact W.
- apply(block_table_fields_frame s t hp bs tab _ Rows ltac:(now rewrite G) Dom Byte).
intros a Room _;exact(proj2(ancestor_return_frame s t bs off a v B O Room Run)).
Qed.
Lemma history_ancestor_output {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros Before M Run S;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(request_output_same z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(ancestor_request_output en z (n2w 1) val bo arr idx);[exact Before|unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(request_output_same s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End QcjI.

Module Qs7.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfr QaZ Q1G.
Import Qfz Qb1 QdW.
Import Qc4 QdM Qac.
Import QcV Q6M Qpt QMe QcC QaP Qai QaY.
Import QlX QcjI QMd QmD Qak6 QfQ Qdr Qoj.
Import QbZ Qb2 QY.
Lemma catalog_request_output_value {F}(s:state 64 F)bo arr pl rows n bs cell idx:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_output_state s bo arr idx.
Proof.
intros(_ & (j & J) & _) Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(journal_output_forget _ _ _ _ J).
Qed.
Lemma request_output_count_value {F}(s:state 64 F)bo arr idx:
request_output_state s bo arr idx ->gas_cell s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx (or_intror(or_introl eq_refl))))).
Qed.
End Qs7.

Module QVb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qho QjV Qlg Qbd Qcw Qa2 QbW QbK Qby QFj QZ Qar Qbj Qcq QiM QaX QaG QbJ Qac QdA Qad Qa3 QaJ Qbw Qam QaD QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QKM Qe0 QmD Qb2 Qdr QQ QG QN QT Qae Qi9 Qaj QY QZ.

Import QT8 Qcp QNt Qa8.

Theorem catalog_index_piece_frame {F}(s t:state 64 F)bs pl rows n bo arr hp top:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
indexed_block_tables s bs pl rows n bo arr ->
indexed_block_tables t bs pl rows n bo arr /\forall parts records zones,
block_catalog_views s hp bs parts records zones ->block_catalog_views t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix
(h & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Next:instance_group t top (buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy & Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:instance_ready t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index (conj Base(conj W(conj Wide Content))) b len Seg a Cell). }
assert(Binding:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items)
by(exact(QNt.append_block_slots s t bs hp items ltac:(lia) D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
* exact(Apart b len c k (or_introl Prefix) Segment).
* right;pose proof(instance_span s hp r c k Ready Segment)as(_ & Bound);lia.
* exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
- intros parts records zones (Peers & IndexView).
split.
+ intros other B' R' q In.
assert(other=items)by(exact(bound_instance_list_unique t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows (fun item InItem=>proj1(proj1 Group item InItem)) q In).
+ intros q Name Q;assert(q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QVb.

Module QVc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qho QjV Qlg Qbd Qcw Qa2 QbW QbK Qby QFj QZ Qar Qbj Qcq QiM QaX QaG QbJ Qac QdA Qad Qa3 QaJ Qbw Qam QaD QY.
Open Scope N_scope.

Import panLang.
Import Ast.
Import QKM Qe0 QmD Qb2 Qdr QQ QG QN QT Qae Qi9 Qaj QY QZ.

Import QT8 Qcp QNt Qa8.

Import QVb.
Theorem catalog_window_index {F}(s t:state 64 F)bs pl rows n bo arr hp top low:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
indexed_block_tables s bs pl rows n bo arr ->
indexed_block_tables t bs pl rows n bo arr /\forall parts records zones,
block_catalog_views s hp bs parts records zones ->block_catalog_views t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(catalog_index_piece_frame s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a [L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:buffer_block_regions bs pl rows n log bo arr buf (n2w 88)(w2n bs+80-88))
by(unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_ & Sep).
pose proof(instance_span s hp q b len Rdy Seg)as(Min & Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep (n2w 88)(w2n bs+80-88)b len Front Seg);unfold segment_apart in Sep;
change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Key & _ & Order & R & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q Ready)
(fresh_instance_is_reusable s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(instance_span s hp r b len Ready Seg)as(Begin & Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End QVc.

Module QVh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Lemma catalog_read_table_frame {F}(s t:state 64 F)hp top bs tab owns:
owned_block_read_layout s hp bs tab owns ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w ->
(forall a,instance_ready s hp(address_table tab a) ->forall b len,
instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
owned_block_read_layout t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(block_address_instance s hp bs tab owns R)as(a & Ready & Apart).
destruct Ready as(Base & Width & Wide & Content).
assert(New:instance_ready t top(address_table tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content))) b len Seg x In). }
destruct R as(Bs & (D & W) & Floor & Gap & Fit & Sep & _).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(address_instance_as_table t top tab a owns New Apart).
Qed.
Theorem catalog_owned_words_frame {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall tab,gas_cell s bs 72=Word tab ->forall a,instance_ready s hp(address_table tab a) ->
forall b len,instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
(forall dir parts records zones floor,catalog_directory s hp dir parts records zones ->
block_catalog_views s hp bs parts records zones ->catalog_address_floor dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->catalog_protected_region parts records zones cell 8 ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_index_piece_frame s t bs pl rows n bo arr hp top H Top (proj1 Span) ltac:(lia) D B Header Peer Builder ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite OutputWord;[exact Value|destruct In as[[= E _]|[[= E _]|[]]];lia].
* apply(catalog_read_table_frame s t hp top bs tab _ Read (proj1 Span) ltac:(key_eq Names) D B).
-- apply Header;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End QVh.

Module QtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell :word 64 ->Prop:=
| read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell (pl+n2w off)%w
| read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell (bo+n2w off)%w
| read_block a:contained_word bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a
| read_table tab b len a:instance_ready s hp tab ->instance_segments tab b len ->contained_word b len a ->
((exists log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\List.In tab items) \/
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address tab)) \/
exists dir arrays,gas_cell s bs 72=Word dir /\tab=address_table dir arrays) ->
catalog_read_word s hp bs pl rows n bo arr cell a
| read_directory dir parts records zones floor b len a:catalog_directory s hp dir parts records zones ->
block_catalog_views s hp bs parts records zones ->catalog_address_floor dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->catalog_protected_region parts records zones cell 8 ->
directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->
catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem catalog_read_word_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(catalog_owned_words_frame s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma catalog_read_word_below {F}(s:state 64 F)hp bs pl rows n bo arr cell:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp ((Bs & PlLo & PlEnd & _) & (idx & h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read) & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
destruct Out as(_ & _ & (q & Ptr & Fit & _) & _);unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold contained_word in C;lia.
- destruct(instance_span s hp r b len Ready S);unfold contained_word in C;lia.
- pose proof(directory_piece_bounds s hp dir parts records zones Cat b len Piece);unfold contained_word in C;lia.
Qed.
End QtY.

Module Q61.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.


Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.
Import QaAM Qaay Qxf QtY QacO QZn Qah QbZ Qbt Qbu QaL QcOd Qbp QeY Quk QcR Qyn QG3 QlR.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Section Frozen.
Context {F:Type}.
Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Definition frozen_core(t:state 64 F):=
mapped t /\be t=be m /\(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) /\
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,memory_globals x=memory_globals t /\frozen_core x.
Lemma frozen_same s t:memory_globals t=memory_globals s ->frozen s ->frozen t.
Proof. intros E(x & Ex & Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:state_frame t=state_frame s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold memory_globals;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma frozen_core_at t:mapped t ->be t=be m ->frozen t ->frozen_core t.
Proof.
intros Mt Bt(x & E & (Mx & Bx & (top & Top & Span) & Reads & Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold heap_ptr_at;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma frozen_of_core t:frozen_core t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.

Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:heap_ptr_at m h0.

Lemma frozen_inv t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(frozen_core_at t Mt Bt Ft)as(_ & _ & (top & Top & Lo & Hi) & Reads & Keys).
destruct Im as(Out & All);destruct Cells as(c0 & C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->prior_withdrawal_catalog t bo arr pl rows n bs c).
{ intros c Hc;apply(catalog_read_word_frame m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt);
[exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(prefix_catalog_output t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold gas_cell;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(prefix_output_count m bo arr _ Out).
Qed.

Lemma frozen_below c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(catalog_read_word_below m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.

 
Lemma frozen_step u t hu:frozen_core u ->heap_ptr_at u hu ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n hu<=w2n top<=w2n heap_limit) ->
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core t.
Proof.
intros(_ & _ & (top & Top & Lo & _) & Reads & Keys)Hu Mt Bt(top' & Top' & Lo' & Hi')Low K.
unfold heap_ptr_at in Top,Hu;rewrite Hu in Top;injection Top as <-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(frozen_below c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
 
Lemma frozen_step_low u t:frozen_core u ->mapped t ->be t=be m ->globals t=globals u ->
(forall a,w2n a<w2n h0 ->memory t a=memory u a) ->frozen_core t.
Proof.
intros(_ & _ & (top & Top & Span) & Reads & Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold heap_ptr_at;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(frozen_below c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.

 
Lemma allocator_effect {F}(u t:state 64 F)f args b ls rt ret hu:
allocator_site f=true ->mapped u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->heap_ptr_at u hu ->w2n hu<=w2n heap_limit ->
(exists top,heap_ptr_at t top /\w2n hu<=w2n top<=w2n heap_limit) /\
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold allocator_site in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs & _ & L & _).
assert(Body:exists g,(exists ps sh,FLOOKUP guest_table f=Some(ps,(function_body g,sh))) /\factory_keys_ok(function_body g)=true /\
(f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=block_factory_name k) /\
(f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=ctor_name env /\function_body g=ctor_body env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g & (ps & sh & Fn) & Kg & Blk & Ctor).
assert(Eb:b=function_body g)by exact(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 decoder_catalog_globals ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold factory_keys_ok in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);
apply Bool.andb_true_iff in Kg as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Ctor Fc)as(env & -> & _).
assert(Floor:ctor_floor(ctor_name env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(ctor_floor_sound(w2n hu)(ctor_name env)Floor vs b ls rt L'(dec_clock u)t ret Mu
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Ctor Fc)as(env & _ & Eg);rewrite Eb,Eg in Run.
destruct(ctor_heap_prefix env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p & P & Keep).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock u))hu)by exact H.
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as <-.
intros a Lo;exact(Keep Limit a Lo).
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
 
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).





 
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Variable target:prog 64.


End CutSpine.

Section Sites.
Context {F:Type}.
Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis H0:heap_ptr_at m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).






End Sites.

 
End Q61.

Module Q9Q.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.
Import QcR.

Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.
Import Q61 QaAM Qaay Qxf QtY Qa9 Qcj Qch Qce Qcl QcK Qdx Qay Qbu QcD Qly Qae Qat QbP Qxp QsU Qbt Quk QeY.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition tracked_alloc f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit ["te";"m";"al_addrs"].
Definition fresh_target(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition fresh_mark(p:prog 64):=match p with panLang.Store a _=>fresh_target a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition keep_in(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition fresh_addr(env:list varname)(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env && (w2n c<=?4096)
|Var Local x=>existsb(fun k=>bool_decide(x=k))env |_=>false end.
Lemma fresh_addr_inv env(a:exp 64):fresh_addr env a=true ->
(exists x,a=Var Local x /\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env /\w2n w<=4096).
Proof.
unfold fresh_addr;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H & Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k & In & E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fr env a && fr(keep_in a env)b
|If _ a b=>fr env a && fr env b
|While _ b=>fr(keep_in b env)b
|Dec y _ _ b=>fr(drop y env)b
|DecCall y _ f _ b=>fr(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end
|panLang.Store a _=>negb(fresh_target a) || fresh_addr env a
|_=>true end.
Definition fresh_ok {F} low(env:list varname)(s:state 64 F):=
forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n heap_limit.
Lemma fresh_ok_keep {F}(s u:state 64 F)low env pr:fresh_ok low env s ->
(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->fresh_ok low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I & Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.

 
Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=guest_table ->tracked_alloc f=true ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
heap_ptr_at s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs & _ & L & _).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock s))hp)by exact H.
unfold tracked_alloc in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nv & _ & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock s))u nv val C ltac:(unfold has_word;exact Ln)Run)
as(p & P & _ & _ & -> & _).
unfold heap_ptr_at in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_message_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.

Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fr];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.

Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).

 
Fixpoint has_mark(p:prog 64):bool:=fresh_mark p || match p with
|Seq a b|If _ a b=>has_mark a || has_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_mark b |_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with
|Seq a b|If _ a b=>callees a++callees b
|While _ b|Dec _ _ _ b=>callees b
|DecCall _ _ f _ b=>f::callees b
|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[] end
|_=>[] end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad || existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l) end.
Definition marked_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_mark(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f marked_callers).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(excluded_entry fresh_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(excluded_entry no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition tracked_observer(p:prog 64):=match p with DecCall _ _ f _ _=>tracked_alloc f|_=>false end.
Example tracked_observer_checked:forallb(excluded_entry tracked_observer Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.

Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u body_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.

 
End Q9Q.

Module QbrL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx Qa1.
Definition destination_key:=panLang.Load One(message_slot 32).











Local Opaque destination_key.
End QbrL.

Module QbrM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx Qa1.
Import Qa0 Qly Qci Qbl8.
Definition destination_operand(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.


Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with
|Seq a b=>destination_fields lo hi a &&destination_fields lo hi b|panLang.Skip=>true
|Store a e=>match fixed_offset(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&destination_operand e|_=>false end
|_=>false end.
End QbrM.

Module QbrN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx Qa1.
Import QbrL QbrM Qwd Qa0.
Import Qbl8 Q4E.
Definition recipient_choice:=match after_storage_warming with Seq _ (DecCall _ _ _ _ (Seq branch _))=>branch|_=>panLang.Skip end.
Definition recipient_test:=Cmp Equal(panLang.Load One(increment(strlit "tx")(n2w 152)))(Const(n2w 0)):exp 64.
Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End QbrN.

Module Qbvg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Definition contract_digest_binding:=match find_binding(strlit "h")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_digest_tail:=match contract_digest_binding with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition contract_hash_input:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition contract_hash_length:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition contract_hash_call:=discard "keccak256"[contract_hash_input;contract_hash_length;loc "h"].
Definition contract_copy_call:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma contract_digest_shape:contract_digest_binding=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]contract_digest_tail /\
contract_digest_tail=Seq contract_hash_call(Seq contract_copy_call(heap_scope_exit(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem contract_digest_frame {F}(s t:state 64 F) ret st pad h out mark frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "h")h ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->hash_permissions frame st pad h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_tail,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 contract_digest_shape) in Run.
destruct(returning_sequence contract_hash_call _ _ _ _ eq_refl Run) as(u & Hash & After).
destruct(returning_sequence contract_copy_call _ _ _ _ eq_refl After) as(v & Copy & Done).
unfold heap_scope_exit in Done;destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl Done) as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) as Cv.
destruct(hash_call_length_operand s u _ _ _ C Hash) as(len & Len).
pose proof(word_keccak_call_frame s u contract_hash_input contract_hash_length (loc "h") st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own) as Hashed.
pose proof(discard_call_locals _ _ _ _ Hash) as Lu;pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact Out).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v (loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20)) out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Ro Copy) as Writes.
destruct(release_mark_effect v z mark Cv Mv Release) as(_ & Mem & G).
apply returned_empty_locals in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(frame_byte_range u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbvg.

Module QbjJ.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN Qes QacK.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem list_header_output_range {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->
w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D,L in Tail;cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
apply(rlp_header_output_range entry z dst len ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbjJ.

Module QbGr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Import Qbvg QarY QbjJ Qj6 QacK Qag.
Definition contract_header_binding:=match find_binding(strlit "hl")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_header_call:=discard "rlp_encode_list_header"[contract_hash_input;loc "payload"].
Example contract_header_shape:contract_header_binding=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq contract_header_call contract_digest_binding).
Proof. reflexivity. Qed.
Lemma contract_header_store {F}(s t:state 64 F) buf width:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(contract_header_call,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s contract_hash_input=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width))) in Hl;unfold contract_hash_input;cbn [eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[contract_hash_input;loc "payload"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite Dst in Args;destruct(eval s(loc "payload")) as[v|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9) by(apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width) by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(returning_list_header st z dst rv C ltac:(unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ltac:(lia) Body) as(k & _ & _ & G & Mem) end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End QbGr.

Module QbK0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Import Qbvg QbU.
Theorem contract_digest_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 contract_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(contract_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.
End QbK0.

Module QbPN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Import Qbvg QarY QbjJ Qj6 QacK Qag.
Import QjD QbGr QbK0 QbU.
Theorem contract_header_digest {F}(s t:state 64 F) buf payload h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_header_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(loc "payload")=Some(ValWord payload)) in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s)) z _ C Measure) as Data.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")payload) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z payload result C L Measure) as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
destruct(returning_sequence contract_header_call _ _ _ _ eq_refl Next) as(u & Store & Tail).
destruct(contract_header_store b u buf width Cb ltac:(apply bind_other;[discriminate|exact Buf]) ltac:(apply bind_same) Small BufRoom Store) as(G & Keep).
assert(Gu:globals u=globals s) by exact(eq_trans G (f_equal snd Data)).
pose proof(discard_call_locals _ _ _ _ Store) as Loc.
apply(contract_digest_allocation u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) Cb).
- unfold heap_ptr_at;rewrite Gu;exact Hp.
- exact Fit.
- unfold keccak_scratch_layout;rewrite Gu;exact Layout.
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(frame_below frame buf (memory b) (memory u) Keep Low).
change(holds frame(memory z));rewrite (f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End QbPN.

Module QbPO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Import Qbvg QarY QbjJ Qj6 QacK Qag.
Import QjD QbGr QbK0 QbU.
Import QgZ QbPN QL0 QLZ.
Definition contract_word_call:=width_call(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition contract_payload:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)]) contract_header_binding.
Definition contract_nonce_suffix:=Seq contract_word_call(Seq cursor_advance contract_payload).
Definition contract_address_bytes:=match find_binding(strlit "w")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:contract_address_bytes=DecCall(strlit "w")One(strlit "rlp_encode_bytes")
[loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance contract_nonce_suffix).
Proof. reflexivity. Qed.
Theorem contract_nonce_digest {F}(s t:state 64 F) p buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_nonce_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(returning_sequence contract_word_call _ _ _ _ eq_refl Run) as(v & Call & Rest).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Rest) as(u & Advance & Pay).
assert(Emit:evaluate(emit_word(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq contract_word_call cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(word_emission_range s u p (loc "nonce") C P Pr Emit) as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay) as(val & last & Sub & Tail & ->).
destruct(op_returns_word _ _ _ _ Sub) as(payload & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit) C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
apply(contract_header_digest b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(heap_ptr_at u h);unfold heap_ptr_at;rewrite G;exact Hp.
- change(keccak_scratch_layout u st pad frontier);unfold keccak_scratch_layout;rewrite G;exact Layout.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "buf") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply bind_same.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "out") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Out.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "mark") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(frame_below frame buf (memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End QbPO.

Module Qb1L.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Import Qbvg QarY QbjJ Qj6 QacK Qag.
Import QjD QbGr QbK0 QbU.
Import QbPN QL0 QLZ.
Import QbPO QGn.
Theorem contract_bytes_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")(buf+n2w 9)%w ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_address_bytes,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w) in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(loc "addr")) as[arg|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9) by(unfold p;apply frame_slot_offset;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) result C D Nn ltac:(vm_compute;discriminate) ltac:(lia) Encode) as(k & Bound & -> & G & Writes).
change(1<=k<=21) in Bound.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Next) as(u & Advance & Tail).
destruct(advance_by_width s z u p k P Advance) as(NextP & Gu & Mu).
assert(Glob:globals u=globals s) by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
apply(contract_nonce_digest u last (p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Glob;exact Hp.
- unfold keccak_scratch_layout;rewrite Glob;exact Layout.
- unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Buf].
- unfold has_word;rewrite(framed_sound (strlit "out") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite(framed_sound (strlit "mark") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Mark].
- rewrite Mu;apply(frame_below frame buf (memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb1L.

Module Qa5H.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaXH QjB.
Import Qa79 Qa8a QaSH Qa93 Qjq QbG Qey QjQ.
Import QaXI QaG Qvr QXb QiU.
Import Qab Qvx.
Import Qa0 Qly Qci Qbl8.
Import QbrL QbrN QbrM Qwd.
Import Qa1 QadT QdD QeF QZE QOA.
Import Qbvg QarY QbjJ Qj6 QacK Qag.
Import QjD QbGr QbK0 QbU.
Import QbPN QL0 QLZ.
Import QbPO QGn.
Import Qb1L QlG.
Theorem contract_address_preserves_journals {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 64) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next) as(v & end_ & V & Tail & ->).
assert(Buf:has_word b(strlit "buf")hp) by apply bind_same.
change(eval b(increment(strlit "buf")(n2w 9))=Some v) in V;rewrite(increment_eval _ _ _ _ Buf) in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a) in * end.
apply(contract_bytes_digest u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals u) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals u) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_other;[discriminate|exact Buf].
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold u,b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016) in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u) with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qa5H.

Module QP8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.
Import QcR.

Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.
Import Q61 Q9Q QaAM Qaay Qxf QtY Qa9 Qcj Qch Qce Qcl QcK Qdx Qay Qbu QcD Qly Qae Qat QbP Qxp QsU Qbt Quk QeY Qah Q4c QZn QaG QdD QeF QsM QbU Qa5H QlC Qa8 Qap Qa1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition exp_base(e:exp 64):option varname:=match e with
|Var Local x=>Some x |Op asm.Add(Var Local x::_)=>Some x |_=>None end.
Definition dest_base(f:funname)(args:list(exp 64)):option varname:=
if bool_decide(f=strlit "memcpy") then match args with d::_=>exp_base d|_=>None end
else if bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address") then
match args with [_;_;d]=>exp_base d|_=>None end else None.
Definition call_names:=map strlit ["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match dest_base f args with
|Some x=>negb(memb x call_names) || memb x env |None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fw env a && fw(keep_in a env)b
|If _ a b=>fw env a && fw env b
|While _ b=>fw(keep_in b env)b
|Dec y _ _ b=>fw(drop y env)b
|DecCall y _ f args b=>dest_ok env f args && fw(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o f args=>dest_ok env f args && match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end
|_=>true end.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>match dest_base f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p || match p with
|Seq a b|If _ a b=>has_call_mark a || has_call_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_call_mark b |_=>false end.
Definition call_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition call_clean f:=negb(memb f call_callers).
Example call_clean_marks:forallb(excluded_entry call_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(excluded_entry no_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition fresh_writers:=map strlit ["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l)) end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::fresh_writers).
Definition writer_member f:=memb f writer_family.
Example writer_family_closed:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))writer_member)(functions guestAst)=true /\
forallb writer_member fresh_writers=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition writer_keys_ok(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qah.entry_ok k allow)(functions guestAst) &&
keeps_key k allow b)keys.
Definition hash_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"memcpy";"keccak256"]).
Definition hash_member f:=memb f hash_family.
Example memcpy_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:writer_keys_ok writer_member decoder_catalog_globals(function_body guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition sponge_allow f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qah.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma writer_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f fresh_writers ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Lemma memcpy_keep {F}(u z:state 64 F)args b ls rt r low:code u=guest_table ->
QJ.entry_call u(strlit "memcpy")args b ls rt ->
(forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
low<=w2n dv /\w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo & Room & Fit).
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(copied_range en z dv(w2n nv)r ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.

Lemma keccak_keep {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=guest_table ->
QJ.entry_call u(strlit "keccak256")args b ls rt ->
FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
(forall a,R a ->w2n st+200<=w2n a /\w2n pad+136<=w2n a) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+32<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
assert(Perm:hash_permissions frame st pad ov).
{ unfold hash_permissions,overlaps_bytes;cbn[cells frame sender_snapshot].
split;[|split];intros a Ra(Hi & Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(word_keccak256_preserves_frame en z st pad ov(w2n nv)r Cu Kst Kpd
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)
(w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.

Lemma contract_keep {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=guest_table ->
QJ.entry_call u(strlit "compute_contract_address")args b ls rt ->
keccak_scratch_layout u st pad sponge_frontier ->heap_ptr_at u hp ->w2n hp<=w2n heap_limit ->
(forall a,R a ->w2n sponge_frontier<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+20<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\heap_ptr_at z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>
destruct(contract_address_preserves_journals en z hp ov st pad sponge_frontier r frame Cu Hp Fit Layout
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low
ltac:(intros a Ra(Hi & Lo);pose proof(Out a Ra);unfold overlaps_bytes in *;lia)(fun a _=>eq_refl)Run)as(Kept & Hz) end.
exact(conj Kept Hz).
Qed.

 
Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma writer_step env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fw];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem writer_sound env q(u:state 64 F):fw env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(writer_step env' p s q u R A' O' L).
Qed.
End WriterTracker.

Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).
Definition memcpy_shape(args:list(exp 64)):=match args with d::_=>match exp_base d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with [_;_;Var Local x]=>memb x call_names|_=>false end.
Definition site_shape(q:prog 64):=match q with
|panLang.Call _ f args|DecCall _ _ f args _=>
(negb(bool_decide(f=strlit "memcpy")) || memcpy_shape args) &&
(negb(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address")) || out_shape args)
|_=>true end.







Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).

Lemma frozen_step_reads u t:frozen_core bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) ->(forall a,R a ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core bo arr pl rows n bs cells m h0 t.
Proof.
intros(_ & _ & _ & Reads & Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.

Lemma writer_keys(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=guest_table ->writer_keys_ok allow keys(function_body g)=true ->
evaluate(function_body g,set_locals ls(dec_clock u))=(r,t) ->
forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.

Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

 
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma writer_site_shape q f args:site_shape q=true ->calls_here q f args ->
(f=strlit "memcpy" ->memcpy_shape args=true) /\
(f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[site_shape]in A;apply Bool.andb_true_iff in A as(A1 & A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.



Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma out_dest(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->
extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as <-;cbn in N2;injection N2 as ->;reflexivity.
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.



End FrozenWriters.

 
End QP8.

Module QbPP.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QaL Qb7 Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QalA.
Import QJK Qi4.
Import QKq.
Import QaBF Qme Qbu Qa5 Qo1 Qck QbX QeW Qa4c QbN Qbn QvT Qay.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition encoded_store_mark (high:bool)(q:prog 64):=match high,q with
| false,Store _ (RField 0 (Var Local k))
| true,Store _ (RField 1 (Var Local k))=>bool_decide(k=strlit "enc")
| _,_=>false end.
End QbPP.

Module QBd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Definition misses_block_instances {F}(s:state 64 F) hp bs pl rows n bo arr dst:=
forall log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->forall b len,instance_segments q b len ->~contained_word b len dst.
End QBd.

Module QaN1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.


Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.
Import Q61 Q9Q QP8 QaAM Qaay Qxf QtY Qky Qbu QaL QlR Qbp QeY Quk QcR Qyn Qbt QbU Qap QaP Qtg.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition aa_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")|_=>false end.
Definition mark_aa p:=process_message_binding p || aa_binding p.
Local Abbreviation full:=(transaction_after_fresh false).
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example body_aa_cut:body_aa=before_mark mark_aa body.
Proof. vm_compute;reflexivity. Qed.











 
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem cut_path_preserves_head u p s:caller_path mark target u p s ->
reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.

 



 
Lemma reached_aa_image {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u /\cut_image mark_aa src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark mark_aa body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site & Path & Rel);destruct(cut_child _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma reached_aa_store {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(reached_aa_image m _ u R)as(src & Path & [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(mark_aa _);try discriminate E;injection E as -> ->;exact Path.
Qed.









Lemma split_reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.

 



 
End QaN1.

Module QZ9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.
Import QcR.
Import QeY.
Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.
Import QaN1 Q61 Q9Q QP8 QaAM Qaay Qxf QtY Qky Qbu QaL QlR Qbt QbU Qap Qbw Qb9 QaX QalF Qdy Qax QaP Qbc QG QiC QcH Qai QgY QbN Qit.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=
if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma caller_path_first {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];
destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(transaction_after_fresh false).
Definition aa_node:=Eval vm_compute in match first_mark mark_aa(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition aa_cont:=match aa_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.


Example aa_node_shape:aa_node=DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 32)aa_cont.
Proof. vm_compute;reflexivity. Qed.

Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).



End Constructor.

 
Lemma reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.



Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
 
End QZ9.

Module QcjJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaN Qgu.
Import QYu QhO QjB.


Import QXl Qab.
Import QsU Q2W.
Import Q3k QZE QaG QbU QdD QeF QlG QTC Qhf.
Import Q1x Qa1 Qa0 Q0j Qgb.
Import QBm Qap.
Import Qng Qfj QZ QU QbQ.
Import asm.
Import Q3H QsB QaB QOA QTU.
Import QXZ QZH Qa9 QcR Qpn QdR Qls QaV QB0 QP8 Q9Q Qky QbPP QBd QvT QaM Qba.
Lemma inner_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_copy_body,s)=(None,t) ->key_area initial keys t.
Proof.
intros (M & Keys & (k & K & R) & W) Run.
destruct(key_copy_iteration s t keys k M Keys K R Run) as(Kv & Room & Keep).
split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;rewrite(QaM.framed_sound (strlit "al_keys") key_copy_body eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma outer_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_outer_body,s)=(None,t) ->key_area initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))),u)=(None,v)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(x & a & X & A & ->).
destruct(normal_decl _ _ _ _ _ _ A) as(y & b & Y & B & ->).
destruct(normal_decl _ _ _ _ _ _ B) as(z & c & Z & C & ->).
destruct(seq_done _ _ _ _ C) as(d & Loop & Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:key_area initial keys st) by(apply(key_area_locals initial u _ keys Area (proj1 Area));unfold set_var,set_locals;cbn [locals];rewrite ?FLOOKUP_UPDATE;reflexivity) end.
pose proof(inner_keys_safe initial _ d keys E Loop) as Mid.
destruct(assignment_state _ _ _ _ Next) as(w & V & ->).
apply(key_area_locals initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.

Definition copy_site(high:bool):prog 64:=if high then copy_call key_payload_expr(snd key_copy_sources)(panLang.Const(n2w 32))
else copy_call key_address_expr(fst key_copy_sources)(panLang.Const(n2w 20)).
Definition key_copy_leaf(p:prog 64):=match p with
|panLang.Call _ f (a::_)=>bool_decide(f=strlit "memcpy") && match exp_base a with
|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma copy_leaf_in {F} p(s u:state 64 F)high:
lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites key_copy_leaf p).
Proof. intro P;apply(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma copy_inner_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_inner_guard key_copy_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_inner_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_copy_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(inner_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_copy_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (Mx & Ks & (k & K & Room) & _) & _ & _ & Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Left|(mid & Put & Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(z & v & Edge & _)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad & _)|[Second|(z & E & Rest)]];[destruct high;discriminate Bad| |].
+ destruct(lreach_first _ _ _ _ Second)as[(_ & ->)|(z & v & Edge & _)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(discard_call_locals _ _ _ _ Put)).
exists k;unfold has_word;rewrite Loc;auto.
+ pose proof(copy_leaf_in _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Lemma copy_outer_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_outer_guard key_outer_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_outer_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_outer_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(outer_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_outer_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & Ax & _ & _ & Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(acc & _ & D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad & _)|(ns & _ & D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad & _)|(j & _ & D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad & _)|[Loop|(z & _ & Inc)]];[destruct high;discriminate Bad| |].
- eapply(copy_inner_site initial _ u keys high);[|exact Loop].
apply(key_area_locals initial x _ keys Ax (proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Import Qme Qa5 QaN1 QaAM Qxf QG QbZ QhZ Qch Qad Qub QkF QZ9 Qbt.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition cut_key_tail:=before_mark process_message_binding key_allocation_tail.
Definition cut_key_fields:=before_mark process_message_binding fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Definition memcpy_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example ordinary_copy_sites:filter memcpy_site sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then
[key_payload_expr;snd key_copy_sources;panLang.Const(n2w 32)] else
[key_address_expr;fst key_copy_sources;panLang.Const(n2w 20)].
Lemma copy_bounds_from_cursor {F}(s:state 64 F)keys k high vs dv nv:
has_word s(strlit "al_keys")keys ->has_word s(strlit "k")(n2w k) ->key_cursor_room keys k ->
extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,copy_args high=d::rest ->exp_base d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold key_cursor_room in Room;change heapEnd with 33806089704 in Room.
set(base:=indexed_word keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s key_address_expr=Some(ValWord base))by(exact(indexed_eval s _ _ _ _ _ Keys K)).
assert(E:eval s key_payload_expr=Some(ValWord(base+n2w 20)%w)).
{ unfold key_payload_expr;cbn [eval extra.OPT_MMAP];unfold has_word in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)eqn:Src end;
cbn[eval];intros V A N;try discriminate V;injection V as <-;cbn[nth_error]in A,N;injection A as <-;injection N as <-.
all: split;[intros d rest x ak [= <- <-] [= <-] Ak;unfold has_word in Keys;rewrite Keys in Ak;injection Ak as <-;lia|
change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q sites_aa ->calls_here q(strlit "memcpy")args ->
memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.
End QcjJ.

Module QJM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb3 QkO QaZ Qbq.
Import QGq Qnw QTW QSd QHZ Qaa QbB Qbm QaY Qac QaP.
Theorem decoder_before_dispatch_frame {F}(start u:state 64 F):mapped start ->reached QG.entry_call start tx_call u ->
exists iter ls rv last,reached QG.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
QJ.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
state_frame u=state_frame last /\clock u=clock last.
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.

Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached QG.entry_call start tx_decoder_body u ->
evaluate(tx_decoder_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached QG.entry_call start tx_body u ->
evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma prior_iteration_invariant init head j:
mapped start ->reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->
earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(prefix_loop_path _ _ _ Hist)as Loop.
assert(At:reached QG.entry_call start tx_loop prior)
by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(transaction_iteration_invariant I Frame start lower Decode Body (dec_clock prior) s M Iter H0 Cut).
apply(Frame prior (dec_clock prior) eq_refl);apply (IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem reached_transaction_entry_invariant en:
mapped start ->reached QG.entry_call start tx_body en ->lower<=clock en ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(reached_transaction_caller_edge start en M Root)as(u & Site & Called & _).
assert(Fen:state_frame en=state_frame u)by(inversion Called;subst;reflexivity).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Called))as Tcall.
destruct(decoder_before_dispatch_frame start u M Site)as(iter & ls & rv & last & At & To & Enter & Run & Fu & Cu).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(prior_iteration_invariant init head j M R Hist T (Seed init R))as Ih.
assert(Rd:reached QG.entry_call start tx_decoder_body(set_locals ls(dec_clock(dec_clock head))))
by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head (set_locals ls(dec_clock(dec_clock head))) eq_refl Ih))as Iz.
exact(Frame last en (eq_trans Fen Fu) Iz).
Qed.
End Prefix.
End QJM.

Module QB9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Lemma ordinary_mark_layout_extend {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra (regions:word 64->N->Prop) hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
(forall b len,regions b len ->extra b len \/
(88<=w2n b /\24<=len /\w2n hp<=w2n b /\w2n b+len<=w2n next)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions last.
Proof.
intros (G & Bounds & ExtraApart) Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in *.
destruct G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+ intros top H b len E;unfold heap_ptr_at in H;rewrite Stop in H;injection H as <-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+ intros top os fs H B T Gr' item I.
destruct(record_groups_agree last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_ & _ & Above & _)].
* exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
* pose proof(instance_span en hp item d size (proj1(proj1 Gr item I)) Seg).
unfold segment_apart;lia.
Qed.

Lemma ordinary_mark_layout_older {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(ordinary_mark_layout_extend en last bs pl rows n bo arr tx log buf extra extra hp next
L G H T Grow Dom Byte Old (fun _ _ R=>or_introl R)).
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
intros b len a E [L H];destruct(EF b len E)as(A & B).
specialize(Bounds hp (proj1 Dir) b len E);apply Keep;lia.
Qed.

Import Qah QT QhY Qhe Qbb.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Lemma optional_nibble_stable:keeps_key nibble_key after_mpt_calls optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) _ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib.
Qed.
End QB9.

Module QbjK.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Example early_sender_exclusion:forallb(excluded_entry sender_alloc_origin early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_sender {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site sender_alloc_origin early_calls a=true ->sender_alloc_origin p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem sender_allocation_sponge {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
sender_alloc_origin p=true ->reached QG.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_sender first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_sender sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_sender sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qah.
Theorem sender_descendant_sponge {F}(start alloc u:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_allocation alloc ->
reached sender_allocation alloc p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B At Path;destruct(sender_allocation_sponge start alloc sender_allocation M B eq_refl At)as(S & P & Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys)as(Cs & Cp).
unfold keccak_scratch_layout;rewrite(proj2(reached_keeps_key _ _ Cs _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_st") after_keccak_init sender_allocation=true) Path)),
(proj2(reached_keeps_key _ _ Cp _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_pad") after_keccak_init sender_allocation=true) Path));auto.
Qed.

Theorem sender_body_sponge {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Site;destruct(recover_route _ _ _ _ start u recovery_sender_route (proj1 M) Site)as(s & At & p & z & [= <-] & Edge & _ & <-).
exact(sender_descendant_sponge start s z sender_body M B At (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)).
Qed.
End QbjK.

Module Qdev.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qit Qkr QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.
Import Qvb QcX Qyz Qg7 Qcs QgO Qaa.
Import Qaux Qap Qbs Qa5 QZ Qdj QGE Qyi.
Definition recover_public_call:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";
Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition derive_address_call:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq address_release(panLang.Return(panLang.Const(n2w 0))).
Definition recovery_tag:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma public_call_keeps_scratch {F} (s t:state 64 F) st pad frontier:
code s=guest_table ->keccak_scratch_layout s st pad frontier ->
evaluate(recover_public_call,s)=(None,t) ->keccak_scratch_layout t st pad frontier.
Proof.
intros C (S & P & Bound) E;destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys) as (Cs & Cp).
unfold keccak_scratch_layout;rewrite(run_keeps_key _ _ Cs (recover_public_call,s) C eq_refl _ _ E),
(run_keeps_key _ _ Cp (recover_public_call,s) C eq_refl _ _ E);auto.
Qed.
Import Qajv Qcz.
Theorem recovery_preserves_reached_frame {F} (s t:state 64 F) tx cid hp sender st pad frontier ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender ->
(forall (entry last:state 64 F) value,reached recovery_routine s public_key_routine entry ->code entry=guest_table ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 72))) ->
keccak_scratch_layout entry st pad frontier ->evaluate(public_key_routine,entry)=(Some(panSem.Return value),last) ->
holds frame(memory entry) ->holds frame(memory last)) ->
evaluate(recovery_routine,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(marked_scope_path s t (strlit "pk") 72 tagged_public_key hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & AtTag & Tail & Cu & Mark & Pk & Mu & Gu & Space & Cap & Names & Gt & Mt & _).
destruct(seq_return_after recovery_tag recovery_after_tag u last ret (fun a b v R=>byte_assign_exit recovery_tag eq_refl a b _ R) Tail)
as (v & Tag & Calls).
destruct(byte_write_range (local_arg "pk") _ u v hp (w2n hp) 1 Pk ltac:(lia) Tag) as (Lv & Gv & W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame (memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag) Cu).
assert(Lay:keccak_scratch_layout v st pad frontier).
{ destruct Layout as (St & Pad & Rest);unfold keccak_scratch_layout;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=heap_next hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence recover_public_call (Seq derive_address_call release_return) v last ret eq_refl Calls) as (z & Pub & Suffix).
pose proof(public_call_keeps_scratch v z _ _ _ Cv Lay Pub) as Lz.
pose proof(discard_call_locals _ _ _ _ Pub) as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub) Cv) as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(ordinary_call_exit _ _ _ _ _ Pub Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Rcall:reached recovery_routine s recover_public_call v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached recovery_routine s pc (set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(returned_discard_has_clock _ _ _ _ Pub)]]]. }
assert(Tv:has_word v(strlit "tx")tx) by (unfold has_word;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:has_word v(strlit "chain_id")cid) by (unfold has_word;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:has_word v(strlit "pk")hp) by (unfold has_word;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs) in A.
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Tv,Iv,(increment_eval _ _ _ _ Pv) in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(public_key_routine,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
split;[exact(public_key_restores_heap entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as (Hz & Oz).
destruct(returning_sequence derive_address_call release_return z last ret eq_refl Suffix) as (y & Address & Final).
pose proof(discard_call_locals _ _ _ _ Address) as La.
assert(Oy:holds frame(memory y)).
{ destruct(ordinary_call_exit _ _ _ _ _ Address Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Pz:has_word z(strlit "pk")hp) by (unfold has_word;rewrite Lpub,Lv;exact Pk).
assert(Outz:has_word z(strlit "out20")sender) by (unfold has_word;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Pz,Outz in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(function_body guestFn_sender_address_from_public_key,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
refine(sender_address_preserves_allocated_frame entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia) Run frame Above _ _ Oz).
- unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K [_ Over];specialize(Below k K);lia. }
destruct(returning_sequence address_release _ y last ret eq_refl Final) as (end_ & Release & Ret).
assert(My:has_word y(strlit "mark")hp) by (unfold has_word;rewrite La,Lpub,Lv;exact Mark).
destruct(release_mark_call y end_ hp (eq_trans(evaluate_code_invariant _ _ _ _ Address) Cz) My Release) as (Ptr & Mem).
destruct(encoding_return end_ last (panLang.Const(n2w 0))(n2w 0) ret eq_refl Ret) as (-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qdev.

Module QbB4.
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
Import QN QT QJ Qaf QeT QqL Qvb Qne Qdg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qyk Qx7 QjD Qma Qax QQ Qab QsM QeF QbU Qa1 QdD QaG QCu QU Qaa.
Definition recovery_encoder_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en encoding_program u ->
exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp /\w2n a+8<=w2n hp.
Definition recovery_hash_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en hash_body u ->
exists st pad frontier out n,keccak_scratch_layout u st pad frontier /\w2n frontier<=w2n a /\
has_word u(strlit "out")out /\has_word u(strlit "n")n /\w2n a+8<=w2n out /\w2n out+32<=dimword 64.
Definition recovery_curve_regions {F}(en:state 64 F) (a:word64) :=
forall u t rv,reached public_key_routine en curve_recovery u ->evaluate(curve_recovery,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.


Theorem public_recovery_regions_word {F}(en z:state 64 F) a rv:
mapped en ->recovery_encoder_regions en a ->recovery_hash_regions en a ->recovery_curve_regions en a ->
evaluate(public_key_routine,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(public_recovery_word en z a rv (proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold recovery_word_writer in Ok;apply existsb_exists in Ok as(nm & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look (function_body guestFn_tx_encode_generic);destruct(Enc _ At)as(hp & fp & sp & Ar & Ord & Low).
destruct(generic_encoding_frame u t hp fp sp v Mu Ar Ord Body)as(next & _ & _ & _ & Frame);exact(Frame a Low).
- lookup_merge_table_body Look (function_body guestFn_keccak256);destruct(Hash _ At)as(st & pad & frontier & out & n & (St & Pad & Ast & Apad & Bs & Bp) & Low & Out & Len & Disj & Fit).
rewrite <-(n2w_w2n n) in Len.
apply(word_keccak256_preserves_frame u t st pad out (w2n n) v (proj1 Mu) St Pad Out Len (w2n_lt n)
Ast Apad ltac:(pose proof(w2n_lt a);lia) ltac:(pose proof(w2n_lt a);lia) Fit Body (word_points_to a(memory u a))).
+ unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
+ reflexivity.
- lookup_merge_table_body Look (function_body guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End QbB4.

Module QcOe.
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
Import QN QT QJ Qaf QeT QqL Qvb Qne Qdg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qyk Qx7 QjD Qma Qax QQ Qab QsM QeF QbU Qa1 QdD QaG QCu QU Qaa.
Import Qdev QbB4 Qae.
Theorem sender_recovery_word {F}(s t:state 64 F) tx cid hp sender st pad frontier (a:word64) rv:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender ->
(forall entry,reached recovery_routine s public_key_routine entry ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
recovery_encoder_regions entry a /\recovery_hash_regions entry a /\recovery_curve_regions entry a) ->
evaluate(recovery_routine,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(recovery_preserves_reached_frame s t tx cid hp sender st pad frontier rv (word_points_to a(memory s a))
(proj1 M) Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc & Hash & Curve).
change(memory last a=memory s a);rewrite(public_recovery_regions_word entry last a v
(path_mapped _ _ _ _ M At) Enc Hash Curve Body);exact Own.
Qed.
End QcOe.

Module QKz.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qvb Qbn.
Definition sender_cid_operand:exp 64:=match sender_body with Seq(panLang.Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0)end.
Definition sender_recovery_call:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id")
[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")].
Definition after_sender_recovery:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq sender_recovery_call after_sender_recovery.
Proof. reflexivity. Qed.
Lemma sender_call_parameters (v c:panSem.v 64) (sender:word64) pc ls sh:
lookup_code guest_table(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->
pc=recovery_routine /\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\
FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP guest_table(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(recovery_routine,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(shaped_one v(eq_sym V))as[tx ->];destruct(shaped_one c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qcz.
Theorem returning_sender_call_frames {F}(s t:state 64 F) sender:
code s=guest_table ->has_word s(strlit "sender")sender ->evaluate(sender_recovery_call,s)=(None,t) ->
exists en last rv tx cid,reached sender_recovery_call s recovery_routine en /\
evaluate(recovery_routine,en)=(Some(panSem.Return rv),last) /\
has_word en(strlit "tx")tx /\has_word en(strlit "chain_id")cid /\has_word en(strlit "out20")sender /\
globals en=globals s /\memory en=memory s /\memory t=memory last /\globals t=globals last.
Proof.
intros C Send E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(R:reached sender_recovery_call s pc (set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s sender_cid_operand)as[c|];[|discriminate];injection Args as <-.
rewrite C in Look;destruct(sender_call_parameters v c sender _ _ _ Look)as(-> & tx & cid & Tx & Id & Out).
exists (set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End QKz.

Module QcjK.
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
Import QT QN QJ Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QjD.
Definition generic_encoder_mark(p:prog 64):=match p with DecCall k _ f _ (DecCall l _ g _ _)=>
bool_decide(k=strlit "bound") && bool_decide(f=strlit "tx_encode_bound") && bool_decide(l=strlit "buf") && bool_decide(g=strlit "alloc")|_=>false end.
Import Qch Qdx Qcl QcK QKz Qvb QbB4 QfE ProtectedGlobal Qp3.
Example generic_encoder_outside_writers:forallb(excluded_entry generic_encoder_mark Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:output_tail_floor_check sender_recovery_call=true.
Proof. vm_compute;reflexivity. Qed.



Import Qad Qae.

Theorem reached_sender_encoder_regions_at_word {F}(start s t pk:state 64 F)lower hp a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
reached sender_recovery_call s public_key_routine pk ->recovery_encoder_regions pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached QG.entry_call start sender_recovery_call s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(reached_exit_clock _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:guest_arenas u).
{ eapply(paired_source_arena generic_encoder_mark start u encoding_program lower);try eassumption;try reflexivity;
try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor generic_encoder_mark sender_recovery_call s u encoding_program (w2n a+8)
generic_encoder_outside_writers (proj1(path_mapped _ _ _ _ Map Recovery)) sender_call_floor_check Floor Here eq_refl)
as(next & Ptr & Bound).
destruct Arenas as(cap & fp & sp & Pointers & Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as <-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End QcjK.

Module Qcwm.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qvb Qbn.
Import Qa1 Qaf Qck QbX QbjK QKz QbB4 QZ Qaa.
Definition sponge_entry_mark(p:prog 64):=match p with
|Dec k One (Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i")
|_=>false end.
Definition calls_keccak_name(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:origins_checked sponge_entry_mark no_origin calls_keccak_name /\sponge_entry_mark hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma sponge_entry_arguments (vs:list(panSem.v 64)) pc ls sh:
lookup_code guest_table(strlit "keccak256")vs=Some(pc,(ls,sh)) ->
exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= _ <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(shaped_one n(eq_sym N))as[len ->];destruct(shaped_one out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem sender_hash_arguments {F}(s u:state 64 F):
code s=guest_table ->reached sender_recovery_call s hash_body u ->
exists dst n,has_word u(strlit "out")dst /\has_word u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D & P) & Hit).
destruct(reached_incoming sponge_entry_mark no_origin calls_keccak_name D P sender_recovery_call s u hash_body C eq_refl eq_refl At Hit)
as(p & v & Seen & _ & [No|(f & args & ls & rt & Fn & _ & (vs & A & Look & _) & ->)]);[discriminate|].
unfold calls_keccak_name in Fn;apply bool_decide_spec in Fn;subst f;rewrite(path_code _ _ C _ _ Seen)in Look.
destruct(sponge_entry_arguments _ _ _ _ Look)as(n & out & N & O);exists out,n;exact(conj O N).
Qed.
Import Qai.
End Qcwm.

Module Qatw.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma binding_before_observer {F} mark allow k sh f args b target (s dest:state 64 F):
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->
reached(DecCall k sh f args b)s target dest ->
exists pc ls rt v z,QJ.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let bound:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args b)s b bound /\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach mark allow Closed _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition mark_alloc_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem marked_buffer_before_observer {F} mark target key size tail (s dest:state 64 F) hp:
forallb(excluded_entry mark mark_alloc_calls)(functions guestAst)=true ->
mark(marked_buffer key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->
mark target=true ->size<dimword 64 ->code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached(marked_buffer key size tail)s target dest ->
exists u,reached(marked_buffer key size tail)s tail u /\reached tail u target dest /\
has_word u key hp /\w2n hp+size<=w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)
as(pc & ls & rt & val & z & (args & A & L & _) & Run & Edge & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L)as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed (C:code bound=guest_table) Off2 eq_refl Hit Tail)
as(pc2 & ls2 & rt2 & v & mid & (vs & Args & Look & _) & Body & Edge2 & After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls2(dec_clock bound)) mid (n2w size) v C Arg Body)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qatw.

Module QcOf.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qvb Qbn.
Import Qa1 Qaf Qck QbX QbjK QKz QbB4 Qaa.
Import Qao Qes Qbc Qay QcX Qyz QZ.
Import Qcwm Qatw.
Definition nonhash_recovery_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(excluded_entry sponge_entry_mark nonhash_recovery_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition signature_parameters:=function_body guestFn_signature_recovery_parameters.
Definition after_signature_parameters:=match public_key_hash_tail with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma signature_output_argument (v c:panSem.v 64)(hp:word64) pc ls rt:
lookup_code guest_table(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->
pc=signature_parameters /\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP guest_table(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(signature_parameters,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem signing_buffer_origin {F}(en u:state 64 F) hp:
code en=guest_table ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached public_key_routine en hash_body u ->
exists entry,reached public_key_routine en signature_parameters entry /\reached signature_parameters entry hash_body u /\
has_word entry(strlit "out_hash")hp /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit.
Proof.
intros C Hp Top At.
destruct(marked_buffer_before_observer sponge_entry_mark hash_body (strlit "h") 32 public_key_hash_tail en u hp
ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s & Seen & Path & H & Fit).
pose proof(path_code _ _ C _ _ Seen)as Cs.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters")
[Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]after_signature_parameters)s q t)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Tick) end.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as <-.
rewrite Cs in Look;destruct(signature_output_argument v c hp _ _ _ Look)as(-> & Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(excluded_reach sponge_entry_mark nonhash_recovery_calls nonhash_recovery_closed _ _ _ _
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))
(eq_refl:excludes_site sponge_entry_mark nonhash_recovery_calls after_signature_parameters=true) Tail)as No;discriminate No.
Qed.
End QcOf.

Module Qdew.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qvb Qbn.
Import Qa1 Qaf Qck QbX QbjK QKz QbB4.
Import Qao Qes Qbc Qay QcX Qyz QZ.
Import QaM Qaa Qbq.
Section Trace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=
if stop p then true else if target p then false else if excludes_site target allow p then true else
match p with
|Seq a b=>trace_local a &&framed key a &&trace_local b
|If _ a b=>trace_local a &&trace_local b
|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k))&&trace_local b
|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition traced_value p s:=exists q u,stop q=true /\reached p s q u /\reached q u dst last /\FLOOKUP(locals u)key=Some value.
Lemma trace_value_lift p s q u:child_run p s q u ->traced_value q u ->traced_value p s.
Proof. intros Edge (b & t & S & At & To & K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma trace_value_sound p s:code s=guest_table ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->traced_value p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn [trace_local]in Check;
lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];
destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex;
[pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & Edge & Tail)];[rewrite Eq in T;congruence|];
apply(trace_value_lift _ _ _ _ Edge);pose proof(child_code _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+ apply IHp1;assumption.
+ apply IHp2;try assumption;erewrite framed_sound;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with |- traced_value (if ?cond then _ else _) _=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+ apply IHp;try assumption;change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
Qed.
End Trace.

Section WordTrace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition traced_local :=traced_value stop key dst last (ValWord w).


Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma trace_local_sound p s:code s=guest_table ->trace_local target stop allow key p=true ->
has_word s key w ->reached p s dst last ->traced_local p s.
Proof. exact(trace_value_sound target stop allow key dst last (ValWord w) Closed Hit p s). Qed.
End WordTrace.
End Qdew.

Module QcOg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qvb Qbn.
Import Qa1 Qaf Qck QbX QbjK QKz QbB4 Qaa.
Import Qao Qes Qbc Qay QcX Qyz QZ.
Import list.
Lemma evaluated_last_local {F}(s:state 64 F) args k (w:word64) vs:
has_word s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma last_parameter_lookup (ps:list(varname*shape))(us:list(panSem.v 64)) k sh v fm:
List.length ps=List.length us ->
FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t] ps IH];intros [|u us] fm E;try discriminate E.
- change(FLOOKUP(fm |+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us (fm |+ (n,u)));cbn in E;lia.
Qed.
Definition plain_forward (discard:bool) f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma last_local_at_callee {F}(s dest:state 64 F) discard f args key (w:word64) target ps k body rt:
code s=guest_table ->has_word s key w ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->
plain_forward discard f (args++[Var Local key])<>target ->
reached(plain_forward discard f (args++[Var Local key]))s target dest ->
exists en,reached body en target dest /\has_word en k w /\code en=guest_table.
Proof.
intros C K Len Fn Ne Path;destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[contradiction|].
assert(Ent:exists ls rt',QJ.entry_call s f (args++[Var Local key]) q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls & sh & (vs & Args & Look & _) & ->).
destruct(evaluated_last_local s args key w vs K Args)as(us & -> & N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply last_parameter_lookup;lia|exact C]].
Qed.
End QcOg.

Module Qdex.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qvb Qbn.
Import Qa1 Qaf Qck QbX QbjK QKz QbB4 Qaa.
Import Qao Qes Qbc Qay QcX Qyz QZ.
Import Qcwm Qatw.
Import QcOf Qdew QcOg QaM.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition signing_variants:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition signing_name k:=strlit(match k with |Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition signing_body k:=function_body(match k with |Signpre155=>guestFn_signing_hash_pre155 |Sign155=>guestFn_signing_hash_155 |Sign2930=>guestFn_signing_hash_2930 |Sign1559=>guestFn_signing_hash_1559 |Sign4844=>guestFn_signing_hash_4844 |Sign7702=>guestFn_signing_hash_7702 end).
Definition variant_args k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition variant_params k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition signing_call k:=plain_forward true(signing_name k)(variant_args k++[local_arg "out_hash"]).
Definition matches_signing_call (p:prog 64) k:=match p with
|panLang.Call(Some(None,None)) f [Var Local x;Var Local o]=>match k with Sign155=>false|_=>
bool_decide((f,x,o)=(signing_name k,strlit "tx",strlit "out_hash"))end
|panLang.Call(Some(None,None)) f [Var Local x;Var Local c;Var Local o]=>match k with Sign155=>
bool_decide((f,x,c,o)=(signing_name k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end
|_=>false end.
Definition observes_signing_call(p:prog 64):=existsb(matches_signing_call p)signing_variants.
Definition signing_mode_body:=function_body guestFn_tx_signing_hash_mode.
Definition mode_args k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));
match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition mode_parameters:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition hash_args:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition signing_hash_call:=plain_forward true(strlit "keccak256")(hash_args++[local_arg "out"]).
Definition observes_signing_hash(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [RField i(Var Local x);RField j(Var Local y);Var Local o]=>
bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out"))
|_=>false end.
Example signing_argument_routes:
trace_local sponge_entry_mark observes_signing_call nonhash_recovery_calls (strlit "out_hash") signature_parameters=true /\
trace_local sponge_entry_mark observes_signing_hash nonhash_recovery_calls (strlit "out") signing_mode_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma signing_call_selected p:observes_signing_call p=true ->exists k,p=signing_call k.
Proof.
unfold observes_signing_call;intros Found;apply existsb_exists in Found as(k & _ & Found);exists k.
destruct k;unfold matches_signing_call in Found;
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;
apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma signing_hash_selected p:observes_signing_hash p=true ->p=signing_hash_call.
Proof.
unfold observes_signing_hash;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition inner_sponge_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma sponge_same_entry {F}(en u:state 64 F):
code en=guest_table ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(q & t & Edge & Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(excluded_reach sponge_entry_mark inner_sponge_calls ltac:(vm_compute;reflexivity) rest _ hash_body u
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as No;discriminate No.
Qed.
Theorem signing_hash_uses_buffer {F}(en u:state 64 F) hp:code en=guest_table ->has_word en(strlit "out_hash")hp ->
reached signature_parameters en hash_body u ->has_word u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants & Hash).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ C Variants Out At)
as(p & caller & Choice & Site & To & Bound);destruct(signing_call_selected p Choice)as(k & ->).
pose proof(path_code _ _ C _ _ Site)as C1.
destruct(last_local_at_callee caller u true(signing_name k)(variant_args k)(strlit "out_hash")hp hash_body
(variant_params k)(strlit "out")(signing_body k)One C1 Bound ltac:(destruct k;reflexivity)
ltac:(destruct k;vm_compute;reflexivity) ltac:(discriminate) To)as(wrapper & W & H & Cw).
assert(Route:signing_body k=plain_forward false(strlit "tx_signing_hash_mode")(mode_args k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(last_local_at_callee wrapper u false(strlit "tx_signing_hash_mode")(mode_args k)(strlit "out")hp hash_body
mode_parameters(strlit "out")signing_mode_body One Cw H eq_refl ltac:(vm_compute;reflexivity) ltac:(discriminate) W)
as(mode & R & O & Cm).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ Cm Hash O R)as(q & call & Mark & Where & Go & V).
apply signing_hash_selected in Mark;subst q.
destruct(last_local_at_callee call u true(strlit "keccak256")hash_args(strlit "out")hp hash_body
[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(path_code _ _ Cm _ _ Where) V eq_refl
ltac:(vm_compute;reflexivity) ltac:(discriminate) Go)as(entry & E & Dst & Ce).
rewrite(sponge_same_entry entry u Ce E);exact Dst.
Qed.
End Qdex.

Module Qdey.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbn.
Import QbjK QcOe QbB4 QKz Qai Qdy QZ Qaa Qvb.
Import QcjK Qbu QcI Qf9 Qah ProtectedGlobal.
Import Qdex QcOf Qcwm Qaf Qch Qdx Qcl QcK Qce Qay.
Definition public_buffer_mark(p:prog 64):=match p with DecCall _ _ f [] (DecCall k _ g _ _)=>
bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(excluded_entry public_buffer_mark Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.






Import Qa1 Qad Qae.

Theorem initialized_signing_buffer_at_word {F}(start s pk:state 64 F)hp a:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n a ->
reached sender_recovery_call s public_key_routine pk ->recovery_hash_regions pk a.
Proof.
intros Map Base Seen Heap (Below & Limit) Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(sender_hash_arguments s u Code Here)as(dst & n & Dst & Len).
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor public_buffer_mark sender_recovery_call s pk public_key_routine (w2n a+8)
public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf & Buf & Gap & Fit).
pose proof(path_code _ _ Code _ _ Public)as Cp.
destruct(signing_buffer_origin pk u buf Cp Buf Fit At)as(entry & From & To & Out & Size).
pose proof(signing_hash_uses_buffer entry u buf (path_code _ _ Cp _ _ From)Out To)as Same.
unfold has_word in Dst,Same;rewrite Dst in Same;injection Same as <-.
assert(Layout:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier).
{ destruct(recover_route _ _ _ _ start s recovery_sender_route (proj1 Map)Seen)
as(alloc & Visit & p & ready & [= <-] & Edge & _ & <-).
eapply(sender_descendant_sponge start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists sponge_state_address,sponge_pad_address,sponge_frontier,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(heap_next dst(n2w 32)));lia.
Qed.
End Qdey.

Module Qark.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Theorem reached_allocated_slot {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F) low:
let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in
unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->
branch_slot_route key ds tail=true ->alloc_mark site=true ->
forallb(excluded_entry alloc_mark Qce.writer_family)(functions guestAst)=true ->
output_tail_floor_check root=true ->size<dimword 64 ->code start=guest_table ->
reached QG.entry_call start root initial ->pointer_property(above_floor low)initial ->reached root initial goal last ->
exists b,has_word last key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C Begin At)as(s & Seen & q & u & D & E & Tail).
change(Some tail=Some q)in D;injection D as <-.
pose proof(path_code _ _ C _ _ Begin)as Ci;pose proof(path_code _ _ Ci _ _ Seen)as Cs.
destruct(observed_output_floor alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b & Hp & Low & High).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc & ls & rt & val & t & (vs & Args & Look & _) & Run & En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
rewrite Cs in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t (n2w size) val Cs Arg Run)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold has_word;rewrite(branch_lexical_slot _ _ _ _ _ _ _ (proj2 U) Slot (child_code _ _ _ _ Cs E) Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qark.

Module Qawk.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qauk Qaqx.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition point_key(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition point_input(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition point_target(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition point_root(k:point_use):=match k with normalize_sum=>function_body guestFn_ec_mul2|_=>curve_recovery end.
Definition point_alloc_tail k:=match find_binding(point_key k)(point_root k) with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition point_use_mark k(p:prog 64):=match p with
|panLang.Call _ f(Var Local x::_ )|DecCall _ _ f(Var Local x::_) _=>bool_decide(f=point_target k /\x=point_key k)|_=>false end.
Definition point_alloc_mark k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=point_key k)|_=>false end.
Definition point_use_route k:=List.hd [](lexical_paths(point_use_mark k)(point_alloc_tail k)).
Definition point_use_site k:=lexical_at(point_use_route k)(point_alloc_tail k).
Example point_use_routes k:
unique_route(binding_tail::point_use_route k)(point_use_mark k)(DecCall(point_key k) One(strlit "alloc")[Const(n2w 96)](point_alloc_tail k))(point_use_site k) /\
route_root_checks(binding_tail::point_use_route k)(point_use_mark k)sender_recovery_call=true /\
branch_slot_route(point_key k)(point_use_route k)(point_alloc_tail k)=true /\
forallb(excluded_entry(point_alloc_mark k)Qce.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_point_pointer {F} k(start s u:state 64 F) low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot sender_recovery_call (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qawk.

Module QavA.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qauk Qaqx.
Import Qawk.
Import list.
Lemma later_parameters_frame (names:list varname)(args:list(panSem.v 64)) tab k:
forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab |++ ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros [|v vs] tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab |+ (x,v)) |++ ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma forwarded_first_word {F}(s:state 64 F) f arg rest k (b:word64) ps sh body rt pc ls r:
code s=guest_table ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->
FLOOKUP guest_table f=Some((k,sh)::ps,(body,rt)) ->QJ.entry_call s f(arg::rest)pc ls r ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D (vs & A & L & _);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate].
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L)as(_ & ->);unfold has_word.
change(FLOOKUP((FEMPTY |+ (k,ValWord b)) |++ ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite later_parameters_frame by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition point_body wide:=if wide:bool then function_body guestFn_ec_mul2 else function_body guestFn_ec_to_affine.
Definition point_formal wide:=strlit(if wide:bool then "out" else "pt").
Definition point_name wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition point_header wide(p:prog 64):=if wide:bool then match p with
|Seq(panLang.Call _ f [Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end
else match p with Dec k _(panLang.Load _ (Op asm.Add[Var Local n;Const w]))(DecCall d _ g _ (Seq _ (DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64 /\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition point_decl_mark wide(p:prog 64):=point_header wide p.
Definition calls_point wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=point_name wide)|_=>false end.
Example point_body_origins wide:
forallb(declaration_origin(point_decl_mark wide)(fun f=>bool_decide(f=point_name wide)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(point_decl_mark wide)(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites(calls_point wide)sender_recovery_call=(if wide then [point_use_site multiply_out] else [point_use_site normalize_sum;point_use_site normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]);
(strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma entered_point_pointer {F} k(s:state 64 F)args ls rt b:
code s=guest_table ->has_word s(point_key k)b ->calls_here(point_use_site k)(point_target k)args ->
QJ.entry_call s(point_target k)args(point_body(match k with multiply_out=>true|_=>false end))ls rt ->
has_word(set_locals ls(dec_clock s))(point_input k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_ <-].
- eapply(forwarded_first_word s (strlit "ec_mul2")(Var Local(strlit "pq")) _ _ _ multiparameters One (function_body guestFn_ec_mul2) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "pq")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "sum")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem point_entry_region {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_body wide)u ->
exists b,has_word u(point_formal wide)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(reached_incoming(point_decl_mark wide)(fun _=>false)(fun f=>bool_decide(f=point_name wide))D Parents sender_recovery_call s u (point_body wide) Cs
ltac:(destruct wide;reflexivity) ltac:(destruct wide;reflexivity) At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:calls_point wide p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[calls_point];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _ (point_use_site ?k) _=>
destruct(reached_point_pointer k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(entered_point_pointer k st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto]end.
Qed.
End QavA.

Module QauE.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Definition decompress_call:=match find_binding(strlit "okr")curve_recovery with Some b=>b|None=>Skip end.
Definition decompress_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition pr_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition decompressor_entry(p:prog 64):=match p with Dec k _ (Var Local x) _=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition decompress_name(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:
unique_route[binding_tail]decompress_mark(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]decompress_call)decompress_call /\
forallb(excluded_entry pr_alloc_mark Qce.writer_family)(functions guestAst)=true /\
forallb(declaration_origin decompressor_entry decompress_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent decompressor_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites decompress_mark sender_recovery_call=[decompress_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition decompress_caller(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>decompress_name f|_=>false end.
Example all_decompress_callers:guest_sites decompress_caller sender_recovery_call=[decompress_call].
Proof. vm_compute;reflexivity. Qed.
Lemma decompressor_out {F}(s:state 64 F) args ls rt b:
code s=guest_table ->has_word s(strlit "pr")b ->calls_here decompress_call(strlit "secp256k1_decompress_r")args ->
QJ.entry_call s(strlit "secp256k1_decompress_r")args(function_body guestFn_secp256k1_decompress_r)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call (vs & Args & Look & _).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_ <-];cbn[OPT_MMAP eval]in Args;unfold has_word in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(function_body guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);reflexivity.
Qed.
Theorem reached_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(function_body guestFn_secp256k1_decompress_r)u ->
exists b,has_word u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(reached_incoming decompressor_entry(fun _=>false)decompress_name Decl Parents sender_recovery_call s u (function_body guestFn_secp256k1_decompress_r) Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:decompress_caller p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(reached_allocated_slot sender_recovery_call [] decompress_mark pr_alloc_mark (strlit "pr") 96 decompress_call decompress_call
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity) eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(decompressor_out st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto].
Qed.
End QauE.

Module Qaw7.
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
Import QG QJ Qay Qbc QQ QmK Qap Qie QbU QcH Qit Qkr Qv8 Qp3 QyQ QaZ Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcT QhN QcJ QbF Qoo QaN QgU Qan Qjr QbR Qak Qav Qah Qaf Qaa Qag Qbh QaP.
Import Qpv QyB Qdy Qai Qf9 Qad ProtectedGlobal Qbr.
Import QyR Qyw Qx7 QbB4 QKz Qyk Qvb QZ Qdg QeT.
Import QauE QavA Qjv Qaqx QavY Qch Qcl QcK QcjK Qce Qay.
Example multiplication_entry_observed:forallb(excluded_entry(point_decl_mark true)Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qaw7.

Module QavB.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qauk Qaqx.
Import QauE Qyk Qjv.
Inductive emission_link:=sender_key|public_curve|emit_x|emit_y.
Definition link_owner k:=match k with sender_key=>recovery_routine|public_curve=>public_key_routine|_=>curve_recovery end.
Definition link_scope k:=match k with sender_key=>match find_binding(strlit "pk")recovery_routine with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>link_owner k end.
Definition source_slot k:=strlit(match k with sender_key=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition link_func k:=strlit(match k with sender_key=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition link_mark k(p:prog 64):=match k,p with
|sender_key,panLang.Call _ f [Var Local tx;Var Local cid;_]=>bool_decide(f=link_func k /\tx=strlit "tx" /\cid=strlit "chain_id")
|public_curve,DecCall _ _ f [_;_;_;_;Var Local o] _=>bool_decide(f=link_func k /\o=strlit "out64")
|emit_x,panLang.Call _ f [Var Local x;_]|emit_y,panLang.Call _ f [Var Local x;_]=>bool_decide(f=link_func k /\x=strlit(match k with emit_y=>"qy"|_=>"qx" end))
|_,_=>false end.
Definition link_route k:=List.hd [](lexical_paths(link_mark k)(link_scope k)).
Definition link_site k:=lexical_at(link_route k)(link_scope k).
Definition pk_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:
unique_route(binding_tail::link_route sender_key)(link_mark sender_key)
(DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](link_scope sender_key))(link_site sender_key) /\
route_root_checks(binding_tail::link_route sender_key)(link_mark sender_key)sender_recovery_call=true /\
branch_slot_route(strlit "pk")(link_route sender_key)(link_scope sender_key)=true /\
forallb(excluded_entry pk_alloc_mark Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:
unique_route(link_route k)(link_mark k)(link_scope k)(link_site k) /\
route_root_checks(link_route k)(link_mark k)sender_recovery_call=true /\branch_slot_route(source_slot k)(link_route k)(link_scope k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem key_buffer_at_call {F}(start s t:state 64 F)low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(link_site sender_key)t ->exists b,has_word t(strlit "pk")b /\low<=w2n b /\w2n b+72<=w2n heap_limit.
Proof.
intros C R H P;destruct key_buffer_routes as(U & S & K & Cl).
exact(reached_allocated_slot sender_recovery_call _ _ _ (strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity) eq_refl C R H P).
Qed.
Theorem link_preserves_output {F} k(start s t:state 64 F):code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->reached sender_recovery_call s(link_site k)t ->
exists en,reached sender_recovery_call s(link_scope k)en /\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U & Safe & Slot).
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C R P)as(en & From & Way);exists en;split;[exact From|].
exact(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ (path_code _ _ C _ _ R) _ _ From) Way).
Qed.
End QavB.

Module QavZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QG QT QN QU Qtu QcOg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import list.
Lemma evaluated_last_expression {F}(s:state 64 F) args e (w:word64) vs:
eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma passed_last_expression {F}(s:state 64 F) f args e (b:word64) ps k body rt pc ls sh:
code s=guest_table ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->QJ.entry_call s f(args++[e])pc ls sh ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D (vs & A & Look & _);destruct(evaluated_last_expression s args e b vs V A)as(us & -> & N).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);apply last_parameter_lookup;lia.
Qed.
End QavZ.

Module Qav0.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qauk Qaqx.
Import QauE Qyk.
Import QavB QavZ Qjv.
Definition link_arguments k:=match link_site k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[] end.
Definition link_args k:=List.removelast(link_arguments k).
Definition link_offset k:=match k with sender_key=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with sender_key|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(link_offset k))]|_=>Var Local(source_slot k)end.
Definition link_word k(b:word64):=match k with sender_key|emit_y=>(b+n2w(link_offset k))%w|_=>b end.
Definition link_result k:=match k with sender_key=>public_key_routine|public_curve=>curve_recovery|_=>be32_emitter end.
Definition link_param k:=strlit(match k with sender_key=>"out64"|_=>"out" end).
Definition prior_params k:=let word4:=Comb[One;One;One;One]in match k with sender_key=>[(strlit "tx",One);(strlit "chain_id",One)]
|public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)]
|_=>[(strlit "a",word4)]end.
Example link_dispatch k:
link_arguments k=link_args k++[link_value k] /\List.length(prior_params k)=List.length(link_args k) /\
FLOOKUP guest_table(link_func k)=Some(prior_params k++[(link_param k,One)],(link_result k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma forwarded_output {F} k(s:state 64 F) args ls rt b:code s=guest_table ->has_word s(source_slot k)b ->
calls_here(link_site k)(link_func k)args ->QJ.entry_call s(link_func k)args(link_result k)ls rt ->
has_word(set_locals ls(dec_clock s))(link_param k)(link_word k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A & L & Fn).
assert(Args:link_arguments k=args)by(destruct k;exact(proj2 Call)).
rewrite <-Args,A in Ent;refine(passed_last_expression s (link_func k)(link_args k)(link_value k) _ (prior_params k) _ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value link_word link_offset eval OPT_MMAP];unfold has_word in H;rewrite H;reflexivity.
Qed.
End Qav0.

Module Qawl.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qauk Qaqx.
Import QauE Qyk.
Import QavB Qav0 Qjv.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition first_link stage:=match stage with public_stage=>sender_key|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition stage_root stage:=match stage with emitter_stage=>curve_recovery|_=>sender_recovery_call end.
Definition stage_links stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[first_link stage]end.
Definition stage_entry stage (p:prog 64):=match stage,p with
|public_stage,DecCall _ _ f [] (DecCall k _ g _ (DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters")
|curve_stage,DecCall k _ f _ (Seq _ (DecCall d _ g [_;panLang.RStruct(Const w::_)] _))=>bool_decide(w=n2w 13822214165235122497 /\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt")
|emitter_stage,Seq(If _ (DecCall k _ f [RField i(Var Local x)] _) _) _=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3 /\x=strlit "a")
|_,_=>false end.
Definition stage_callees stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
(match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition invalid_link stage(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=link_func(first_link stage))&&negb(existsb(fun k=>link_mark k p)(stage_links stage))
|_=>false end.
Example stage_origins stage:let entry:=stage_entry stage in let name:=link_func(first_link stage)in
forallb(declaration_origin entry(fun f=>bool_decide(f=name)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry(invalid_link stage)(stage_callees stage))(functions guestAst)=true /\
excludes_site(invalid_link stage)(stage_callees stage)(stage_root stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:guest_sites(link_mark k)QG.entry_call=[link_site k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem reached_link {F} stage(start r u:state 64 F):
code start=guest_table ->reached QG.entry_call start(stage_root stage)r ->
reached(stage_root stage)r(link_result(first_link stage))u ->
exists k t args ls rt,List.In k(stage_links stage) /\reached(stage_root stage)r(link_site k)t /\
calls_here(link_site k)(link_func k)args /\QJ.entry_call t(link_func k)args(link_result k)ls rt /\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D & Parents & Closed & Safe).
destruct(reached_incoming(stage_entry stage)(fun _=>false)(fun f=>bool_decide(f=link_func(first_link stage)))D Parents
(stage_root stage) r u (link_result(first_link stage)) Cr ltac:(destruct stage;reflexivity) ltac:(destruct stage;reflexivity)
R ltac:(destruct stage;reflexivity))as(p & t & At & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(excluded_reach _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>link_mark k p)(stage_links stage)=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[invalid_link]in Good;
assert(E:bool_decide(link_func(first_link stage)=link_func(first_link stage))=true)by(apply bool_decide_spec;reflexivity);
rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k & K & Tag).
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Root At) Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[stage_links first_link]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qawl.

Module QawM.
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
Import QG QJ Qay Qbc Qaf QN QT Qae Qat Qau QU Qab QcX Qes Qao QbP Qvb Qa1 Qbq Qatw.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadW QaZ Qaoj Qch QcK Qcl Qdx Qce QQ QG.
Import Qark QKz Qx7 Qbm QbX Qan QaV Qaa Qtu Qcp.
Import Qyg Qauk Qaqx.
Import QauE Qyk.
Import QavB QavZ Qjv.
Import Qav0 Qawl QZ.
Definition buffer_region {F}(s:state 64 F) key low size:=exists b,has_word s key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Lemma recovered_public_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s public_key_routine u ->buffer_region u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(reached_link public_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(key_buffer_at_call start s st low C Root Floor Site)as(b & Hb & Lo & Hi).
pose proof(forwarded_output sender_key st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
Lemma recovered_curve_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery u ->buffer_region u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(reached_link curve_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(link_preserves_output public_curve start s st C Root Site)as(pk & P & Same).
destruct(recovered_public_buffer start s pk low C Root Floor P)as(b & Hb & Lo & Hi).
assert(H:has_word st(source_slot public_curve)b)by(unfold has_word;rewrite Same;exact Hb).
exists b;split;[exact(forwarded_output public_curve st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) H Call Ent)|auto].
Qed.
Theorem emitted_curve_buffer {F}(start s en u:state 64 F)low:code start=guest_table ->
reached QG.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery en ->reached curve_recovery en be32_emitter u ->buffer_region u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(reached_link emitter_stage start en u C Full At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(link_preserves_output k start s st C Root Caller)as(orig & O & Same).
destruct K as[<-|[<-|[]]];destruct(recovered_curve_buffer start s orig low C Root Floor O)as(b & Hb & Lo & Hi).
all:assert(H:has_word st(strlit "out")b)by(unfold has_word;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(forwarded_output emit_x st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(forwarded_output emit_y st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
End QawM.

Module Qdez.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT QU QavA Qx7 QauE QcT Qaqx Qcl QcK Qaw7 QQ Qdg QavY Qdx Qab QbB4 Qaf QJ QyR QawM Qvb Qjv Qaa Qyw QKz QcjK QG Qch Qad Qp3 Qae.

Open Scope N_scope.

Theorem recovery_curve_at_older_word {F}(start s pk:state 64 F)hp a ws:
mapped start ->reached QG.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
reached sender_recovery_call s public_key_routine pk ->recovery_curve_regions pk a.
Proof.
intros Map Seen Heap (Below & Limit) Workspace Stable Public en t rv At Run.
assert(Call:reached QG.entry_call start sender_recovery_call s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(path_code _ _ (proj1 Map) _ _ Call)as Code.
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s curve_recovery en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(curve_recovery_from_product en t a rv (path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look (function_body guestFn_fn_mul).
exact(reached_scalar_product_word start v z ws a res Map
(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _ (reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt heap_limit)as Fit.
split;[|split;[|split]];intros e E.
+ destruct(reached_decompression_output start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(point_entry_region true start s e (w2n a+8)(proj1 Map)Call Floor Path)
as(dst & Out & Low & High).
destruct(observed_output_floor (point_decl_mark true) sender_recovery_call s e mul2 (w2n a+8)
multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))
as(cap & Ptr & Gap & Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+ destruct(point_entry_region false start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ destruct(emitted_curve_buffer start s en e (w2n a+8)(proj1 Map)Call Floor Curve E)
as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qdez.

Module QUy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QcT Qap Qdey QbU QQ Qab Qai QbB4 QJ Qvb Qdez Qaa QbjK QKz QcjK QcOe QG Qad Qp3 Qae.

Open Scope N_scope.

Theorem returning_initialized_sender_keeps_older_word {F}(start s t:state 64 F)lower hp sender a ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "sender")sender ->heap_ptr_at s hp ->
w2n sender+20<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
heap_ptr_at t hp /\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap (Room & Limit) Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(returning_sender_call_frames s t sender(proj1 Ms)Sender Run)
as(en & last & rv & tx & cid & At & Body & Tx & Id & Out & EnterG & EnterM & ExitM & ExitG).
pose proof(sender_body_sponge start s Map Base Seen)as Layout.
assert(EnLayout:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout in *;rewrite EnterG;exact Layout. }
assert(EnHeap:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n heap_limit)by lia.
assert(Regions:forall pk,reached recovery_routine en public_key_routine pk ->
recovery_encoder_regions pk a /\recovery_hash_regions pk a /\recovery_curve_regions pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+ exact(reached_sender_encoder_regions_at_word start s t pk lower hp a Map Base Releases Saved Seen
Run Time Heap (proj1 Older)Limit Public).
+ split.
* exact(initialized_signing_buffer_at_word start s pk hp a Map Base Seen Heap Older Above Public).
* exact(recovery_curve_at_older_word start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(sender_recovery_word en last tx cid hp sender _ _ _ a rv
(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below
(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast & Cell).
split.
- unfold heap_ptr_at;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End QUy.

Module QW3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QU QcT QaV Qbb Qc1 Qbr QQ Qab Qdc Qaf QJ QyQ Qaa QN QG Qp3.

Open Scope N_scope.

Local Example sender_after_state_init:
forallb(cut_entry tail_marker recovery_prefix_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init QG.entry_call=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_sender_workspace_before_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start sender_body s ->
exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs /\
forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed & Scan & Target).
destruct(reached_cut _ _ _ Closed _ _ _ _ Code Scan Target At)as(q & st & Marker & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & Block & Workspace & Floor).
pose proof(path_code _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Ct
(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st p v Ct
eq_refl (reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End QW3.

Module QU0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import QhU Qdf QalD QfF Qby QgA Qn6.

Import Qpw QjX QaX.
Lemma scan_catalog_above_block_parts {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
catalog_directory en hp directory segments records zones ->
catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones ->
separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_address_floor directory records zones floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
catalog_directory last top directory segments records zones /\
catalog_table_snapshot last top bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones /\
forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor
Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0 & _ & _ & H & _ & _ & BsTx & TxEnd & _).
unfold heap_ptr_at in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a [Lo Hi].
pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece).
pose proof(directory_piece_bounds en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(catalog_directory_piece_frame en last hp top directory segments segments records zones Dir M Dom Byte Top
(proj1 Span)(or_introl eq_refl) (Names _ (or_intror(or_intror(or_introl eq_refl)))) Pieces).
- split.
+ refine(proj1(catalog_snapshot_after_growth en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold contained_word in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
+ split.
* exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp top buf segments records zones
Group (proj1 Dir) Top A Span (Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))
Dom Byte Keep (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ix).
* exact Pieces.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions) Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & _).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj (N.le_trans _ _ _ Bound (proj1 Span)) Regions))))).
Qed.

Lemma bounded_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs<=w2n arr+128 ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs (proj1 Dir) Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(catalog_reads_before_frame en last h top directory seg seg rec zones ceiling index
Dir Reads Pieces Global (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last h top _ _ _ (table_lanes index) _ Content (proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg [Lo End];pose proof(instance_span en h index b len (conj Base(conj Width(conj Wide Content))) Seg).
apply Keep;lia.
Qed.
End QU0.

Module QVt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QiC QgY Qdy Qax Qai QG QJ QQ Qaf Qay Qsl QbN Qit Qdk Qad Qae.
Open Scope N_scope.
Local Opaque guest_table.
Import Qp3.
Definition sender_alloc_mark(p:prog 64):=match p with
|DecCall k One f [Const w] _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24)
|_=>false end.
Local Example sender_alloc_closed:
forallb(excluded_entry sender_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry sender_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem sender_allocation_heap {F}(start alloc:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start sender_allocation alloc ->
lower<=clock alloc ->heap_ptr_at alloc hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C & I).
assert(A:guest_arenas alloc).
{ refine(paired_source_arena sender_alloc_mark start alloc sender_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.
End QVt.

Module QJY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT.
Definition sender_regions (extra:word 64->N->Prop) (key:word 64) b len :=
extra b len \/(b=key /\ len=24).
Lemma allocated_sender_query extra key:
aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(sender_regions extra key)key.
Proof.
intros Al Fit;split;[lia|intros a (j & J & ->);exists key,24;split;[right;auto|]].
unfold contained_word;rewrite(query_cell_address key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)sender_recovery_call=true /\
globals_check(builder_index_name false)(preserves_key(builder_index_name false)24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)sender_recovery_call=true /\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start sender_body s ->evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
reached QG.entry_call start sender_allocation alloc ->
heap_ptr_at alloc key ->heap_ptr_at s hp ->has_word s(strlit "sender")key ->
aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n heap_limit ->
memory s=memory alloc ->globals s=globals alloc |+ (strlit "heap_ptr",ValWord hp) ->
forall bs pl rows n bo arr tx log buf extra,w2n sponge_frontier<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc ->
query_owned(sender_regions extra key)key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf (sender_regions extra key) t /\
w2n bs+80<=w2n key /\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\
forall cell directory floor,w2n bs<=floor ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead (Space & Limit) Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group & _).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsTx & TxKey & Bs & Ts & _).
unfold heap_ptr_at in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(initialized_sender_workspace_before_block input ctxt s0 k s D At)as(bs' & ws & Name & Low & Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->heap_ptr_at t hp /\memory t a=memory alloc a).
{ intros a L E;destruct(returning_initialized_sender_keeps_older_word start s t lower hp key a ws
M Base U P At Run Cut Sender Hptr ltac:(lia) ltac:(lia) E ltac:(lia) Stable)as(End & W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name [<-|[<-|[<-|[<-|[]]]]];
first [rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_directory_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_directory_globals)s t None(proj1 Ms)Run)];
rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)).
{ refine(active_table_frame alloc t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) key hp Group Hkey End Ahead
ltac:(lia) _ _ Dom Be (fun a L E=>proj2(Keep a L E))).
- exact(Names _ (or_introl eq_refl)).
- exact(Names _ (or_intror(or_introl eq_refl))). }
split;[exact(allocated_sender_query extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(ordinary_mark_layout_extend alloc t bs pl rows n bo arr tx log buf extra (sender_regions extra key) key hp
Layout Active Hkey End ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) _).
intros b len [Old|[-> ->]];[now left|right;change(w2n sponge_frontier)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp
(path_mapped _ _ _ _ M Before) Group Scan Below Hkey End Ahead ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) Names).
Qed.
End QJY.

Module QWo.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QaL Qb7 Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QalA.
Import QJK Qi4.
Import QKq.
Import QaBF Qme Qbu Qa5 Qo1 Qck QbX QeW Qa4c QbN Qbn QvT Qay.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import QbPP Qkm Qma.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma seq_prefix_step a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma binding_prefix_step k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->
mark(DecCall k sh f args b)=false ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh /\
caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma marked_sequence_stop a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b /\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End QWo.

Module Q8T.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaL Qbq Qbm Qay QN QT QSG Qbc.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Q8T.

Module Qah0.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import Qay QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import QJK Qi4.
Import Qa4c QKq Qbn.
Import QaBF QLX Qwx Qbr QaV QcI QaB1 Qbq Q8T.
Definition indexed_payload high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:
forallb(excluded_entry transaction_route_mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine transaction_route_mark outside_transaction_entry tx_body=true /\
incoming_slot transaction_route_mark(strlit "index")tx_body=true /\
forall high,incoming_slot(payload_parent(indexed_payload high))(strlit "index")receipt_prefix=true.
Proof. repeat split;try (vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma reached_receipt_index {F} high (s u:state 64 F):
code s=guest_table ->reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=indexed_payload high).
assert(K:payload_mark k(Store(receipt_field_address high)(receipt_field_source high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin & Closed & Check & _).
destruct(receipt_parent _ _ _ _ _ Origin C At K)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way (proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Qah0.

Module QXe.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qay Qbm.
Import QFL QaV.
Import QGe QG Qc4 Qb1 Qbr.
Import QJL.
Import QCC QkF.
Example receipt_allocation_unique_check:
forallb(excluded_entry receipt_alloc_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated receipt_alloc_mark outside_beacon p)) QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem unique_receipt_allocation {F}(start s t:state 64 F):
code start=guest_table ->reached QG.entry_call start receipt_alloc s ->reached QG.entry_call start receipt_alloc t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed & Static).
exact(unique_marked_state _ _ Closed QG.entry_call start receipt_alloc s t C Static eq_refl A B).
Qed.
End QXe.

Module QX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw Qbq.
Import Qat Qad Qah0 QLX Qwx QaBF QcI Qan Q8T QaB1 QaV Qbr QkF QayU QvT QJK Qa5 Qi3 QbI Qba Qaa.
Import extra.
Import QbPP QbN QXe Qo1 Qma QHR QVf.
Definition encoded_parent_route(high:bool):=
[seq_second;seq_second;binding_tail]++(if high then [seq_second] else []).
Definition encoded_parent_node(high:bool):=if high then Seq(descriptor_write true)descriptor_tail else after_transaction_encoding.
Example encoded_parent_checks:forall high,
sole_parent(encoded_store_mark high)(encoded_parent_node high) /\
unique_route(encoded_parent_route high)(path_mark [seq_first](encoded_store_mark high))tx_body(encoded_parent_node high) /\
slot_route(strlit "index")(encoded_parent_route high)tx_body=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.

Theorem descriptor_store_ordinal {F} high(start u pub:state 64 F)count:
mapped start ->reached QG.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
reached QG.entry_call start(descriptor_write high)u ->
exists j,has_word u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent & Route & Slot).
assert(On:encoded_store_mark high(descriptor_write high)=true)by(destruct high;reflexivity).
destruct(recover_sole_parent _ _ _ _ _ Parent (proj1 M) At On)as(x & Seen & Edge).
destruct(recover_route _ _ _ _ start x Route (proj1 M) Seen)as(en & Entry & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(reached_transaction_history start en M Entry)as(init & head & j & ls & rv & last & Visit & Past & Guard & Id & Cap & Rest).
destruct(count_publication_origin start init M Visit)as(pub2 & Pub2 & _ & Same).
pose proof(unique_receipt_allocation start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold has_word;rewrite Keep;exact Id|].
apply(active_prefix_ordinal start init head j count M Visit Past);[unfold has_word;rewrite Same;exact Count|exact Guard].
Qed.
End QX0.

Module QXo.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QaL Qb7 Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QalA.
Import QJK Qi4.
Import QKq.
Import QaBF Qme Qbu Qa5 Qo1 Qck QbX QeW Qa4c QbN Qbn QvT Qay.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import QbPP Qkm.
Import QWo QX0 Qax Qbry QHR Qqp QBd Qch4 Qaa Qma QVf.
Lemma balance_index_frame {F}(m enc:state 64 F):
evaluate(set_balance_index,m)=(None,enc) ->memory enc=memory m /\
forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold set_balance_index in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as <-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End QXo.

Module QHw.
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
Import QaL.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=
if early p then Some p else if late p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma first_before_marked p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn [first_before];rewrite H;reflexivity. Qed.
Theorem split_caller_path {F} target(last:state 64 F) p s q:
caller_path late target last p s ->first_before p=Some q ->
exists u,caller_path early q u p s /\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn [first_before];intro Found.
- rewrite(first_before_marked target H)in Found;destruct(early target)eqn:Hit.
+ injection Found as <-;eexists;split;apply at_mark;assumption.
+ discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(mid & Left & Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import QJ.
Lemma cut_binding_edge {F} mark target(u s:state 64 F) key sh f args tail:
mark(DecCall key sh f args tail)=false ->caller_path mark target u (DecCall key sh f args tail)s ->
exists pc ls rt val z,QJ.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let bound:=set_var key val(set_locals(locals s)z)in
child_run(DecCall key sh f args tail)s tail bound /\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End QHw.

Module QbPQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz.
Import QBd Qet QeH Qa2 QbW Qbd.
Lemma initial_block_instances_end {F}(s:state 64 F)hp bs pl rows n bo arr dst:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n dst ->misses_block_instances s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start & End & Records) Bound log buf items Group Rows q In b len Seg [Lo Hi].
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Records)as(initial & Bind & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(ordered_instance_range s _ _ _ item Ordered Member)as(stop & _ & Max & Ready).
exact(instance_grow_floor s stop _ item Ready Max). }
subst items;destruct(ordered_instance_range s _ _ _ q Ordered In)as(stop & _ & Max & Ready).
destruct(instance_span s stop q b len Ready Seg);lia.
Qed.
End QbPQ.

Module QfS.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QayX Qar QeL QcQ QjS QiK QaX Qam QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QuM QBd QbW Qa2 Qbj Qa3 Qbd Qlg QeH QbPQ Qaz Qbn QZ.
Import Parameters.
Definition receipt_region_size (bo req:word 64):=w2n req+128-w2n bo.
Definition with_receipt_region owns (bo req b:word 64)(bytes:N):Prop:=
owns b bytes \/(b=bo /\bytes=receipt_region_size bo req).
Definition receipt_separated_items (bo req:word 64)(items:list table_instance):=
forall q,List.In q items ->forall b bytes,instance_segments q b bytes ->
segment_apart bo(receipt_region_size bo req)b bytes.
Lemma extend_receipt_group {F}(s:state 64 F)hp owns items bo req:
instance_group s hp owns items ->receipt_separated_items bo req items ->
instance_group s hp (with_receipt_region owns bo req)items.
Proof.
intros(G & Peers) Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R & Apart);split;[exact R|].
intros base len b n [Old|[-> ->]] Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.





Import QaJ QFj QjV.
Lemma ordered_receipt_gap {F}(s:state 64 F)lo hi items bo req:
ordered_instances s lo hi items ->
w2n hi<=w2n bo \/ (w2n bo<=w2n req /\w2n req+128<=w2n lo) ->
receipt_separated_items bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(ordered_instance_range s hi items lo q Ordered In)as(stop & Min & Max & Ready).
destruct(instance_span s stop q b len Ready Seg).
unfold segment_apart,receipt_region_size;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.


Lemma combine_receipt_gap bo req old fresh:
receipt_separated_items bo req old ->receipt_separated_items bo req fresh ->
receipt_separated_items bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End QfS.

Module QIV.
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
Import QuM QeL Qar Qbj QaX Qam QaD Qad QZ QbT Qbd QaR Qa2 Qb8 Qbe QaJ Qa3 Qrd QbJ QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcM Qnj.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qxz QfS QbW.
Definition active_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items bo arr(old++fresh).



Import QBd Qdu.
End QIV.

Module QX1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import QhU Qdf QalD QfF Qby QgA Qn6.

Import QIV QfS QjV QaX.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
active_receipt_gap t bs pl rows n bo arr tx log builder /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Gr':instance_group t hp owns(old++fresh)).
{ apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a I Seg [Lo End];pose proof(Sep r I b len Seg).
unfold segment_apart,receipt_region_size in *;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row t tx)tx_rows fs ->instance_group t top owns(os++fs) ->old=os /\fresh=fs).
{ intros top os fs B T G;exact(record_groups_agree t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra (_ & Size & Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold heap_ptr_at in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh (proj1 Dir) Bl Tr Gr). }
exists hp,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Dom Byte Top
(N.le_refl _)(or_introl eq_refl) ltac:(rewrite Gl;reflexivity) _).
intros b len Piece a [Lo End];pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);apply Keep;lia.
+ split.
* destruct Snap as(os & fs & B & T & G & OldSep).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
* split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold heap_ptr_at in H;rewrite Top in H;injection H as <-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _) W eq_refl Dom Byte _).
intros b len a Seg [Lo End];pose proof(instance_segment_after_header s hp r Ready b len Seg);apply Keep;lia.
Qed.
End QX1.

Module QYN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck.
Local Abbreviation mark:=(binding_name "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_transaction_encoding st ->
caller_path mark sender_allocation alloc after_transaction_encoding st ->
reached QG.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->gas_cell st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
active_receipt_gap st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra st ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change after_transaction_encoding with(Seq(descriptor_write false)(Seq(descriptor_write true)descriptor_tail))in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(mid & First & Rest).
destruct(seq_prefix_step _ _ _ _ _ _ Rest eq_refl)as(v & Second & Tail).
assert(Root:reached QG.entry_call start(descriptor_write false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(descriptor_store_ordinal false start st pub count M Pub Count Root)as(j & Index & J).
destruct(proj2(reached_encoded_record start st M B At))as(bytes & len & Enc).
assert(L:w2n(slice_address txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(H:w2n(slice_address txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>slice_address txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(descriptor_stores_frame st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv & Dv & Bv & Keep).
assert(AtV:reached QG.entry_call start descriptor_tail v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(arithmetic_prefix_data _ _ _ _ _ Tail chain_id_prefix_read_only (proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor (path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor (eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ AtA),<-(Qbg.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga & Ca & _ & Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End QYN.

Module QYO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Local Abbreviation body:=(transaction_after_fresh false).
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation encoder:=(function_body guestFn_encode_transaction).
Definition lookup_globals:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)lookup_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP guest_table(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start body m ->
lower<=clock m ->caller_path mark sender_allocation alloc body m ->
exists st,caller_path mark sender_allocation alloc after_transaction_encoding st /\
reached QG.entry_call start after_transaction_encoding st /\
mapped st /\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,heap_ptr_at m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra m ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq set_balance_index from_encoding)in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(enc & Index & Tail).
change from_encoding with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]after_transaction_encoding)in Tail.
destruct(cut_binding_edge mark sender_allocation alloc enc (strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")] after_transaction_encoding eq_refl Tail)as(pc & ls & rt & v & last & Enter & Run & Edge & Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(mapped_preserved _ _ _ _ Index Mm)as Me.
destruct Enter as(vs & Args & Look & Tick);rewrite(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key lookup_globals ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(full_globals_sound key _ (preserves_key_sound key 24) encoder (All key In)
(set_locals ls(dec_clock enc)) last _ (proj1 Me) Run).
apply(proj2(balance_index_frame m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[apply Names;cbn[lookup_globals List.In];tauto|]].

intros hp Hp.
destruct(ordinary_prefix_arenas start m lower M B U P At Cut)as(h & fp & sp & Ap & O).
pose proof(proj1 Ap)as H;unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
destruct(balance_index_frame m enc Index)as(Mem & Gl).
assert(Ae:arena_pointers enc hp fp sp).
{ destruct Ap as(A & Fp & Sp);unfold arena_pointers;rewrite !Gl by discriminate;auto. }
destruct(wrapper_encoding_frame (set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top & Post & Ord & Grow & Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Index)as(Di & _ & Bi & _).
pose proof Ord as(_ & Limit & _ & _ & _ & Al & _).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp (proj1 Post)
Al (conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[lookup_globals List.In]in *;tauto))as(Gt & Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(ordinary_mark_layout_older m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp (proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End QYO.

Module QaoF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0l QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4K Qns QmX QC0 Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkv Qakh Qaal QqA.
Import QcJ Qcb Qazx QcvM Qde.
Theorem beacon_witness_scratch_order input ctxt s0 k b sys lower ws bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n ws /\ w2n ws+8<=w2n bs /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(first & hp & owner & lo & hi & base & row & Site & _ & _ & Layout & Order).
pose proof(unique_beacon_call_state start b first (evaluate_decls_functions _ guestAst s0 D) B Site)as <-.
destruct Layout as(_ & _ & Front & Earlier & _ & W & Registered & G & _).
rewrite Ws in W;injection W as <-. rewrite Bs in G;injection G as <-.
destruct Registered as(_ & _ & _ & Scratch & _).
split;[lia|split;[exact(proj1 Order)|]].
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & hp0 & ws0 & bs0 & bo & item & Site0 & Path & H & Limit & Bs0 & Older & Work & Cache & Rest).
destruct Work as(_ & _ & _ & nib & Nib & _).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End QaoF.

Module Qb9H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qek QaRC Qavt Qf7 Qbr Qbb Qfa Qaa QJ Qaf Qan Qay QaV QG QeJ QaM Qcc Qag QT QN QU Qci Qbc Qmf QY Qcp Qdc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaZ QaOS.
Import SourceSemantics.
Import QaUs QdZ QcN Qap Qad Qae Qd5 Qfv QfA QbuK Qak QfU.
Import QZ QaVq QaDb QaY3.
Theorem initialized_header_transaction_spans input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n /\QaDb.descriptors_below_payload h arr n pl /\
w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr /\descriptor_order start hdr (pl+n2w 32)%w /\w2n sponge_frontier<=w2n si /\descriptor_order start hdr si /\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors_with_witness input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & (Size & arr & n & Arr & Num & Bound & Order & Fits & [Raw Ranges]) & Witness).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|split].
+ apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+ split;[unfold QaDb.descriptors_below_payload;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
* right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
* split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia|exact Order]].
Qed.
End Qb9H.

Module QcOh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import QfY.
Import Qf0 QfK.
Import Qfp Qai QJJ QfV QbOK QbuF Qbx2 QbO0 QbUL Qb0V Qb8v QbO1 QeW Qem QaY QFt QaL.
Import Qfv Qd5 Qa2X Qb8z Qb8A QaWr Qkd Qcii.
Import Qboz QaDb QeV.
Theorem returning_header_spans input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->descriptors_below_payload en arr n pl ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
descriptors_below_payload fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j)by(unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor & O).
assert(Ord:descriptor_order start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V (conj P (eq_ind_r (fun a=>memory en a=Word len) L Len)) ltac:(lia) ltac:(lia) Ord Prior Saved Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End QcOh.

Module QbVl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahy QafD QlN Qabn Qagc QAw Qo7.
Import QaEi QaiU QahS QahR QafR Qahx Qlk Qlx Qm1 Qnt.
Import Qbdk Qamy Qajr QajS Qad3 Qaii Qahd Qak Qav QN1 Qxl QMu Qbc QasE Qata Qah QaW Qa0.
Import Qbfd Qbfe Qatp QBm QaK8 Qatq Qaqu QauO QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg8 Qane QanF Qam2.
Import Qbg9 QbU Qap Qax.
Import Qbjh QhY Qah QaA.
Import Qbha QaY3 QaWp Qbhb Qbr QcJ QaKs.
Import QbFK Qbox Qbl6 Qbro Qbhc Qboy QeG Qbb Qa2M QbBF Qb0U QaFw Qbhe QarZ Qlo Qawf QamO.
Import QaUs QbUN QaDb QaVq QaOS Qek.
Theorem setup_transaction_spans_before_block input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail u ->
exists si pl bs,has_word u(strlit "si")si /\memory u si=Word pl /\has_word u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals u) /\decoded_tx_spans u pl bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Block & Before).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(initialized_setup_descriptors_with_witness input ctxt s0 k u D Path)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & lo' & ws' & other & _ & H & A & _).
rewrite Block in H;injection H as <-;exact A.
- apply(transport_decoded_spans b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl & rows & cnt & P & C & B & G & Top & [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qek Qaa QeJ QaZ QaOS QaVq.
Theorem header_transaction_spans_before_block input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals h) /\decoded_tx_spans h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & At & Path).
destruct(setup_transaction_spans_before_block input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data st h payload arr n (path_code _ _ C _ _ At) P Arr Count ltac:(lia) Path)as(_ & Mem & G & _ & _ & Loc).
unfold has_word in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(transport_decoded_spans st h payload bs bs Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End QbVl.

Module QbVm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import QfY.
Import Qf0 QfK.
Import Qfp Qai QJJ QfV QbOK QbuF Qbx2 QbO0 QbUL Qb0V Qb8v QbO1 QeW Qem QaY QFt QaL.
Import Qfv Qd5 Qa2X Qb8z Qb8A QaWr Qkd Qcii.
Import Qboz QaDb QeV.
Import Qcg.
Import extra.
Import Qb9H QcOh QaDb.
Local Lemma header_parameter {F}(s:state 64 F) f body params sh pc rt p:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "si",One)],(body,sh)) ->
lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->
has_word(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;reflexivity|discriminate]. Qed.
Import QbVl Qek Qah.
Theorem returned_initialized_spans input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start header_binding h ->
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\has_word h(strlit "si")si /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\allocated_through(w2n hdr)(globals fin) /\decoded_tx_spans fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached QG.entry_call start payload_header_body en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(initialized_header_transaction_spans input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:has_word en(strlit "si")si)by(exact(header_parameter h _ _ _ _ _ _ si (proj1(path_mapped _ _ _ _ M To)) Fn Lookup)).
destruct(header_transaction_spans_before_block input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(run_keeps_key _ _ (proj1 Qek.block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Obj Other) Front ltac:(lia) SiOrder Prior Saved Run Time)).
- split;[eapply returning_payload_header_floor;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
destruct(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower (pl+n2w 32)%w arr (n2w n) D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Arr (eq_ind_r (fun a=>memory h a=Word(n2w n)) Count Off)) ltac:(lia) ltac:(lia) PlOrder Prior Saved Run Time)as(P & L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(returning_header_spans input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values Rows Prior Saved Run Time).
Qed.
End QbVm.

Module Qbyu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import QfY.
Import Qf0 QfK.
Import Qfp Qai QJJ QfV QbOK QbuF Qbx2 QbO0 QbUL Qb0V Qb8v QbO1 QeW Qem QaY QFt QaL.
Import Qfv Qd5 Qa2X Qb8z Qb8A QaWr Qkd Qcii.
Import Qboz QaDb QeV.
Import Qcg.
Import extra.
Import Qb9H QcOh QaDb.
Import QbVm Qfr QaDc QaZ Qbq.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]header_buffer_mark header_binding block_hash_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qek Qah.
Theorem initialized_hash_input_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start block_hash_allocation site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\has_word site(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\allocated_through(w2n hdr)(globals site) /\decoded_tx_spans site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route (proj1 M) Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(installed_binding_edge [seq_second] header_buffer_mark _ _ _ _ _ block_hash_allocation h b header_hash_binding_route (proj1(path_mapped _ _ _ _ M To)) Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M To)) Fn Look)as ->.
destruct(returned_initialized_spans input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To (ex_intro _ vs (conj Args(conj Look Tick))) Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qbyu.

Module QbbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qbb QkS Qaa ProtectedGlobal Qap Qfr QaDc QfP QcN Qai Qs0 QaP Qb0Z.
Import Qak Qav Qbyu QaDb.
Import Qek Qah.
Theorem initialized_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start vvh_site t ->
guest_arenas t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route)(proj1 M) Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(initialized_hash_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(QaW.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(QaW.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) block_hash_allocation _ _ _ (proj1 Ms) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End QbbW.

Module QbVn.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import QaOS Qaf QaVq QbuO Qkd QaUs QeJ Qek Qbyu Qfr QaDc Qfa.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached QG.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached QG.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_digit_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start validation_site s ->has_word s(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
End QbVn.

Module QdeA.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import Qek Qah.
Theorem initialized_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start validation_site s ->
guest_arenas s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\has_word s(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\allocated_through(w2n hdr)(globals s) /\decoded_tx_spans s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(initialized_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) vvh_site _ _ _ (proj1 Mb) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(transport_decoded_spans b s pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End QdeA.

Module QdJ.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import QaOS Qaf QaVq QbuO Qkd QaUs QeJ Qek Qbyu Qfr QaDc Qfa.
Import QbVn Qde QcJ Qhe Qcb.
Definition input_nibble_order {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem validation_nibble_before_payload input ctxt s0 k s si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start validation_site s ->has_word s(strlit "si")si ->w2n si+96<=w2n pl ->input_nibble_order start pl.
Proof.
intros D start Root S Gap.
pose proof(validation_input_digit_order input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1(proj2 count_validation_path)) C Root)as(v & V & _).
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route) C V)as(a & A & _).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route C A)as(h & H & _).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & At & _).
destruct(initialized_attempt_witness_cache input ctxt s0 k st D At)as(hp & ws & bs & item & _ & _ & _ & _ & _ & (_ & _ & (digits & Hp & _) & _) & _ & Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End QdJ.

Module Qcwn.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import QbuO Qkd QaUs QeJ Qbyu Qfr Qfa.
Import Qaf Qcz QbVn QdeA Qgi QbuP QbuN QfW QhN Qav QaDc QcT.
Import QdJ Qek Qah.
Theorem initialized_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start environment_setup out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached validation_site s environment_setup t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(initialized_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia) Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)as(ws & HpW & W).
pose proof(validation_input_digit_order input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
assert(Normal:evaluate(validation_call,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
pose proof(validator_division_frame start en ws M At W)as Writes.
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) validation_site _ _ _ (proj1 Ms) eq_refl Next));exact Block|].
split;[exact(validation_nibble_before_payload input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(transport_decoded_spans s _ pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qcwn.

Module Qcwo.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qax.
Import QdS QkU Qhn.
Import Qci QbBL Qb03.
Import QeH Qaz.
Import Qcwn QaDb.
Import QdJ Qek Qah.
Theorem initialized_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start execute_suffix t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Site & Path).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct(initialized_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ At);lia) Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) environment_setup _ _ _ (proj1 Ms) eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
+ apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qcwo.

Module Qa1K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qan QbX Qay Qb3 Qbrq Qck Qcy.
Import QaA QFi QkF.
Import QaN QaP QaHf QfI Qcwo QaDb QaZ Qai Qap Qak Qav Qaa QaY Qbb.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start block_body en ->
exists u,reached QG.entry_call start exec_call u /\
clock en<=clock u /\globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents QG.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls QG.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[apply (path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.

Import QdJ Qek Qah.
Theorem initialized_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock en ->
reached QG.entry_call start block_body en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\allocated_through(w2n hdr)(globals en) /\decoded_tx_spans en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup) (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(initialized_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia) Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(transport_decoded_spans c en pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qa1K.

Module QbrO.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import Qba Qa1K Qazv QaC QfM QaRC.
Import QdJ Qek Qah.
Theorem initialized_output_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start output_init out ->
exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word out(strlit "pl")pl /\has_word out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr /\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) C Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
pose proof Rows as(_ & arr & n & A & Count & Bound & More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(p & P & W);unfold has_word in P;rewrite Si in P;injection P as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer _ (strlit "pl")40 w V)as(p & P & W);unfold has_word in P;cbn [locals set_var set_locals] in P;rewrite FLOOKUP_UPDATE in P;injection P as <-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as <- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End QbrO.

Module QcOi.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import Qba Qa1K Qazv QaC QfM QaRC.
Import QbrO QFi Qdy Qai Qs0 Qiy QlA Qih Qal6 Qa6I Qav Qgw.
Definition cleared_output_mark:=path_mark [binding_tail;seq_second] at_receipt_array.
Example cleared_output_route:unique_route [seq_second;seq_second] cleared_output_mark output_init output_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QdJ Qek Qah.
Theorem initialized_cleared_spans input ctxt s0 k last lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock last ->
reached QG.entry_call start output_tail last ->
exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word last(strlit "pl")pl /\has_word last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals last) /\decoded_tx_spans last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ cleared_output_route (proj1 M) Root)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & _ & <-).
assert(Path:reached output_init s output_tail b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_output_spans input ctxt s0 k s lower D Prior Saved Time Begin)as(pl & hdr & arr & n & Block & Nibble & PlLow & Pl & Ntx & Arr & Count & Bound & (old & Ptr & Low & High) & Rows).
assert(A:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo & fp & sp & P & O);rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(clearing_block_globals a b bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
destruct(initialized_output_prefix_frame s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' & _ & Keep).
assert(Loc:locals b=locals a)by(destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) output_init _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Pl';exact Pl|split;[unfold has_word;rewrite Loc,(global_call_locals _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+ exists(heap_next bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+ apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End QcOi.

Module QcOj.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import Qa1K Qazv QaC QfM QaRC.
Import QbrO QFi Qdy Qai Qs0 Qiy QlA Qih Qal6 Qa6I Qav Qgw.
Import Qga QacO QaG Qfz QaI QcD Qba.
Definition builder_route:=spine_route(before_call "bal_init")output_tail.
Example reflected_builder_route:unique_route builder_route (before_call "bal_init")output_tail bal_initialization_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition factory_frame_path ds p:=forall F(s t:state 64 F)bo frame,
unique_route ds (before_call "bal_init")p bal_initialization_site ->
follows_route ds p s bal_initialization_site t ->
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Local Lemma factory_store_path ds q off value:q<>Store(gas_addr(strlit "bo")off)value ->off<88 ->factory_frame_path ds q ->
factory_frame_path(seq_second::ds)(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
assert(W:evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
apply(IH F a t bo frame (proj2 U) Path (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below).
apply(frame_below frame bo (memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(store_above s a (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset;destruct Floor as(h & _ & Hi & _);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma factory_binding_path ds q key sh args k:factory_frame_path ds q ->
factory_frame_path(binding_tail::ds)(DecCall key sh(block_factory_name k)args q).
Proof.
intros IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
destruct(installed_binding_edge ds (before_call "bal_init") _ _ _ _ _ bal_initialization_site _ _ U (proj1 M) E)as(pc & ls & rt & rv & mid & Call & Run & ->).
destruct(block_factory_frame k _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor ltac:(intros x H;specialize(Below x H);lia) Held Run)as(Floor' & Held').
pose proof(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(mapped_preserved _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem builder_factory_frame_path:factory_frame_path builder_route output_tail.
Proof.
assert(Stop:factory_frame_path [] bal_initialization_site)by(intros F s t bo frame _ (_ & <-) _ B G _ H;auto).
repeat first[exact Stop|apply factory_store_path;[discriminate|vm_compute;reflexivity|]|apply(factory_binding_path _ _ _ _ _ BlockAllocate)|apply(factory_binding_path _ _ _ _ _ BlockList)].
Qed.
End QcOj.

Module QCO.
Import Qap Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import QTW QGq QSd Qb3 Qbs QkF QaZ Qbm Qd0 QaP QbB QwV QdQ QkO.
Open Scope N_scope.
Import Qnw QcI Qbq.
Import QayU QFi Qdk QaG QaN QZ Qqp Qae.
Import QbF Qc9 Qci.
Import QaA QfJ QaHf Qazv Qb7 Qdz Qbu.
Import QfI QaNW QaGM Qatq.
Import Qa0 Qcp QaL Qem Qag Qcc QaZ Qa5 QU.
Import Qcy QaW Qa1 Q1G QaNf QbU QaMv QgO QbP Qab QbV.
Import extra.
Import Qah Qbb QkS Qaa ProtectedGlobal QfP QcN.
Import Qai Qak QbbW QaDb.
Import SourceSemantics.
Import Qa1K Qazv QaC QfM QaRC.
Import QbrO QFi Qdy Qai Qs0 Qiy QlA Qih Qal6 Qa6I Qav Qgw.
Import Qga QacO QaG Qfz QaI QcD Qba.
Import QcOi QcOj QbI QJL Qb1 QeO.
Import Qf9 QdJ Qek Qah.
Theorem initialized_builder_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start bal_initialization_site t ->
exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(initialized_cleared_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
destruct(builder_factory_frame_path _ s t bo (prior_words(w2n hdr)(memory s)) U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia) ltac:(intros addr H;reflexivity))as(Bt & Fl & Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) output_tail _ _ _ (proj1 Ms) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path);exact Pl|split].
- unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr -> memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]beacon_site_mark bal_initialization_site beacon_call_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_beacon_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start beacon_call_site site ->
exists pl hdr (bo:word 64) n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n hdr+88<=dimword 64 /\decoded_tx_spans site pl hdr /\installed_builder_regions site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ first_beacon_builder_route (proj1 M) Root)as(s & Visit & q & b & [= <-] & E & q2 & u & [= <-] & Sk & _ & <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Path:reached bal_initialization_site s beacon_call_site b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_builder_spans input ctxt s0 k s lower D Prior Saved Time Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit Time)as A.
assert(Run:evaluate(bal_call,s)=(None,b))by(inversion E;subst;assumption).
destruct(returning_builder_regions s b (w2n bo+88) Ms A Cap Run)as(Builder & lo & End & Pl' & _ & Keep).
assert(Loc:locals b=locals s)by(destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qek.block_pointer_after_init) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp & _ & Floor & _);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End QCO.

Module QcjL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF Qb1 Qdr Qgv QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import QL9 Qtj Qfu.
Import QaI QaG.
Definition output_publication_frame {F}(s t:state 64 F) key (bo:word 64) limit:=
(forall j w,key<>j ->has_word s j w ->has_word t j w) /\
(forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).

Lemma factory_publication_frame {F} k key args pc ls sh (s fin t:state 64 F)
value bo limit fields off:
let st:=set_var key(ValWord value)(set_locals(locals s)fin)in
mapped s ->output_fields s bo limit fields ->off+8<=88 ->
QJ.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->
evaluate(Store(gas_addr(strlit "bo")off)(Var Local key),st)=(None,t) ->
output_publication_frame s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo & Fit & Floor & Fields).
destruct(block_factory_frame k s fin args pc ls sh (ValWord value) limit
(prior_words limit(memory s)) M Entry Floor ltac:(auto) ltac:(intros a W;reflexivity) Run)as(_ & Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Entry Run)by auto;exact Bo. }
destruct(stored_word st t _ (Var Local key) _ value (gas_address_eval _ _ _ _ G)
ltac:(apply bind_same) Store)as(_ & _ & Other).
split.
- intros j w Ne H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store)).
apply(bind_other _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End QcjL.

Module Qb1M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF Qb1 Qdr Qgv QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import QcjL.
Lemma output_allocation_pair_frame {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields) /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_binding_on_system_path BlockAllocate key args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockAllocate s fin args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockAllocate key args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct Ent as(vs & Args & Look & _);destruct(Desc vs Args)as(bytes & Size & ->).
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(block_factory_name BlockAllocate)with(strlit "alloc")in Look;
rewrite alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en fin bytes (ValWord value)(proj1 M) eq_refl Run)
as(hp & H & Grow & Hi & Eq & _ & G) end;injection Eq as <-.
destruct L as(_ & Base & (p & Ptr & L & Max) & _);change(heap_ptr_at s value)in H;
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow Max).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n value+w2n bytes)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists(heap_next value bytes);split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next value bytes)));
rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(skip_excluded_system_prefix st sys(Store(gas_addr(strlit "bo")off)(Var Local key))q ltac:(discriminate) eq_refl
(path_mapped _ _ _ _ M At)Rest)as(t & RunStore & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) value Ls ltac:(apply bind_same) ltac:(lia) Apart RunStore)
as((B & Fit & Floor & Old) & New).
specialize(Protect t RunStore).
exists t,value,bytes;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Size|split;[exact L|]]]].
split;[|exact Protect].
split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
Qed.
Lemma output_allocation_pair {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields).
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_allocation_pair_frame key args off q s sys bo limit fields size M Bound Apart L Desc Path)
as(t & base & bytes & A & B & Sz & Low & Fields & _).
exists t,base,bytes;exact(conj A(conj B(conj Sz(conj Low Fields)))).
Qed.
Theorem receipt_request_allocation_order {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count,reached output_tail s receipt_alloc pub /\reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(64,n2w 0)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists pub,t,rcs,req,n;exact(conj A(conj Ar(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))))).
Qed.
End Qb1M.

Module Qcwp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF Qb1 QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import Qb1M QaWu Qgv Qdr QZ Qai QaP.
Theorem initialized_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists pub t bo rcs req count,reached QG.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached QG.entry_call start after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes in End;assert(Bound:w2n rcs+w2n count*16+16<=w2n req)by lia;exists pub,t,bo,rcs,req,count.
exact(conj Root(conj Count(conj(reached_trans _ _ _ _ _ _ At T)(conj Rest(conj Space(conj Bound Fields)))))).
Qed.
End Qcwp.

Module QbPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import Qb1M QaWu Qgv Qdr QZ Qai QaP.
Import Qcwp Qb1 QgE Qc4 Qkv.
Lemma request_fields_reach_builder {F}(s sys:state 64 F)bo limit fields:
mapped s ->(forall off v,List.In(off,v)fields ->off<=64) ->output_fields s bo limit fields ->reached after_request_publish s sysbody sys ->
exists t,reached after_request_publish s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\output_fields t bo limit fields.
Proof.
intros M Older L R.
set(tail:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(output_factory_pair BlockList (strlit "rls") _ 72 tail s sys bo _ fields M eq_refl ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) L R)as(u & _ & A & Rest & Lu & _).
destruct(skip_excluded_system_prefix u sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M A) Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(output_fields_store_above u t bo _ _ 80 _ (path_mapped _ _ _ _ M A) Lu ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) StoreRun).
Qed.
Theorem beacon_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists pub b bo rcs req count,reached QG.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_receipt_request_order input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(pub & t & bo & rcs & req & count & Pub & Count & T & Rest & Space & EndSize & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(request_fields_reach_builder t sys bo (w2n req+128) [(56,req);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M T)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields Rest)as(b & B & Next & Fb).
pose proof(reached_trans _ _ _ _ _ _ T B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,bo,rcs,req,count;split;[exact Pub|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Space(conj EndSize AfterFields)))]]].
Qed.
End QbPR.

Module QcOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF Qb1 Qdr Qgv QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import QL9 Qtj Qfu Qb1M.
Import QcjL QaI.
Lemma output_vector_pair {F} key off q(s sys:state 64 F)bo limit fields:
let cmd:=DecCall key One(strlit "lst_new")block_list_args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
reached cmd s sysbody sys ->
exists t l data,reached cmd s q t /\reached q t sysbody sys /\limit<=w2n l /\w2n l+24<=w2n data /\
output_fields t bo(w2n data+128)((off,l)::fields) /\vector_words t l data 0 16 /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Path.
destruct(output_binding_on_system_path BlockList key block_list_args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockList s fin block_list_args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockList key block_list_args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct(block_list_entry s pc ls sh(proj1 M)Ent)as(-> & State);rewrite State in Run.
destruct L as(_ & Base & (l & Ptr & Low & Max) & _).
destruct(heap_list_vector_storage (initial_vector_entry s)fin l (ValWord value)(proj1 M) Ptr Max Run)
as(esz & cap & Esz & Cap & Next & Room & Eq & Head & Words).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-;injection Eq as ->.
set(data:=heap_next l(n2w 24))in *;set(top:=heap_next data(n2w 128))in *.
change(heap_ptr_at fin top)in Next;change(w2n data+128<=w2n top<=w2n heap_limit)in Room.
set(st:=set_var key(ValWord l)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n data+128)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[exists top;exact(conj Next Room)|exact Fields]]]. }
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")off)(Var Local key))q
ltac:(discriminate) eq_refl(path_mapped _ _ _ _ M At)Rest)as(t & Write & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) l Ls ltac:(apply bind_same) ltac:(lia) Apart Write)as((B & Fit & Floor & Old) & New).
destruct(stored_word st t _ (Var Local key) _ l (gas_address_eval _ _ _ _ (proj1 Ls)) ltac:(apply bind_same) Write)as(_ & _ & Preserve).
exists t,l,data;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Low|split;[exact(proj1 Head)|split]]]].
- split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
- split;[|exact(Protect t Write)].
assert(Frame:forall i,i+8<=24 ->gas_cell t l i=gas_cell fin l i).
{ intros i I;unfold gas_cell;apply Preserve;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt top);lia);lia. }
destruct Words as(Data & Count & Capacity);split;[rewrite Frame by lia;exact Data|split;rewrite Frame by lia;assumption].
Qed.

Definition output_count_site :=
Seq (Store (gas_addr (strlit "bo") 80) (Var Local (strlit "ntx"))) bal_initialization_site.




Lemma published_vector_words {F}(s t:state 64 F) key bo limit l data count cap:
output_publication_frame s t key bo limit ->
w2n bo+88<=w2n l -> w2n l+24<=limit -> limit<dimword 64 ->
vector_words s l data count cap -> vector_words t l data count cap.
Proof.
intros (_ & Keep) Lo Hi Fit (D & N & C).
assert(E:forall i,i+8<=24 ->gas_cell t l i=gas_cell s l i).
{ intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
split;[rewrite E by lia;exact D|split;rewrite E by lia;assumption].
Qed.

Theorem both_receipt_vectors_at_builder {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count logs logdata stable data,
reached output_tail s receipt_alloc pub /\ reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields t bo(w2n data+128)[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
vector_words t logs logdata 0 16 /\ vector_words t stable data 0 16 /\
leaf_table_slot t bo 80 count.
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair_frame (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb & F1).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.

destruct(output_vector_pair (strlit "logs") 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)ltac:(lia)
ltac:(intros j x [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & logs & logdata & C & Cr & Logs & Logdata & Lc & Vc & F2).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair_frame (strlit "reqs")req_args 56 after_request_publish c sys bo _
[(40,logs);(32,rcs);(64,n2w 0)] _ (path_mapped _ _ _ _ M AC)ltac:(lia)
ltac:(intros j x [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(u & req & bytes & U & Ur & -> & Req & Lu & F3).
pose proof(reached_trans _ _ _ _ _ _ AC U)as AU.
destruct(output_vector_pair (strlit "rls") 72 output_count_site u sys bo _
[(56,req);(40,logs);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M AU)ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[]]]]];apply(f_equal fst)in E;cbn in E;lia)Lu Ur)
as(v & stable & data & V & Vr & Stable & Data & Lv & Sv & F4).
pose proof(reached_trans _ _ _ _ _ _ AU V)as AV.
destruct(skip_excluded_system_prefix v sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))
bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M AV)Vr)
as(t & Write & More & Visit).
change(w2n req+128<=w2n stable)in Stable.
change(output_publication_frame u v (strlit "rls") bo (w2n req+128))in F4.
assert(Nv:has_word v(strlit "ntx") n).
{ apply(proj1 F4);[discriminate|apply(proj1 F3);[discriminate|apply(proj1 F2);[discriminate|apply(proj1 F1);[discriminate|exact Ntx]]]]. }
destruct(output_fields_store_scalar v t bo _ [(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]
80 (Var Local(strlit "ntx")) n Lv Nv ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[E|[]]]]]];apply(f_equal fst)in E;cbn in E;lia) Write)as(Lt & CountSlot).
destruct(stored_word v t _ (Var Local(strlit "ntx")) _ n (gas_address_eval _ _ _ _ (proj1 Lv)) Nv Write)as(_ & _ & Cells).
assert(F5:output_publication_frame v t (strlit "ntx") bo (w2n data+128)).
{ split;[intros j w _ H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H|].
intros a X Y;apply Cells;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia. }
destruct(proj1(proj2(proj2 Lv)))as(hp & H & Low & High).
pose proof(w2n_lt hp)as Fit.
exists pub,t,rcs,req,n,logs,logdata,stable,data.
split;[exact A|split;[exact Ar|split;[exact Ntx|]]].
refine(conj(reached_trans _ _ _ _ _ _ AV Visit)(conj More(conj Space(conj Logs(conj Logdata
(conj Req(conj Stable(conj Data(conj Lt(conj _ (conj _ CountSlot))))))))))).
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F4);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F3);try lia;exact Vc.
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia;exact Sv.
Qed.
End QcOk.

Module Qb1N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import Qb1M QaWu Qgv Qdr QZ Qai QaP.
Import Qcwp Qb1 QgE Qc4 Qkv.
Import QcOk QcjL Qfu QeO.
Theorem initialized_beacon_receipt_vectors input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists b bo rcs req count logs logdata stable data,
reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions b (w2n data+128) /\vector_words b logs logdata 0 16 /\ vector_words b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(both_receipt_vectors_at_builder s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as Arena.
assert(AllFields:output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x [E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(returning_builder_regions _ _ (w2n data+128) Mb Arena (proj1(proj2(proj2 Fb))) H)
as(Installed & edge & Floor & _ & _ & Keep) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a, _ ->memory ?fin a=_ =>
assert(Frame:output_publication_frame b fin (strlit "ntx") bo (w2n data+128))
by(split;[intros j w Ne H;unfold has_word;rewrite(discard_call_locals _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia]) end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists _,bo,rcs,req,count,logs,logdata,stable,data;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Lw].
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qb1N.

Module QWQ.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC QbH.
Import QaA Qi3 Qpc Qez QaF Qem Qbo Qaa Qay QeT.
Definition release_callees f:=existsb(fun k=>bool_decide(f=k))(map strlit["scratch_release";"frame_mem_release"]).
Example settlement_release_writes:forallb(excluded_entry memory_store_site release_callees)(functions guestAst)=true /\
excludes_site memory_store_site release_callees after_merge=true /\checked_writes after_merge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma settlement_release_frame {F}(s t:state 64 F) r frame:
code s=guest_table ->evaluate(after_merge,s)=(r,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Run;apply(holds_local frame);intros a _.
destruct settlement_release_writes as(Closed & No & Shape).
refine(run_memory_cell after_merge s a C _ (after_merge,s)(reached_root _ _) Shape r t Run).
split;intros;exfalso;match goal with H:reached after_merge s ?q ?st |- _=>pose proof(excluded_reach _ _ Closed after_merge s q st C No H)as Bad;discriminate Bad end.
Qed.
End QWQ.

Module QVi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import Qbp Qag Qcc QeY Qbt Qyn QbC Qa4 Qbg Qa7 Qan Qab Qaf.
Import Qel.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Import Quk.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Variable p:prog 64.
Hypothesis leaves:forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->preserves_phrase root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,List.In site(invariant_sites leaf p) ->allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma framed_sites_sound:invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(checked_sites_sound root start Lift Same _ _ p Check _ _).
- intros q In Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q In Pass x r t At Px E Flow)(conj (mapped_preserved _ _ _ _ E(path_mapped _ _ _ _ mapped_start At))(conj D(conj B eq_refl)))).
- intros site f args In Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args In Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
exists t;split;[exact Pt|split;[exact Mt|]].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[|exact E|exact Flow].
exists x;split;[exact Px|split;[exact(path_mapped _ _ _ _ mapped_start At)|]].
split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
End effect_proof.
End QVi.

Module Qsw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH.
Import QBm Qao QaN QbU Qjr Qcl.
Import QgU QdF.

Import Qfh Qc9 Qly.
Import Qce QcK QhL Qfo.
Import Qcx.
Theorem resuming_marked_heap_floor {F} p(s t:state 64 F) low r:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->heap_resumes r ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Resume (N.le_0_l _) Init).
Qed.
End Qsw.

Module QbrP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Theorem catalog_window_frame {F}(s t:state 64 F)bo arr pl rows n bs cell low hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->low<=w2n pl ->low<=w2n bo ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PlLo BoLo Keep Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_window_index s t bs pl rows n bo arr hp top low H Top (proj1 Span) D B ltac:(lia) ltac:(lia) ltac:(lia)
Keep ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite Keep;try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite Keep;[exact Value| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* apply(enlarge_block_cap t hp top bs tab _);[|exact(proj1 Span)].
apply(block_table_fields_frame s t hp bs tab _ Read ltac:(key_eq Names) D B);intros a Lo Hi;apply Keep;lia.
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- intros base len Piece a A;destruct A.
pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address base len Piece)as Begin.
pose proof(directory_piece_bounds s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
apply Keep;lia.
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End QbrP.

Module QYz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Local Abbreviation body:=(function_body guestFn_lst_new).
Definition list_alloc_name f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with").
Example list_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qah.entry_ok k list_alloc_name)(functions guestAst) &&
keeps_key k list_alloc_name body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QYz.

Module QS6.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaL Qbu QJ Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem before_mark_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\state_frame t=state_frame u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End QS6.

Module QTd.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import Qay QvT Qa5 QeW QaL Qb7 Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import Qi4.
Import Qaj Qci Qa0 Qg7 QhA QkT.
Import QLi Qah QaBF.
Import QOk QKq Qtj Qqs QYz QhZ Qs7 QbZ QJK QaI QZ QbQ Qc8 Qcy.
Import Qaha QS6 Qjn Q7w Qmf QJW Qtg Qez Qbu Qcp.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.
End QTd.

Module QUm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Definition encode_calls f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"add_to_bloom";"alloc";"encode_logs";"heap_mark";"heap_release";"keccak256";
"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";
"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Example encoder_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qah.entry_ok k encode_calls)(functions guestAst) &&
keeps_key k encode_calls body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Import Qi3 Qbt.
End QUm.

Module QRD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.

Import QTd QUm Qwx QzQ Qi3 Qbt QJK QLi.
Import Qcp QeY Qie.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Definition receipt_part (after:bool):=if after then stable_push else receipt_before_stable.
Definition residual_stores:=map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores.
End QRD.

Module QbGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.
Import Qtg QUm QFU Qa5 QzQ Qc8 Qbh Qez Qbz QaA.
Import QRD.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End QbGs.

Module Qbvh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.

Import QTd QUm Qwx QzQ Qi3 Qbt QJK QLi.
Import Qcp QeY Qie.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import QRD QBd Qky Qbu Qwx QaBF QTd QKq.
Import QbGs Q4c QLX Qb1f Qqs QI2 QJW.
Definition receipt_mutator_name f:=f=strlit "create_ether" \/f=strlit "lst_push" \/f=strlit "clear_account_preserving_balance".
Lemma receipt_mutator_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->receipt_mutator_name f ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Name Enter Run Flow.
destruct(decide(f=strlit "lst_push"))as[->|Other].
- assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(receipt_push_returns (set_locals ls(dec_clock s)) t r C Run Flow).
- destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_receipt_family as(Closed & Roots).
assert(In:List.In f receipt_helper_names)by(destruct Name as[->|[->| ->]];cbn[receipt_helper_names List.map List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.
Section Writers.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).






End Writers.
End Qbvh.

Module Qbvi.
Import Qaj QbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk QbC QaBF.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.

Import QTd QUm Qwx QzQ Qi3 Qbt QJK QLi.
Import Qcp QeY Qie.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import QRD QBd Qky Qbu Qwx QaBF QTd QKq.
Import QbGs Q4c QLX Qb1f Qqs QI2 QJW.
Import QtY Qfu Qbvh.


Definition vector_catalog_geometry {F}(s:state 64 F) l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->
(forall off,List.In off [0;8;16] ->~catalog_read_word s hp bs pl rows n bo arr c(l+n2w off)%w) /\
(count<cap ->~catalog_read_word s hp bs pl rows n bo arr c(data+n2w count*n2w 8)%w).



Section Pipeline.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qbvi.

Module QbVo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Import QtY QBd.
Theorem catalog_gap_excludes_word {F}(s:state 64 F)hp bs pl rows n bo arr cell dst:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
w2n pl+64<=w2n dst ->w2n bo+72<=w2n dst ->w2n bs+80<=w2n dst ->
w2n dst+8<=w2n arr+128 ->misses_block_instances s hp bs pl rows n bo arr dst ->
~catalog_read_word s hp bs pl rows n bo arr cell dst.
Proof.
intros Hp C Pl Bo Bs Upper Miss Read.
pose proof C as(_ & _ & Idx & _).
pose proof Idx as(h & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt dst);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt dst);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset in Pl by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset in Bo by lia;lia.
- unfold contained_word in Inside;lia.
- destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(Miss j k its Gr Rw q In b len Seg Inside).
+ assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q R)
(fresh_instance_is_reusable s hp r Ready));rewrite Key in Name;now injection Name).
subst q;pose proof(instance_segment_after_header s hp r Ready b len Seg);unfold contained_word in Inside;lia.
+ destruct(row_binding_member s bs _ items account_index_table Rows ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cell & Width & Stride)).
assert(Member:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer Member)).
assert(Addr:table_address peer=tab).
{ destruct Cell as(_ & A);change(gas_cell s bs 72=Word(table_address peer))in A;congruence. }
assert(E:address_table tab arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ R)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym Addr)).
rewrite E in Seg;exact(Miss log buf items Group Rows peer Member b len Seg Inside).
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.

Import Qbvi Qfu.
Lemma raw_receipt_vector_geometry {F}(s:state 64 F)hp bs pl rows n bo arr cells l data count cap:
heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap -> w2n bs+80<=w2n bo ->w2n bo+88<=w2n l ->
w2n l+24<=w2n data ->w2n data+8*cap<=w2n arr ->w2n arr+128<=w2n hp ->
(forall c,cells c ->prior_withdrawal_catalog s bo arr pl rows n bs c) ->
(forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->misses_block_instances s hp bs pl rows n bo arr dst) ->
vector_catalog_geometry s l bs pl rows n bo arr cells.
Proof.
intros Hp Limit Width Size Values Bs Lo Head End Fit Catalog Miss.
exists hp,data,count,cap;split;[exact Hp|split;[exact Limit|split;[exact Width|split;[exact Size|split;[exact Values|]]]]].
intros c C;pose proof(Catalog c C)as Cat.
pose proof Cat as((_ & _ & Pl & _) & _).
assert(A:forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->~catalog_read_word s hp bs pl rows n bo arr c dst).
{ intros dst D E;apply(catalog_gap_excludes_word s hp bs pl rows n bo arr c dst Hp Cat);try lia;auto. }
split.
- intros off In;apply A;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Room;apply A;unfold word_add,word_mul;rewrite !w2n_n2w.
all:change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia.
Qed.
End QbVo.

Module QST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0l QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4K Qns QmX QC0 Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkv Qakh QaoF QCO QaP QZ Qs7 QdJ.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbPQ QbPR QBd QCC QkF Qdr QeH Qet.
Definition receipt_catalog_seed {F}(start first:state 64 F)bs pl rows n bo arr:=
exists pub rcs count,reached QG.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
gas_cell first bo 32=Word rcs /\w2n bs+80<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr /\
forall hp dst,w2n bo<=w2n dst ->misses_block_instances first hp bs pl rows n bo arr dst.
Theorem initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_catalog_seed start first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_receipt_request_order input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & rcs & req & count & Pub & Count & B' & _ & Space & End & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) B' At));subst b'.
pose proof C as((Bs & _ & _ & RL & RE & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
destruct Fields as(Bo' & _ & _ & F1).
assert(Blookup:forall k,FLOOKUP(globals first)k=FLOOKUP(globals b)k)by(intro nm;exact(f_equal(fun x=>FLOOKUP(globals x)nm)Frame)).
rewrite Blookup,Bo' in Bo;injection Bo as <-.
assert(Ceq:forall off,gas_cell first out off=gas_cell b out off)by(intro off;exact(f_equal(fun x=>gas_cell x out off)Frame)).
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(F1 56 req(or_introl eq_refl))as(_ & _ & Req).
rewrite Ceq,Req in Arr;injection Arr as <-.
destruct(F1 32 rcs(or_intror(or_introl eq_refl)))as(_ & _ & Rc).
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out0 & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (proj1 M) B0 At));subst b0.
destruct W as(_ & Owner & _);rewrite Blookup,Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out0))in Name;rewrite Fm in Name.
change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord out0))in Name;rewrite Bo' in Name;injection Name as <-.
assert(I:initial_block_tables first owner)by(change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial).
exists pub,rcs,count;split;[exact Pub|split;[exact Count|split;[now rewrite Ceq|]]].
pose proof(proj1(proj2 I))as BsEnd.
split;[lia|split;[exact Space|split;[exact End|]]];intros hp dst Low.
apply(initial_block_instances_end first hp owner pl rows n out req dst);[lia|exact I|lia].
Qed.
End QST.

Module QcjM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfr QaZ Q1G.
Import QacO Qfz QfP.
Import Qga QlX Qa0q Qab QaC QY.
Import Qgk QbF Qb1 QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkF QwV QCC.
Import Qb1M QaWu Qgv Qdr QZ Qai QaP.
Import Qa5z QbPR.
Lemma from_encoded_array {F}(pub sys:state 64 F)bo txs lim:
mapped pub ->output_fields pub bo lim [(24,txs)] ->reached receipt_alloc pub sysbody sys ->
exists t rcs req count,has_word pub(strlit "ntx")count /\reached receipt_alloc pub after_request_publish t /\
reached after_request_publish t sysbody sys /\lim<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros M La Ar.
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(24,txs)] _
M ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof B as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(24,txs)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(24,txs)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists t,rcs,req,n;exact(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))).
Qed.

Import QgE Qc4 Qkv.
Theorem initialized_encoded_descriptor_arrays input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists pub b bo txs rcs req count,reached QG.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
assert(Tm:lower<=clock pub)by(pose proof(path_clock_bound _ _ _ _ Later);lia).
destruct(timed_transaction_array_publication start pub lower M (declaration_base _ _ _ D) U P Root Tm)
as(out & txs & c & top & C & G & Dom & Slot & Gap & Fit & H & Hi & Exact).
unfold has_word in C;rewrite Count in C;injection C as <-.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root Tm Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
assert(L:output_fields pub out(w2n top)[(24,txs)]).
{ split;[exact G|split;[lia|split;[exists top;exact(conj H(conj (N.le_refl _) Hi))|]]].
intros j x [E|[]];injection E as <- <-;split;[lia|exact(conj Dom Slot)]. }
destruct(from_encoded_array pub sys out txs _ (path_mapped _ _ _ _ M Root)L Later)
as(y & rc & reqs & c & C & Y & Next & Rc & Req & Fields2).
unfold has_word in C;rewrite Count in C;injection C as <-;rewrite Bytes in Fit,Req.
pose proof(reached_trans _ _ _ _ _ _ Root Y)as Yroot.
destruct(request_fields_reach_builder y sys out (w2n reqs+128) [(56,reqs);(32,rc);(24,txs)] (path_mapped _ _ _ _ M Yroot)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields2 Next)as(b & B & LaterB & Fb).
pose proof(reached_trans _ _ _ _ _ _ Yroot B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ LaterB);lia))as Arena.
rewrite bal_site_shape in LaterB.
destruct(reach_first _ _ _ _ LaterB)as[(Bad & _)|(phrase & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ out _ _ Mb Arena Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & EndPath)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl EndPath)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,out,_,rc,reqs,count;split;[exact Root|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|]]].
refine(conj EndPath(conj Gap(conj _ (conj _ AfterFields))));lia.
Qed.
End QcjM.

Module QnZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0l QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4K Qns QmX QC0 Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkv Qakh QaoF QCO QaP QZ Qs7 QdJ.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbPQ QbPR QBd QCC QkF Qdr QeH Qet.
Import Qb1N QbVo Qbvi Qfu QeO QbZ QST.
Import QcjM QXe.
Definition encoded_descriptor_seed {F}(start first:state 64 F)bo arr:=
exists pub count txs rcs,reached QG.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
output_fields first bo(w2n arr+128)[(56,arr);(32,rcs);(24,txs)] /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr.
Theorem first_encoded_descriptor_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
encoded_descriptor_seed start first bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_encoded_descriptor_arrays input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & txs & rcs & req & cnt & Pub & Count & At' & _ & Space & Tx & Rc & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n req+128)[(56,req);(32,rcs);(24,txs)]).
{ change(output_fields(state_frame first) out(w2n req+128)[(56,req);(32,rcs);(24,txs)]);rewrite Frame;exact Fields. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req (or_introl eq_refl))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
exists pub,cnt,txs,rcs;exact(conj Pub(conj Count(conj F(conj Space(conj Tx Rc))))).
Qed.
End QnZ.

Module Qkt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck.
Local Abbreviation mark:=(binding_name "sender").
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import Qi6 Qdh QFj Qho Qlg QbZ QcC.
Definition block_receipt_rows {F}(s:state 64 F)bs bo arr:=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->receipt_separated_items bo arr items.

Theorem ordinary_fresh_table_partition {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start QcC.fresh_tx_call pre ->
evaluate(QcC.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall h os fs,List.Forall2(represents_block_row m bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row m tx)tx_rows fs ->
instance_group m h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(os++fs) ->
heap_ptr_at pre tx /\w2n arr+128<=w2n tx /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])os /\
(forall r,List.In r os ->instance_ready pre tx r) /\
forall r,List.In r fs ->forall b bytes,instance_segments r b bytes ->w2n tx<=w2n b.
Proof.
intros M B U P Cut At Run ((Bs & PlLo & PlEnd & RowsMin & RowsEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _).
destruct Ix as(hp & journal & buf0 & items & r & H & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
destruct(fresh_call_block_frame start pre m lower M B At U P Cut Run)as(base & Ptr & T & Bg & Dom & Byte & Older).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros tx log buf G h os fs Ob Tr Group.
pose proof G as(h' & _ & _ & _ & _ & _ & BsEnd & _ & _ & Ts & _);rewrite T in Ts;injection Ts as <-.
pose proof(block_bindings_older pre m bs hp items ltac:(lia) BsEnd Dom Older Bl)as Bm.
assert(Gm:instance_group m hp (buffer_block_regions bs pl rows n journal bo arr buf0)items).
{ refine(group_data_frame pre m hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as Ready.
destruct(instance_span pre hp item base len Ready Seg);pose proof(proj1 Ready);unfold sourceBase in *;apply Older;lia. }
assert(Same:items=os).
{ apply(bound_instance_list_unique m hp h bs _ items os Bm Ob);intros item I.
- exact(proj1(proj1 Gm item I)).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_introl I)))). }
subst os;split;[exact H|split;[lia|split;[exact Bl|split;[exact(fun item I=>proj1(proj1 Gr item I))|]]]].
destruct(fresh_record_geometry start pre m M B At Run)as(base & stop & Low & Next & Name & Top & Al & Size & Tables).
rewrite T in Name;injection Name as <-.
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Bind & Ordered).
assert(Eq:fresh=fs).
{ apply(bound_instance_list_unique m stop h hp _ fresh fs Bind Tr);intros item I.
- destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & _ & Max & Ready).
exact(instance_grow_floor m endp stop item Ready Max).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_intror I)))). }
subst fs;intros item I b bytes Sg;destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & Min & Max & Ready).
pose proof(proj1(instance_span m endp item b bytes Ready Sg));lia.
Qed.
Theorem ordinary_fresh_receipt_guards {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start QcC.fresh_tx_call pre ->
evaluate(QcC.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_receipt_rows pre bs bo arr ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros M B U P Cut At Run C Sep.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(Word & Partition).
split;[exact Word|]. intros tx log buf Group h os fs Bl Tr G.
destruct(Partition tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply combine_receipt_gap;[exact(Sep tx os Bind Ready)|].
intros r I b bytes Sg;pose proof(Fresh r I b bytes Sg);unfold segment_apart,receipt_region_size;left.
destruct C as(_ & (idx & hp & key & l & block & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _);lia.
Qed.
End Qkt.

Module Qm8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.

Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck.
Local Abbreviation mark:=(binding_name "sender").
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import Qi6 Qdh QFj Qho Qlg QbZ QcC.
Import Qkt QkO QdA.
Definition represented_rows {F}(s:state 64 F)bs (property:list table_instance->Prop):=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->property items.

Theorem older_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp (property:list table_instance->Prop):
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->QdA.older_words s t hp ->
represented_rows s bs property ->gas_cell t bo 24=gas_cell s bo 24 /\represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _)
H Dom Byte Older Sep.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros h' xs Bl' Ready.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bs.
pose proof(block_bindings_older s t bs hp items ltac:(lia) ltac:(lia) Dom Older Bl)as Bm.
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as R.
destruct(instance_span s hp item base len R Seg);pose proof(proj1 R);unfold sourceBase in *;apply Older;lia. }
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Sep hp items Bl (fun item I=>proj1(proj1 Gr item I))).
Qed.
Theorem older_receipt_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->QdA.older_words s t hp ->
block_receipt_rows s bs bo arr ->gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof. exact(older_block_rows s t bs pl rows n bo arr c hp (receipt_separated_items bo arr)). Qed.

Definition segments_below (limit:word 64)(items:list table_instance):=
forall r,List.In r items ->forall b bytes,instance_segments r b bytes ->w2n b+bytes<=w2n limit.
Theorem decoder_block_floor {F}(s t:state 64 F) bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->QdA.older_words s t hp ->
represented_rows t bs (segments_below hp).
Proof.
intros Cat H D B Mem;refine(proj2(older_block_rows s t bs pl rows n bo arr c hp (segments_below hp) Cat H D B Mem _)).
Unshelve. intros top xs Bind Ready.
pose proof Cat as(_ & _ & (h & j & buf & items & tab & Ptr & _ & _ & _ & _ & _ & Bl & Gr & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(X:xs=items).
{ apply(bound_instance_list_unique s top hp bs _ xs items Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r I)). }
subst xs;intros r I base len Seg;exact(proj2(instance_span s hp r base len (proj1(proj1 Gr r I)) Seg)).
Qed.

Theorem decoder_receipt_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_receipt_rows s bs bo arr ->
gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof.
intros M B U P Cut At Run C Sep.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(older_receipt_rows s t bs pl rows n bo arr c h C H Dom Byte Older Sep).
Qed.
End Qm8.

Module Qagj.
Import Base Classical.
Import words.
Import panSem.
Import Qaw Qar Qbj Qam Qa2 QaD QaJ.
Open Scope N_scope.

Lemma warm_pair_from_coverage {F}(s:state 64 F)hp msg first ak (stop:word 64) aa_row ak_row:
table_address aa_row=first ->table_address ak_row=ak ->w2n first+88<=w2n ak ->
table_bytes aa_row=20 ->table_stride aa_row=24 ->table_bytes ak_row=52 ->table_stride ak_row=56 ->
leaf_table_slot s msg 152 first ->leaf_table_slot s msg 160 ak ->
instance_ready s hp aa_row ->instance_ready s hp ak_row ->
apart_from(fun b len=>b=ak /\len=w2n stop-w2n ak)aa_row ->
(forall b len,instance_segments ak_row b len ->w2n b+len<=w2n stop) ->
List.Forall2(represents_block_row s msg)message_access_rows [aa_row;ak_row] /\
instance_group s hp(fun _ _=>False)[aa_row;ak_row] /\
List.NoDup(map table_address[aa_row;ak_row]) /\
forall r,List.In r[aa_row;ak_row] ->w2n first<=w2n(table_address r).
Proof.
intros Addr KeyAddr Order Width Sz KeyWidth KeySz AaSlot AkSlot A K Apart End.
assert(Ne:table_address aa_row<>table_address ak_row)by(rewrite Addr,KeyAddr;intros ->;lia).
assert(Cross:apart_from(instance_segments ak_row)aa_row).
{ intros b len d size Seg D;pose proof(proj1(instance_span s hp ak_row b len K Seg))as Begin.
rewrite KeyAddr in Begin;pose proof(End b len Seg).
destruct(Apart ak (w2n stop-w2n ak)d size (conj eq_refl eq_refl) D);unfold segment_apart;lia. }
split.
- unfold message_access_rows;constructor;[unfold represents_block_row;rewrite Addr;auto|].
constructor;[unfold represents_block_row;rewrite KeyAddr;auto|constructor].
- split.
+ split.
* intros r [<-|[<-|[]]];split;try assumption;intros b len d size [].
* intros r q [<-|[<-|[]]] [<-|[<-|[]]] N;try congruence;[exact Cross|exact(apart_instances _ _ Cross)].
+ split.
* cbn[map];constructor;[cbn[List.In];intuition congruence|constructor;[cbn[List.In];tauto|constructor]].
* intros r [<-|[<-|[]]];rewrite ?Addr,?KeyAddr;lia.
Qed.
End Qagj.

Module QcjN.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qar Qbj Qam Qcq Qbl Qa2 QzE.
Open Scope N_scope.

 
Lemma join_warmed_groups {F}(s:state 64 F) fence first top owns old warm:
instance_group s fence owns old ->List.NoDup(map table_address old) ->
(forall b len,owns b len ->w2n b+len<=w2n fence) ->w2n fence<=w2n first ->w2n first<=w2n top ->
instance_group s top (fun _ _=>False) warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
instance_group s top (add_interval owns fence first)(old++warm) /\List.NoDup(map table_address(old++warm)).
Proof.
intros (Old & OldPairs) NoOld Range Before After (Warm & WarmPairs) NoWarm WarmFloor.
assert(End:forall r b len,List.In r old ->instance_segments r b len ->w2n b+len<=w2n fence)
by(intros r b len I Seg;exact(proj2(instance_span s fence r b len(proj1(Old r I))Seg))).
assert(Begin:forall r b len,List.In r warm ->instance_segments r b len ->w2n first<=w2n b)
by(intros r b len I Seg;pose proof(WarmFloor r I);pose proof(proj1(instance_span s top r b len(proj1(Warm r I))Seg));lia).
assert(Cross:forall r q,List.In r old ->List.In q warm ->apart_from(instance_segments r)q).
{ intros r q I J b len d size R Q;left;pose proof(End r b len I R);pose proof(Begin q d size J Q);lia. }
split.
- split.
+ intros r Member;apply in_app_or in Member as[O|W].
* split;[exact(instance_grow_floor s fence top r(proj1(Old r O)) ltac:(lia))|].
intros b len d size [Reg|[-> ->]] Seg;[exact(proj2(Old r O)b len d size Reg Seg)|right;exact(End r d size O Seg)].
* split;[exact(proj1(Warm r W))|].
intros b len d size R Seg;left;pose proof(Begin r d size W Seg);destruct R as[R|(-> & ->)];[specialize(Range b len R)|];lia.
+ intros r q R Q Ne;apply in_app_or in R as[R|R];apply in_app_or in Q as[Q|Q].
* exact(OldPairs r q R Q Ne).
* exact(apart_instances _ _ (Cross r q R Q)).
* exact(Cross q r Q R).
* exact(WarmPairs r q R Q Ne).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr L R;apply in_map_iff in L as(r & <- & I);apply in_map_iff in R as(q & Eq & J).
specialize(End r (table_address r) 88 I ltac:(left;split;reflexivity)).
pose proof(WarmFloor q J);rewrite Eq in *;lia.
Qed.
End QcjN.

Module QAr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QcjN QbJ QfS QIV Qcm Qaw Qam Qar Qbd QaR Qa2 Qas Qbl QbT Qad Qbj QNr Qfy Qcq QZ Qa3 Qae QaJ.
Open Scope N_scope.

Definition cold_message_rows {F}(s:state 64 F)bs tx fence:=
exists old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
forall r,List.In r(old++fresh) ->instance_ready s fence r.

Theorem own_warmed_interval_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm base:
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log builder fence first)base arr) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Bo Arr Fits Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh Bl Tr G)as ReceiptGap.
assert(Cells:forall item b len a,List.In item(old++fresh) ->instance_segments item b len ->
contained_word b len a ->memory site a=memory e a).
{ intros item b len a In Seg [Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(instance_span e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]).
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(table_groups_data_frame e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G (N.le_refl _)
ltac:(pose proof(w2n_lt h);lia) ltac:(pose proof(w2n_lt h);lia) Dom Byte
ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia]) ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
assert(Range:forall b len,with_receipt_region reg base arr b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|unfold receipt_region_size;lia]. }
destruct(join_warmed_groups site h first top (with_receipt_region reg base arr)(old++fresh) warm
(extend_receipt_group site h reg _ base arr Old ReceiptGap) ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,with_receipt_region;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.








Definition warmed_message_tables {F}(site:state 64 F)(msg fence first:word 64):=
exists top warm,heap_ptr_at site top /\aligned 3 top /\w2n top<=w2n heap_limit /\
w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n top /\
List.Forall2(represents_block_row site msg)message_access_rows warm /\
instance_group site top(fun _ _=>False)warm /\List.NoDup(map table_address warm) /\
forall r,List.In r warm ->w2n first<=w2n(table_address r).
End QAr.

Module Qhv.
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
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qaw Qbj QbG QbP Qci Qdj QlR QtY QY QT Qah QU QbZ Qba Qb9 Qay Qaay Q9Q Q61 QZ9 QP8 Qap QZ Qcj Qda Qcl QcK Qce QaP Qgx QcR QbU QaD QaL QQ Qat QR2 Qa2 Qdx Qab QaB QcQ Qrs Qme Qa0 QbQ QJ Qbw Qe4 Qa5 Qaa QN QcD Qei Qam Qar Qch Qad QaX QcO Qao QhZ Qau Qn2 Qagj QAr QhX Q6h Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition table_state {F}(s:state 64 F)(lo tab:word 64)size stride:=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition below_owns(lo tab:word 64)(b:word 64)(len:N):=b=lo /\len=w2n tab-w2n lo.
Definition setter_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"htab_set"]).
Definition setter_member f:=memb f setter_family.
Example setter_keys:writer_keys_ok setter_member decoder_catalog_globals(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma owned_to_state {F}(s:state 64 F)heap lo tab size stride:
owned_heap_table s heap tab size stride(separated_segments(below_owns lo tab)tab stride) ->heap_ptr_at s heap ->aligned 3 heap=true ->
w2n heap<=w2n heap_limit ->table_state s lo tab size stride.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Next & Two & Half & Ak & An & Ao & End)H Al Lim.
exists heap,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Lim|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half array_capacity];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;split;[exact Ready|split;[exact Next|exact Two]]]]]]].
- exact(Sep lo _ (conj eq_refl eq_refl)).
Qed.

Section Insert.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis State:table_state u lo tab size stride.

Theorem table_insert_step:
table_state t lo tab size stride /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\w2n hu<=w2n ht) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Out).
pose proof(table_contents_segments u hp tab size stride a Contents Base Str8)as Segs.
assert(Hend:w2n tab<=w2n hp)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
assert(Owns:forall b len,below_owns lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len(-> & ->);lia).
assert(Sep:forall ks ns ord cap,table_outside_segment lo(w2n tab-w2n lo)tab ks ns ord cap stride ->
separated_segments(below_owns lo tab)tab stride ks ns ord cap)by(intros ks ns ord cap O b len(-> & ->);exact O).
assert(He:heap_ptr_at e hp)by exact H.
destruct Contents as(Half & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Next & Two)]).
- destruct(first_owned_table_insert e z tab hp size stride(below_owns lo tab)kv(n2w 1)v
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a);
split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Sep _ _ _ _ Out)]]]]]]]])
Owns He Lim Me Ht Hk Hv Body)as(Hz & Own & Kept).
split;[exact(owned_to_state z hp lo tab size stride Own Hz Al Lim)|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,hp;split;[exact H|split;[exact Hz|lia]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
- destruct(insert_around_segments e z tab hp kv(n2w 1)v size stride lanes(below_owns lo tab)
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;
split;[exact(Sep _ _ _ _ Out)|split;[exact Ready|split;[exact Next|split;[exact Two|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|exact End]]]]]]]])
Owns ltac:(intros c Q;exists lo,(w2n tab-w2n lo);split;[split;reflexivity|exact(Cover c Q)])
Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as((stop & Hz & Alz & Span & Own) & Kept).
split;[exact(owned_to_state z stop lo tab size stride Own Hz Alz(proj2 Span))|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,stop;split;[exact H|split;[exact Hz|exact(proj1 Span)]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
Qed.
End Insert.

 
Lemma created_state {F}(s:state 64 F)lo tab stop size stride:created_table s tab stop size stride ->w2n lo+24<=w2n tab ->
table_state s lo tab size stride.
Proof.
intros(H & Al & (Lo & Hi) & ks & ns & ord & half & Lay & Head & Empty & Half & Ak & An & Ao & End & _)Gap.
pose proof Lay as((R1 & R2 & R3) & K1 & K2 & _).
exists stop,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Hi|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;split;[exact Lay|split;[exact Head|exact Empty]]]]]]].
- unfold table_outside_segment,segment_apart;cbn[array_keys array_nodes array_order];lia.
Qed.

 
Definition warm_effect {F}(lo tab:word 64)(s t:state 64 F):=
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory s a) /\
(exists hs ht,heap_ptr_at s hs /\heap_ptr_at t ht /\w2n hs<=w2n ht) /\
memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Lemma warm_effect_trans {F}lo tab(s u t:state 64 F):warm_effect lo tab s u ->warm_effect lo tab u t ->warm_effect lo tab s t.
Proof.
intros(M1 & (h1 & h2 & A1 & B1 & C1) & D1 & E1 & G1 & K1)(M2 & (h3 & h4 & A2 & B2 & C2) & D2 & E2 & G2 & K2).
split;[intros a I;rewrite(M2 a I);exact(M1 a I)|split;[|split;[congruence|split;[congruence|split;[congruence|intros k In;rewrite(K2 k In);exact(K1 k In)]]]]].
unfold heap_ptr_at in *;rewrite B1 in A2;injection A2 as <-;exists h1,h4;split;[exact A1|split;[exact B2|lia]].
Qed.

Section Precompiles.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->query_words(base+n2w(j*20))%w 20 a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End Precompiles.

 
Definition warm_body(x i:varname)(key:exp 64):prog 64:=
Seq(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)])(Assign Local i(increment i(n2w 1))).
Section WarmLoop.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frame(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)precompile_global=FLOOKUP(globals s0)precompile_global.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frame s ->has_word s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frame s ->has_word s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.






End WarmLoop.

Import alignment.
 
Lemma query_in_segment(lo tab kv:word 64)size:aligned 3 lo=true ->aligned 3 tab=true ->w2n lo<=w2n kv ->w2n kv+size<=w2n tab ->
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Proof.
intros Al At L R a(j & J & ->);unfold contained_word.
rewrite(query_cell_address kv size j)by(pose proof(w2n_lt tab);lia).
apply aligned_w2n in Al,At;change(N.pow 2 3)with 8 in Al,At.
pose proof(N.div_mod(w2n lo)8 ltac:(lia))as Dl;pose proof(N.div_mod(w2n tab)8 ltac:(lia))as Dt.
pose proof(N.div_mod(w2n kv+j)8 ltac:(lia))as Dk;pose proof(N.mod_lt(w2n kv+j)8 ltac:(lia))as Mk.
rewrite Al in Dl;rewrite At in Dt;lia.
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
Definition sender_insert:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "aa");Var Local(strlit "sender");panLang.Const(n2w 1)].
Definition address_key:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Definition address_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)]).
Definition address_loop:=While address_guard(warm_body(strlit "aa")(strlit "i")address_key).
Definition reset_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition ak_node:=Eval vm_compute in match aa_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r)))))))=>r|_=>panLang.Skip end.
Example aa_cont_shape:aa_cont=Seq panLang.Skip(Seq sender_insert(Seq panLang.Skip(Seq reset_index(Seq warm_loop(Seq reset_index
(Seq address_loop(Seq panLang.Skip ak_node))))))).
Proof. vm_compute;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_seq_r {F}root(st0:state 64 F)mk target(u:state 64 F)a b s:reached root st0(Seq a b)s ->caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid /\reached root st0 b mid.
Proof.
intros Q P Mk;destruct(path_seq mk target u a b s P Mk)as(mid & E & R).
exists mid;split;[exact E|split;[exact R|exact(reached_child _ _ _ _ _ _ Q(seq_right_run _ _ _ _ E))]].
Qed.

 
Section Level2.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation lo:=sponge_frontier.
Variables (tab:word 64).
Hypothesis Tlo:w2n h0<=w2n tab.



End Level2.

Lemma small_lt_warm i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Example warm_loop_body:warm_loop=While warm_guard(warm_body(strlit "aa")(strlit "i")precompile_key).
Proof. vm_compute;reflexivity. Qed.
Example warm_bodies_bytes:ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")precompile_key)=true /\
ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")address_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma skip_run {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intros E;injection E as <-;reflexivity. Qed.



 
Lemma frontier_gap {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
w2n sponge_frontier+80<=w2n h0.
Proof.
intros H0 Lh Im(c0 & C0)Sp.
assert(R0:catalog_read_word m h0 bs pl rows n bo arr c0 bs)by(apply read_block;unfold contained_word;lia).
pose proof(Sp c0 _ C0 R0)as L0;pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R0)as B0.
pose proof(w2n_lt h0)as Th.
change(w2n heap_limit)with 2952790016 in Lh.
assert(W:w2n(n2w(w2n bs+72):word 64)=w2n bs+72)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(R1:catalog_read_word m h0 bs pl rows n bo arr c0(n2w(w2n bs+72)))by(apply read_block;unfold contained_word;rewrite W;lia).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R1)as B1;rewrite W in B1;lia.
Qed.

Lemma eval_cmp_less {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp Less e1 e2)=Some(ValWord(if word_lt a b then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
 
Lemma frozen_warm_gen {F}(m:state 64 F)h0 bo arr pl rows n bs cells lo' tab'(u t:state 64 F):
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo'<=w2n a) ->w2n h0<=w2n tab' ->
frozen bo arr pl rows n bs cells m h0 u ->mapped u ->be u=be m ->warm_effect lo' tab' u t ->mapped t ->
(exists ht,heap_ptr_at t ht /\w2n ht<=w2n heap_limit) ->frozen bo arr pl rows n bs cells m h0 t.
Proof.
intros H0 Im Sp Tlo Pu Mu Bu(Keep & (hu & ht & Hu & Ht & Le) & Dom & Byte & Code & Keys)Mt(ht' & Ht' & Lim).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu' & Hu' & Lo' & _) & _).
unfold heap_ptr_at in Hu,Hu',Ht,Ht';rewrite Hu in Hu';injection Hu' as <-;rewrite Ht in Ht';injection Ht' as <-.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu Mt ltac:(rewrite Byte;exact Bu)).
- exists ht;split;[exact Ht|lia].
- intros c(cc & Hc & Rd);apply Keep;unfold contained_word.
pose proof(Sp cc c Hc Rd);pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd);lia.
- exact Keys.
Qed.
Lemma aligned_88:aligned 3(n2w 88:word 64)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation lo:=(n2w 88:word 64).
 



 
Definition ak_cont:=match ak_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition key_entry:exp 64:=Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 52)]].
Definition key_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nkeys")).
Definition key_loop:=While key_guard(warm_body(strlit "ak")(strlit "i")key_entry).
Definition empty_node:=Eval vm_compute in match ak_cont with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Example ak_node_shape:ak_node=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 8)ak_cont.
Proof. vm_compute;reflexivity. Qed.
Example ak_cont_shape:ak_cont=Seq reset_index(Seq key_loop(Seq panLang.Skip empty_node)).
Proof. vm_compute;reflexivity. Qed.
Example key_body_bytes:ordinary_with_bytes(warm_body(strlit "ak")(strlit "i")key_entry)=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition table_state_in {F}(s:state 64 F)(lo tab:word 64)size stride(B:word 64):=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
forall b len,array_segments tab stride a b len ->w2n b+len<=w2n B.
Lemma state_in_of {F}(s:state 64 F)lo tab size stride B:table_state s lo tab size stride ->sourceBase<=w2n tab ->8<=stride ->
heap_ptr_at s B ->table_state_in s lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out)Base Str Hb.
unfold heap_ptr_at in H,Hb;rewrite H in Hb;injection Hb as <-.
exists hp,a;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Ct|split;[exact Out|]]]]].
intros b len S;exact(proj2(proj2(table_contents_segments s hp tab size stride a Ct Base Str b len S))).
Qed.


Lemma state_in_frame {F}(s t:state 64 F)lo tab size stride lanes B:table_state_in s lo tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & _ & _).
pose proof(End b n S);apply Keep;lia.
Qed.

 






 
Section InsertOwns.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(tab kv:word 64)(size stride lanes:N)(owns:word 64->N->Prop).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis State:exists hp a,heap_ptr_at u hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents u hp tab size stride a /\
forall b len,owns b len ->table_outside_segment b len tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Hypothesis Cover:forall a,query_words kv size a ->exists b len,owns b len /\contained_word b len a.

Theorem table_insert_owns_contents:
(exists stop new,heap_ptr_at t stop /\table_contents t stop tab size stride new /\segments_avoid owns tab stride new) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Ow).
assert(Owns:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)by(intros b len O;exact(proj2(Ow b len O))).
assert(Sep:separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a))
by(intros b len O;exact(proj1(Ow b len O))).
assert(He:heap_ptr_at e hp)by exact H.
destruct(insert_table_contents e z hp tab size stride lanes a owns kv(n2w 1)v Contents Sep Owns Cover Fit He Al Lim Base Width Str Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & New & Apart & Kept).
split;[exists stop,new;exact(conj Hz(conj New Apart))|].
split;[exact Kept|split;[exists hp,stop;exact(conj H(conj Hz(conj Alz Span)))|]].
split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]].
Qed.

Theorem table_insert_owns:
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof using All. exact(proj2 table_insert_owns_contents). Qed.
End InsertOwns.

 
Lemma aligned_heap_next p n:aligned 3(heap_next p n)=true.
Proof. unfold heap_next;apply aligned_align. Qed.
Lemma alloc_call_frame {F}(u t:state 64 F)args b ls rt v:code u=guest_table ->
QJ.entry_call u(strlit "alloc")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->
exists p nb,heap_ptr_at u p /\extra.OPT_MMAP(eval u)args=Some[ValWord nb] /\v=ValWord p /\memory t=memory u /\
memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) /\heap_ptr_at t(heap_next p nb) /\
(w2n p<=w2n heap_limit ->w2n p+w2n nb<=w2n(heap_next p nb)) /\w2n(heap_next p nb)<=w2n heap_limit.
Proof.
intros C(vs & Av & L & _)Run.
pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nb & -> & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock u))t nb v C ltac:(unfold has_word;exact Ln)Run)as(p & Hp & Room & Lim & -> & Mem & Glob).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists p,nb;split;[exact Hp|split;[exact Av|split;[reflexivity|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Run)|]]]]]]].
split;[intros k K;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]|].
split;[unfold heap_ptr_at;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact Room|exact Lim].
Qed.
Lemma word_store {F}(u t:state 64 F)a e dst w:evaluate(panLang.Store a e,u)=(None,t) ->
eval u a=Some(ValWord dst) ->eval u e=Some(ValWord w) ->
(forall c,c<>dst ->memory t c=memory u c) /\memory t dst=panSem.Word w /\pred_set.IN dst(memaddrs u) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run A E;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,E in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)))as[In|];[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
split;[intros c Nc;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact In|repeat split].
Qed.

Definition empty_cont:=match empty_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition if_piece:=Eval vm_compute in match empty_cont with Seq a _=>a|_=>panLang.Skip end.
Definition creation_branch:=Eval vm_compute in match if_piece with If _ a _=>a|_=>panLang.Skip end.
Definition call_branch:=Eval vm_compute in match if_piece with If _ _ b=>b|_=>panLang.Skip end.
Definition recipient_guard:exp 64:=Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 152)]))(panLang.Const(n2w 0)).
Definition m_store(off:N)(e:exp 64):prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])e.
Definition final_set:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "aa");panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]);panLang.Const(n2w 1)].
Definition invoke_tail:=Eval vm_compute in match empty_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r))))))=>r|_=>panLang.Skip end.
Example empty_node_shape:empty_node=DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]empty_cont.
Proof. vm_compute;reflexivity. Qed.
Example empty_cont_shape:empty_cont=Seq if_piece(Seq panLang.Skip(Seq(m_store 136(panLang.Const(n2w 1)))(Seq final_set(Seq panLang.Skip
(Seq(m_store 152(Var Local(strlit "aa")))(Seq(m_store 160(Var Local(strlit "ak")))invoke_tail)))))).
Proof. vm_compute;reflexivity. Qed.
Example if_piece_shape:if_piece=If recipient_guard creation_branch call_branch.
Proof. vm_compute;reflexivity. Qed.
Example invoke_tail_marked:process_message_binding invoke_tail=true.
Proof. vm_compute;reflexivity. Qed.

Lemma load_value {F}(s:state 64 F)e a w:eval s e=Some(ValWord a) ->pred_set.IN a(memaddrs s) ->memory s a=panSem.Word w ->
eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros E D M;cbn[eval];rewrite E;cbn[mem_load mem_load_f is_wf_shape ValWord].
destruct(classical_dec(pred_set.IN a(memaddrs s)))as[_|N0];[rewrite M;reflexivity|contradiction].
Qed.
Example heap_not_catalog:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=false.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_not_heap k:List.In k decoder_catalog_globals ->k<>strlit "heap_ptr".
Proof.
intros In E;subst k;pose proof heap_not_catalog as H.
assert(B:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=true)
by(apply existsb_exists;exists(strlit "heap_ptr");split;[exact In|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
 
Lemma m_store_frame {F}(u t:state 64 F)off e mv:evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall v,eval u e=Some v ->exists w,v=ValWord w) ->
exists w,eval u e=Some(ValWord w) /\(forall c,c<>(mv+n2w off)%w ->memory t c=memory u c) /\memory t(mv+n2w off)%w=panSem.Word w /\
pred_set.IN(mv+n2w off)%w(memaddrs u) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run Lm Wd.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
pose proof Run as Run';unfold m_store in Run';rewrite evaluate_eqn in Run';cbn[evaluate_body]in Run';rewrite A in Run'.
destruct(eval u e)as[v|]eqn:E;[|discriminate Run'].
destruct(Wd v eq_refl)as(w & ->).
exists w;split;[reflexivity|exact(word_store u t _ e _ w Run A E)].
Qed.

 
Fixpoint m_chain(l:list(N*exp 64)):prog 64:=match l with
|[]=>panLang.Skip |[(o,e)]=>m_store o e |(o,e)::r=>Seq(m_store o e)(m_chain r) end.
Definition word_exp(e:exp 64):=match e with panLang.Const _|panLang.Load One _|Var Local _=>true|_=>false end.
Definition tx_load(k:N):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w k)]).
Definition call_stores:=[(32,tx_load 152);(88,tx_load 192);(96,tx_load 200);(112,Var Local(strlit "empty"));(120,panLang.Const(n2w 0));(104,tx_load 152)].
Definition creation_stores:=[(32,Var Local(strlit "ct"));(88,Var Local(strlit "empty"));(96,panLang.Const(n2w 0));(112,tx_load 192);(120,tx_load 200);(104,panLang.Const(n2w 0))].
Example call_branch_shape:call_branch=m_chain call_stores.
Proof. vm_compute;reflexivity. Qed.
Definition creation_call:prog 64:=panLang.Call(Some(None,None))(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")].
Example creation_branch_shape:creation_branch=DecCall(strlit "sa")One(strlit "get_account")[Var Local(strlit "sender")]
(DecCall(strlit "ct")One(strlit "alloc")[panLang.Const(n2w 24)](Seq creation_call(m_chain creation_stores))).
Proof. vm_compute;reflexivity. Qed.

Lemma m_chain_frame {F}l(u t:state 64 F)mv:evaluate(m_chain l,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)l ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
(forall c,(forall o e,List.In(o,e)l ->c<>(mv+n2w o)%w) ->memory t c=memory u c) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
revert u;induction l as[|[o e]r IH];intros u Run Lm Wd.
- cbn[m_chain]in Run;apply skip_run in Run;subst t;repeat split;intros;reflexivity.
- destruct r as[|p r'].
+ cbn[m_chain]in Run;destruct(m_store_frame u t o e mv Run Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
split;[intros c N;apply K;exact(N o e(or_introl eq_refl))|exact(conj L(conj G(conj D(conj B C))))].
+ change(m_chain((o,e)::p::r'))with(Seq(m_store o e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x o e mv E1 Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
destruct(IH x E2 ltac:(rewrite L;exact Lm)ltac:(intros o' e' In s v Ls;rewrite L in Ls;exact(Wd o' e'(or_intror In)s v Ls)))as(K' & L' & G' & D' & B' & C').
split;[intros c N;rewrite(K' c ltac:(intros o' e' In;exact(N o' e'(or_intror In))));apply K;exact(N o e(or_introl eq_refl))|].
split;[congruence|split;[congruence|split;[congruence|split;congruence]]].
Qed.
Lemma m_chain_last_literal {F}prefix off literal (u t:state 64 F)mv:
let stores:=prefix++[(off,panLang.Const literal)] in
evaluate(m_chain stores,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)stores ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
memory t(mv+n2w off)%w=panSem.Word literal.
Proof.
revert u;induction prefix as[|[o e] rest IH];intros u stores Run Name Wd.
- destruct(m_store_frame u t off (panLang.Const literal) mv Run Name (fun v E=>Wd _ _ (or_introl eq_refl) u v eq_refl E))
as(w & E & _ & Put & _);cbn[eval]in E;injection E as <-;exact Put.
- assert(Shape:m_chain stores=Seq(m_store o e)(m_chain(rest++[(off,panLang.Const literal)])))by(destruct rest;reflexivity).
rewrite Shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Put & Tail).
destruct(m_store_frame u x o e mv Put Name(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & _ & _ & _ & L & _).
apply(IH x Tail);[rewrite L;exact Name|].
intros o' e' In y v Ly E;apply(Wd o' e'(or_intror In)y v);[now rewrite <-L|exact E].
Qed.
 
Lemma m_chain_head {F}e r(u t:state 64 F)mv:evaluate(m_chain((32,e)::r),u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e',List.In(o,e')((32,e)::r) ->forall(s:state 64 F)v,locals s=locals u ->eval s e'=Some v ->exists w,v=ValWord w) ->
(forall o e',List.In(o,e')r ->(mv+n2w 32)%w<>(mv+n2w o)%w) ->
exists w,eval u e=Some(ValWord w) /\memory t(mv+n2w 32)%w=panSem.Word w /\pred_set.IN(mv+n2w 32)%w(memaddrs u).
Proof.
intros Run Lm Wd Ne;destruct r as[|p r'].
- cbn[m_chain]in Run;destruct(m_store_frame u t 32 e mv Run Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & _).
exists w;exact(conj Ew(conj M D)).
- change(m_chain((32,e)::p::r'))with(Seq(m_store 32 e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x 32 e mv E1 Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & L & _).
destruct(m_chain_frame(p::r')x t mv E2 ltac:(rewrite L;exact Lm)
ltac:(intros o e' In s v Ls;rewrite L in Ls;exact(Wd o e'(or_intror In)s v Ls)))as(K & _).
exists w;split;[exact Ew|split;[rewrite(K _ Ne);exact M|exact D]].
Qed.

 
Lemma state_in_frame_above {F}(s t:state 64 F)tab size stride lanes B:table_state_in s(n2w 88)tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,w2n tab<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t(n2w 88)tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & N24 & _).
pose proof(End b n S)as Eb.
assert(Tb:w2n tab<=w2n b).
{ unfold table_outside_segment,segment_apart in Out;rewrite W88 in Out.
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
destruct Out as(O1 & O2 & O3 & O4);[lia|destruct O2;lia|destruct O3;lia|destruct O4;lia]. }
apply Keep;lia.
Qed.
Lemma off_word(mv:word 64)o:w2n mv+o<dimword 64 ->w2n(mv+n2w o)%w=w2n mv+o.
Proof. intros B;exact(frame_slot_offset mv o B). Qed.

 
Lemma call_branch_run {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)r ev:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->eval s6(tx_load 152)=Some(ValWord r) ->
evaluate(call_branch,s6)=(None,s7) ->
(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell s7 mv field=gas_cell s6 mv field) /\(forall x,w2n x<w2n mv ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\locals s7=locals s6 /\globals s7=globals s6 /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->memory s7 c=memory s6 c) /\memory s7(mv+n2w 32)%w=panSem.Word r /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im M6 B6 P6 Lm Le Hm Mt Er Run;rewrite call_branch_shape in Run.
pose proof(w2n_lt tab)as Tt.
assert(Wd:forall o e,List.In(o,e)call_stores ->forall(s:state 64 F)v,locals s=locals s6 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[call_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Le in Ev;injection Ev as <-;eauto|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame call_stores s6 s7 mv Run Lm Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl call_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[call_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(tx_load 152)(List.tl call_stores)s6 s7 mv Run Lm Wd Ne)as(w & Ew & Mw & Dw).
rewrite Er in Ew;injection Ew as <-.
assert(Far:forall c,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)call_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as C6.
assert(M7:mapped s7)by(split;[rewrite C;exact(proj1 M6)|rewrite D;exact(proj2 M6)]).
assert(B7:be s7=be m)by(rewrite B;exact B6).
split.
{ intros field Small;unfold gas_cell;apply K;intros o e In E;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
split;[intros x X;apply K,Far;left;exact X|].
split;[apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s6 s7 C6 M7 B7 G);
intros a A;apply K,Far;left;lia|].
split;[exact M7|split;[exact B7|split;[exact L|split;[exact G|split;[exact D|split;[|split;[exact Mw|exact Dw]]]]]]].
intros c Tc;apply K,Far;right;lia.
Qed.

Lemma bind_run {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var k v(set_locals(locals s)z))=(None,last) /\t=leave_local s last k.
Proof.
intros Run;destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & last & Edge & Body & ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[eassumption|reflexivity]]].
Qed.
Lemma leave_local_other {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(leave_local s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold leave_local;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Definition creation_call_at {F}(m:state 64 F)h0 bo arr pl rows n bs cells (u:state 64 F)(minimum:N):=
forall(t:state 64 F)b ls rt v,QJ.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->minimum<=clock t ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").

Definition creation_frame {F}(m:state 64 F)h0 bo arr pl rows n bs cells:=
forall(u t:state 64 F)b ls rt v,QJ.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").




 
Definition creation_lookup_word {F}(s:state 64 F) minimum (x:word 64):=
forall(t:state 64 F)b ls rt v,QJ.entry_call s(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->minimum<=clock t ->
forall hp,heap_ptr_at s hp ->aligned 3 hp=true ->w2n hp<=w2n heap_limit ->w2n x+8<=w2n hp ->memory t x=memory s x.

Lemma creation_branch_words {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)ev H6 st pad minimum:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
creation_call_at m h0 bo arr pl rows n bs cells s6 minimum ->minimum<=clock s7 ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->w2n sponge_frontier<=w2n h0 ->
heap_ptr_at s6 H6 ->aligned 3 H6=true ->w2n H6<=w2n heap_limit ->keccak_scratch_layout s6 st pad sponge_frontier ->
evaluate(creation_branch,s6)=(None,s7) ->
gas_cell s7 mv 104=panSem.Word(n2w 0) /\
(forall field,(field<=24 \/ field=40 \/ field=48) ->w2n mv+56<=w2n H6 ->gas_cell s7 mv field=gas_cell s6 mv field) /\
(forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->creation_lookup_word s6 minimum x ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
(forall y,y<>strlit "sa" ->y<>strlit "ct" ->FLOOKUP(locals s7)y=FLOOKUP(locals s6)y) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
(exists H7 ctv,heap_ptr_at s7 H7 /\aligned 3 H7=true /\aligned 3 ctv=true /\w2n H6<=w2n ctv /\w2n ctv+24<=w2n H7 /\w2n H7<=w2n heap_limit /\
memory s7(mv+n2w 32)%w=panSem.Word ctv) /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im Sp GA Cut M6 B6 P6 Lm Le Hm Mt Fh Hs6 Al6 Li6 Lay Run.
pose proof(w2n_lt tab)as Tt.
assert(H6lo:w2n h0<=w2n H6).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as(_ & _ & (q & Q & Ql & _) & _).
unfold heap_ptr_at in Q,Hs6;rewrite Hs6 in Q;injection Q as <-;exact Ql. }
rewrite creation_branch_shape in Run.
destruct(bind_run _ _ _ _ _ s6 s7 Run)as(b1 & ls1 & rt1 & v1 & u1 & last & En1 & Ev1 & Inner & ->).
destruct(GA u1 b1 ls1 rt1 v1 En1 Ev1 ltac:(pose proof(evaluate_clock _ _ _ _ Inner) as Time;change(clock last<=clock u1)in Time;exact(N.le_trans _ _ _ Cut Time)) M6 B6 P6 H6 Hs6 Al6 Li6)as(Pu1 & Ku1 & (h1 & Hh1 & Ah1 & Lo1 & Hi1) & Du1 & Bu1 & Ks1 & Kp1).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in *.
assert(Men:mapped en)by exact(mapped_preserved _ _ _ _ Ev1(M6:mapped(set_locals ls1(dec_clock s6)))).
assert(Ben:be en=be m)by(unfold en;cbn[set_var set_locals be];rewrite Bu1;exact B6).
assert(Pen:frozen bo arr pl rows n bs cells m h0 en)by(apply(frozen_same bo arr pl rows n bs cells m h0 u1 en);[reflexivity|exact Pu1]).
assert(Hen:heap_ptr_at en h1)by exact Hh1.
destruct(bind_run _ _ _ _ _ en last Inner)as(b2 & ls2 & rt2 & v2 & u2 & last2 & En2 & Ev2 & Tail & ->).
destruct(alloc_call_frame en u2 _ b2 ls2 rt2 v2(proj1 Men)En2 Ev2)as(p & nb & Hp & Av & -> & Mu2 & Du2 & Bu2 & Cu2 & Gu2 & Hn2 & Room & Lim2).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp,Hen;rewrite Hen in Hp;injection Hp as <-.
set(en2:=set_var(strlit "ct")(ValWord h1)(set_locals(locals en)u2))in *.
assert(Men2:mapped en2)by(split;[exact(eq_trans Cu2(proj1 Men))|exact(eq_trans Du2(proj2 Men))]).
assert(Ben2:be en2=be m)by(unfold en2;cbn[set_var set_locals be];rewrite Bu2;exact Ben).
assert(Ghk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en2)k=FLOOKUP(globals en)k)by exact Gu2.
assert(He2:heap_ptr_at en2(heap_next h1(n2w 24)))by exact Hn2.
assert(Pen2:frozen bo arr pl rows n bs cells m h0 en2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en Men Ben Pen)as Cen.
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 en en2 h1 Cen Hen Men2 Ben2).
- exists(heap_next h1(n2w 24));split;[exact He2|split;[change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia|exact Lim2]].
- intros a _;unfold en2;cbn[set_var set_locals memory];rewrite Mu2;reflexivity.
- intros k In;exact(Ghk k(catalog_not_heap k In)). }
destruct(seq_done _ _ _ _ Tail)as(y1 & Ec & Es).
assert(Lct:FLOOKUP(locals en2)(strlit "ct")=Some(ValWord h1))
by(unfold en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lay2:keccak_scratch_layout en2 st pad sponge_frontier).
{ destruct Lay as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- rewrite(Ghk(strlit "keccak_st")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_st")=Some(ValWord st));rewrite Ks1;exact Ks.
- rewrite(Ghk(strlit "keccak_pad")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_pad")=Some(ValWord pad));rewrite Kp1;exact Kp. }
pose proof(call_clock_nonzero _ _ _ _ _ Ec)as Ck.
destruct(ordinary_call_exit _ _ _ _ _ Ec Logic.I)as(vs3 & b3 & ls3 & rt3 & v3 & z3 & Args3 & L3 & Body3 & _ & Ey1).
assert(Ent3:QJ.entry_call en2(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")]b3 ls3 rt3)
by(exists vs3;exact(conj Args3(conj L3 Ck))).
assert(H2lim:w2n h1+24<=w2n(heap_next h1(n2w 24)))
by(change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia).
destruct(contract_keep en2 z3 _ b3 ls3 rt3 v3 st pad(heap_next h1(n2w 24))(fun a=>w2n sponge_frontier<=w2n a /\w2n a+8<=w2n h1)
(proj1 Men2)Ent3 Lay2 He2 Lim2 ltac:(intros a(A & _);exact A)ltac:(intros a(_ & A);lia)
ltac:(intros vs o Av No;rewrite(out_dest en2(strlit "ct")_ _ h1 vs o Lct Av No);
split;[change(w2n heap_limit)with 2952790016 in Hi1;change(dimword 64)with 18446744073709551616;lia|intros a(_ & A);exact A])
Body3)as(Kept3 & Hz3).
assert(Fn3:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men2)Fn3 L3)in Body3.
pose proof(writer_keys writer_member _ guestFn_compute_contract_address en2 z3 ls3 _(proj1 Men2)contract_keys Body3)as K3.
destruct(evaluate_invariants _ _ _ _ Body3)as(D3 & _ & B3 & _).
subst y1.
set(y1:=set_locals(locals en2)z3)in *.
assert(My1:mapped y1)by exact(mapped_preserved _ _ _ _ Body3(Men2:mapped(set_locals ls3(dec_clock en2)))).
assert(By1:be y1=be m)by(unfold y1;cbn[set_locals be];rewrite B3;exact Ben2).
assert(Py1:frozen bo arr pl rows n bs cells m h0 y1).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en2 Men2 Ben2 Pen2)as Ce2.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells en2 y1 Ce2 My1 By1).
- exists(heap_next h1(n2w 24));split;[exact Hz3|].
pose proof Ce2 as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q,He2;rewrite He2 in Q;injection Q as <-;split;[exact Ql|exact Lim2].
- intros a(c & Hc & Rd);unfold y1;cbn[set_locals memory];apply Kept3;split;[exact(Sp c a Hc Rd)|].
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd);lia.
- exact K3. }
assert(Ly1:locals y1=locals en2)by reflexivity.
assert(Lmy:FLOOKUP(locals y1)(strlit "m")=Some(ValWord mv))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Lm).
assert(Ley:FLOOKUP(locals y1)(strlit "empty")=Some(ValWord ev))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Le).
assert(Wd:forall o e,List.In(o,e)creation_stores ->forall(s:state 64 F)v,locals s=locals y1 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[creation_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)
|cbn[eval]in Ev;rewrite Ls,Ly1,Lct in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;rewrite Ls,Ley in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame creation_stores y1 last2 mv Es Lmy Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl creation_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[creation_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(Var Local(strlit "ct"))(List.tl creation_stores)y1 last2 mv Es Lmy Wd Ne)as(w & Ew & Mw & Dw).
cbn[eval]in Ew;rewrite Ly1,Lct in Ew;injection Ew as <-.
assert(Far:forall c:word 64,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)creation_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
assert(Mlast:mapped last2)by(split;[rewrite C;exact(proj1 My1)|rewrite D;exact(proj2 My1)]).
assert(Blast:be last2=be m)by(rewrite B;exact By1).
assert(Plast:frozen bo arr pl rows n bs cells m h0 last2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 y1 My1 By1 Py1)as Cy.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 y1 last2 Cy Mlast Blast G).
intros a A;apply K,Far;left;lia. }
assert(Dy:memaddrs y1=memaddrs s6)by(transitivity(memaddrs en2);[exact D3|transitivity(memaddrs en);[exact Du2|exact Du1]]).
split.
{ exact(m_chain_last_literal (List.firstn 5 creation_stores) 104 (n2w 0) y1 last2 mv Es Lmy Wd). }
split.
{ intros field Small Fit;unfold gas_cell;cbn[leave_local set_locals memory].
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;lia).
rewrite K by(intros o e In E;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
unfold y1;cbn[set_locals memory];rewrite(Kept3 (mv+n2w field)%w ltac:(split;lia)).
unfold en2;cbn[set_var set_locals memory];rewrite Mu2;apply Ku1;lia. }
split.
{ intros x Floor Below Lookup;cbn[leave_local set_locals memory].
rewrite(K x(Far x ltac:(left;lia)));unfold y1;cbn[set_locals memory].
rewrite(Kept3 x ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2.
refine(Lookup u1 b1 ls1 rt1 v1 En1 Ev1 _ H6 Hs6 Al6 Li6 ltac:(lia));pose proof(evaluate_clock _ _ _ _ Inner) as Time;
change(clock last2<=clock u1)in Time;change(minimum<=clock last2)in Cut;lia. }
split;[apply(frozen_same bo arr pl rows n bs cells m h0 last2);[reflexivity|exact Plast]|].
split;[split;[exact(proj1 Mlast)|exact(proj2 Mlast)]|].
split;[exact Blast|].
split;[intros y Na Nc;rewrite(leave_local_other s6 _ _ y ltac:(intros E;exact(Na(eq_sym E))));
rewrite(leave_local_other en _ _ y ltac:(intros E;exact(Nc(eq_sym E))));rewrite L,Ly1;unfold en2;
rewrite set_var_key by(intros E;exact(Nc(eq_sym E)));unfold en;cbn[set_locals locals];rewrite set_var_key by(intros E;exact(Na(eq_sym E)));reflexivity|].
split;[cbn[leave_local set_locals memaddrs];rewrite D;exact Dy|].
split;[intros c C1 C2;cbn[leave_local set_locals memory];rewrite(K c(Far c ltac:(right;lia)));unfold y1;cbn[set_locals memory];
rewrite(Kept3 c ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2;unfold en;cbn[set_var set_locals memory];exact(Ku1 c ltac:(lia)C2)|].
split;[exists(heap_next h1(n2w 24)),h1;split;[unfold heap_ptr_at;cbn[leave_local set_locals globals];rewrite G;exact Hz3|]|rewrite<-Dy;exact Dw].
split;[exact(aligned_heap_next h1(n2w 24))|split;[exact Ah1|]];split;[lia|split;[lia|split;[exact Lim2|cbn[leave_local set_locals memory];exact Mw]]].
Qed.





Lemma eval_cmp_eq {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp asm.Equal e1 e2)=Some(ValWord(if bool_decide(a=b)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma caller_path_marked {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->mk p=true ->u=s.
Proof. intros P M;destruct P;[reflexivity|congruence|congruence|congruence]. Qed.

 
Definition created_warm_key_range {F}(s:state 64 F) (msg fence:word 64):=
gas_cell s msg 104=panSem.Word(n2w 0) /\
exists (key lo hi hp:word 64) warm,gas_cell s msg 32=panSem.Word key /\heap_ptr_at s hp /\
aligned 3 key=true /\w2n msg+176<=w2n key /\w2n fence<=w2n lo /\24<=w2n hi-w2n lo /\w2n hi<=w2n hp /\
owned_query 20 (fun b len=>b=lo /\len=w2n hi-w2n lo) key /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
(forall r,List.In r warm ->instance_ready s hp r /\
forall b len,instance_segments r b len ->segment_apart lo(w2n hi-w2n lo)b len).










Example memzero_heap_keys:writer_keys_ok hash_member[strlit "heap_ptr"](function_body guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=guest_table ->heap_ptr_at s p ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t(heap_next p(n2w 176)) /\ret=ValWord p.
Proof.
intros C Hp E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u(n2w 176)val C eq_refl B)as(m & Hm & Space & Lim & -> & Mem & G) end.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:has_word entry(strlit "m")p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body)as(args & p2 & ls2 & rt2 & val2 & z & A2 & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as <-.
pose proof(returned_expression _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof memzero_heap_keys as K;unfold writer_keys_ok in K;cbn[forallb]in K;rewrite Bool.andb_true_r in K;apply Bool.andb_true_iff in K as(Cl & Sf).
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(run_keeps_key _ _ Cl(function_body guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
split;[|reflexivity].
unfold heap_ptr_at;cbn[leave_local empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
 
Lemma m_store_low {F}(u t:state 64 F)off e mv:mapped u ->evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
w2n mv+off<dimword 64 ->
(forall c,w2n c<w2n mv ->memory t c=memory u c) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Mu Run Lm Fit.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
unfold m_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e)as[v|];[|discriminate Run].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
assert(Fl:w2n mv<=w2n(mv+n2w off)%w)by(rewrite off_word by lia;lia).
split;[intros c Lc;exact(stores_above _ _ _ _(w2n mv)Fl W c Lc)|repeat split].
Qed.

Lemma heap_next_ge(p n:word 64):w2n p+w2n n+7<dimword 64 ->w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros B;unfold heap_next;rewrite w2n_align;change(N.pow 2 3)with 8.
assert(W:w2n(p+(n+n2w 7))%w=w2n p+w2n n+7).
{ unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
rewrite(N.mod_small(w2n n+7))by lia;rewrite N.mod_small by lia;lia. }
rewrite W;pose proof(N.div_mod(w2n p+w2n n+7)8 ltac:(lia))as D;pose proof(N.mod_lt(w2n p+w2n n+7)8 ltac:(lia));lia.
Qed.

 
Definition mark_msg(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "m") && bool_decide(f=strlit "msg_new")|_=>false end.
Definition msg_node:=Eval vm_compute in match first_mark mark_msg(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition msg_cont:=match msg_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Fixpoint stores_of(p:prog 64):list(N*exp 64):=match p with
|Seq(panLang.Store(Op asm.Add[Var Local x;panLang.Const c])e)r=>if bool_decide(x=strlit "m") then(w2n c,e)::stores_of r else[]
|_=>[] end.
Fixpoint seq_stores(l:list(N*exp 64))(k:prog 64):prog 64:=match l with[]=>k|(o,e)::r=>Seq(m_store o e)(seq_stores r k)end.
Definition msg_store_list:=Eval vm_compute in stores_of msg_cont.
Example msg_node_shape:msg_node=DecCall(strlit "m")One(strlit "msg_new")[]msg_cont.
Proof. vm_compute;reflexivity. Qed.
Example msg_cont_shape:msg_cont=seq_stores msg_store_list aa_node.
Proof. vm_compute;reflexivity. Qed.
Example msg_store_offsets:forallb(fun x=>fst x<?176)msg_store_list=true.
Proof. vm_compute;reflexivity. Qed.
Example msg_sponge_keys:forallb(fun k=>keeps_key k sponge_allow msg_node)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma seq_stores_walk {F}l k root(st0 s:state 64 F)site mv:
caller_path process_message_binding invoke_message site(seq_stores l k)s ->reached root st0(seq_stores l k)s ->mapped s ->
FLOOKUP(locals s)(strlit "m")=Some(ValWord mv) ->(forall o e,List.In(o,e)l ->w2n mv+o<dimword 64) ->
exists t,caller_path process_message_binding invoke_message site k t /\reached root st0 k t /\
(forall c,w2n c<w2n mv ->memory t c=memory s c) /\locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
revert s;induction l as[|[o e]r IH];intros s P Q Ms Lm Fit.
- exists s;split;[exact P|split;[exact Q|repeat split]].
- cbn[seq_stores]in P,Q.
destruct(path_seq_r _ _ _ _ _ _ _ _ Q P eq_refl)as(x & E & P' & Q').
destruct(m_store_low s x o e mv Ms E Lm(Fit o e(or_introl eq_refl)))as(K & L & G & D & B & C).
destruct(IH x P' Q' ltac:(split;[rewrite C;exact(proj1 Ms)|rewrite D;exact(proj2 Ms)])ltac:(rewrite L;exact Lm)
ltac:(intros o' e' In;exact(Fit o' e'(or_intror In))))as(t & Pt & Qt & Kt & Lt & Gt & Dt & Bt & Ct).
exists t;split;[exact Pt|split;[exact Qt|split;[intros c Lc;rewrite(Kt c Lc);exact(K c Lc)|repeat split;congruence]]].
Qed.

 
Lemma aa_constructor_at {F}(m sn:state 64 F)h0 bo arr pl rows n bs cells site:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped sn ->be sn=be m ->frozen bo arr pl rows n bs cells m h0 sn ->(forall hp,heap_ptr_at sn hp ->aligned 3 hp=true) ->
(forall hp,heap_ptr_at sn hp ->sourceBase<=w2n hp) ->
caller_path process_message_binding invoke_message site aa_node sn ->
exists s1 tab stop,caller_path process_message_binding invoke_message site aa_cont s1 /\child_run aa_node sn aa_cont s1 /\
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) /\created_table s1 tab stop 20 24 /\heap_ptr_at sn tab /\
frozen bo arr pl rows n bs cells m h0 s1 /\mapped s1 /\be s1=be m /\
(forall y,y<>strlit "aa" ->FLOOKUP(locals s1)y=FLOOKUP(locals sn)y) /\
(forall x,w2n x+8<=w2n tab ->memory s1 x=memory sn x).
Proof.
intros H0 Im Ms Bs Ps Al Base R.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 sn Ms Bs Ps)as Cs.
pose proof Cs as(_ & _ & (tab & Tab & Lo & Hi) & _).
rewrite aa_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 Ms),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(returned_record_constructor ent mid tab 20 24 32 _ Ms Tab(Base tab Tab)Hi(Al tab Tab)ltac:(vm_compute;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created) end.
assert(Af:allocator_site(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect sn mid _ _ _ _ _ _ tab Af Ms Enter Ev Tab Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(_ & _ & Byte & _).
assert(Pm:frozen bo arr pl rows n bs cells m h0 mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 sn mid tab Cs Tab);[| |exact Grow|exact Low|exact Keys].
- exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
- rewrite Byte;exact Bs. }
exists(set_var(strlit "aa")(ValWord tab)(set_locals(locals sn)mid)),tab,stop.
split;[exact Path|split;[rewrite aa_node_shape;eapply continuation_run;eassumption|split;[|split;[|split;[exact Tab|]]]]].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
- exact Created.
- split;[apply(frozen_frame bo arr pl rows n bs cells m h0 mid);[reflexivity|exact Pm]|split].
+ exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
+ split;[cbn[set_var set_locals be];rewrite Byte;exact Bs|].
split;[|exact Low];intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.

 



 


Definition seeded_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\eval s(tx_load 152)=Some(ValWord key) /\valid key.
Definition warmed_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\((key<>n2w 0 ->gas_cell s mv 32=panSem.Word key) /\(key=n2w 0 ->created_warm_key_range s mv mv)) /\valid key.



Definition warming_header_transfer {F}(a site:state 64 F)mv:=
forall field value,(field<=24 \/ field=40 \/ field=48) ->
(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
gas_cell s1 mv field=value) ->gas_cell site mv field=value.
Definition warming_word_transfer {F}(a site:state 64 F)(mv:word 64):=
forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n mv ->memory u y=memory a y) ->
creation_lookup_word u (clock site)x) ->memory site x=memory a x.














 
Definition mark_bind(x f:string)(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit x) && bool_decide(g=strlit f)|_=>false end.
Definition sender_node:=Eval vm_compute in match first_mark(mark_bind "sender" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition keys_node:=Eval vm_compute in match first_mark(mark_bind "al_keys" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition bind_cont(p:prog 64):=match p with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition keys_size:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)];panLang.Const(n2w 8)].
Fixpoint spine_keeps(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with
|Seq a b=>keeps_local x a && spine_keeps x mk b |Dec k _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b
|DecCall k _ _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b |_=>true end.
Example sender_node_shape:sender_node=DecCall(strlit "sender")One(strlit "alloc")[panLang.Const(n2w 24)](bind_cont sender_node).
Proof. vm_compute;reflexivity. Qed.
Example keys_node_shape:keys_node=DecCall(strlit "al_keys")One(strlit "alloc")[keys_size](bind_cont keys_node).
Proof. vm_compute;reflexivity. Qed.
Example alloc_observers:
forallb(excluded_entry mark_msg Qce.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "sender" "alloc")Qce.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "al_keys" "alloc")Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_floor_checks:output_tail_floor_check(transaction_after_fresh false)=true /\
output_tail_floor_check(bind_cont sender_node)=true /\output_tail_floor_check(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_locals_kept:spine_keeps(strlit "sender")mark_msg(bind_cont sender_node)=true /\
spine_keeps(strlit "al_keys")mark_msg(bind_cont keys_node)=true /\spine_keeps(strlit "nkeys")mark_msg(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_first_marks:
first_mark(fun p=>mark_msg p || mark_bind "sender" "alloc" p)(transaction_after_fresh false)=Some sender_node /\
first_mark(fun p=>mark_msg p || mark_bind "al_keys" "alloc" p)(bind_cont sender_node)=Some keys_node.
Proof. vm_compute;split;reflexivity. Qed.
Example alloc_nodes_differ:mark_msg sender_node=false /\mark_msg keys_node=false /\mark_bind "sender" "alloc" msg_node=false /\
mark_bind "al_keys" "alloc" msg_node=false /\mark_msg msg_node=true /\mark_bind "sender" "alloc" sender_node=true /\mark_bind "al_keys" "alloc" keys_node=true.
Proof. vm_compute;repeat split. Qed.

Lemma caller_path_keeps {F}x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_keeps x mk p=true ->
FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros K;[reflexivity| | |];cbn[spine_keeps]in K;rewrite Mk in K;apply andb_true_iff in K as(K1 & K2).
- rewrite(IH K2);apply set_var_key;intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1.
- rewrite(IH K2);exact(keeps_local_sound x(a,s)K1 None mid Ev(or_introl eq_refl)).
- rewrite(IH K2);rewrite set_var_key;[reflexivity|intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1].
Qed.
Lemma caller_path_split_gen {F}mk m2 target(u:state 64 F)p s:caller_path mk target u p s ->
caller_path(fun q=>mk q || m2 q)target u p s \/
exists nd sn,m2 nd=true /\caller_path(fun q=>mk q || m2 q)nd sn p s /\caller_path mk target u nd sn.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- left;apply at_mark;rewrite Mk;reflexivity.
- destruct(m2(Dec k sh e b))eqn:M2.
+ right;exists(Dec k sh e b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_dec;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_dec;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(Seq a b))eqn:M2.
+ right;exists(Seq a b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_seq;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_seq;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(DecCall k sh f args q))eqn:M2.
+ right;exists(DecCall k sh f args q),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_bind;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_bind;try eassumption;rewrite Mk,M2;reflexivity.
Qed.

Theorem alloc_bounds_at_anchor {F}(mid a:state 64 F)h0 mv nk:
mapped mid ->heap_ptr_at mid h0 ->88<=w2n h0 ->w2n h0<=w2n heap_limit ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->heap_ptr_at a mv ->
FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) ->52*w2n nk+8<dimword 64 ->w2n nk<9223372036854775808 ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) /\
(exists akv nk',FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk') /\
w2n nk'<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk'<=w2n mv).
Proof.
intros Mmid H0 G88 Lh P Ha Lnk Nfit Nb.
destruct alloc_observers as(Om & Os & Ok);destruct alloc_floor_checks as(Ff & Fs & Fk);destruct alloc_locals_kept as(Ks & Kk & Kn).
destruct alloc_first_marks as(F1 & F2);destruct alloc_nodes_differ as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
assert(Init:pointer_property(above_floor(w2n h0))mid)by(exists h0;split;[exact H0|lia]).
change(w2n heap_limit)with 2952790016 in Lh.
 
destruct(caller_path_split_gen mark_msg(mark_bind "sender" "alloc")msg_node a _ mid P)as[L|(nd & ss & An & Pss & Rest)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L)as Fm;rewrite F1 in Fm.
pose proof(f_equal(option_map mark_msg)Fm)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pss)as Fm;rewrite F1 in Fm;injection Fm as <-.
pose proof(cut_path_reaches _ _ _ _ _ Pss)as Rss.
pose proof(path_mapped _ _ _ _ Mmid Rss)as Mss.
destruct(observed_output_floor(mark_bind "sender" "alloc")_ mid ss sender_node(w2n h0)Os(proj1 Mmid)Ff Init Rss D6)as(hs & Hs & Ls & Us).
rewrite sender_node_shape in Rest,Rss.
inversion Rest as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v ms Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame ss ms _ _ _ _ _(proj1 Mss)Enter Ev)as(p & nb & Hp & Av & -> & _ & _ & _ & Csd & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp;rewrite Hs in Hp;injection Hp as <-.
pose proof(Room Us)as Room';change(w2n(n2w 24:word 64))with 24 in Room';change(w2n heap_limit)with 2952790016 in Us.
change(w2n heap_limit)with 2952790016 in Lim.
set(ss':=set_var(strlit "sender")(ValWord hs)(set_locals(locals ss)ms))in *.
assert(Rss':reached(transaction_after_fresh false)mid(bind_cont sender_node)ss')
by(rewrite sender_node_shape;eapply reached_child;[exact Rss|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Cs':code ss'=guest_table)by(unfold ss';cbn[set_var set_locals code];rewrite Csd;exact(proj1 Mss)).
assert(Init1:pointer_property(above_floor(w2n(heap_next hs(n2w 24))))ss')by(exists(heap_next hs(n2w 24));split;[exact Hn|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont sender_node)ss' a msg_node _ Om Cs' Fs Init1(cut_path_reaches _ _ _ _ _ Path)D5)
as(ha & Ha1 & La1 & _).
unfold heap_ptr_at in Ha;rewrite Ha in Ha1;injection Ha1 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path Ks)as Lsa.
assert(Lss:FLOOKUP(locals ss')(strlit "sender")=Some(ValWord hs))
by(unfold ss';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
split;[exists hs;split;[rewrite Lsa;exact Lss|split;lia]|].
 
destruct(caller_path_split_gen mark_msg(mark_bind "al_keys" "alloc")msg_node a _ ss' Path)as[L2|(nd2 & sk & An2 & Pk & Rest2)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L2)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some msg_node)in Fm2;rewrite F2 in Fm2.
pose proof(f_equal(option_map mark_msg)Fm2)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pk)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some nd2)in Fm2;rewrite F2 in Fm2;injection Fm2 as <-.
assert(Rk:reached(transaction_after_fresh false)mid keys_node sk)by exact(reached_trans _ _ _ _ _ _ Rss'(cut_path_reaches _ _ _ _ _ Pk)).
pose proof(path_mapped _ _ _ _ Mmid Rk)as Msk.
destruct(observed_output_floor(mark_bind "al_keys" "alloc")_ mid sk keys_node(w2n h0)Ok(proj1 Mmid)Ff Init Rk D7)as(hk & Hk & Lk & Uk).
rewrite keys_node_shape in Rest2.
inversion Rest2 as[Mk2|? ? ? ? ? ? Mk2|? ? ? ? Mk2|k2 sh2 f2 args2 q2 s2 pc2 ls2 rt2 v2 mk Mk2 Enter2 Ev2 S12 S22 Path2];subst;
try(vm_compute in Mk2;discriminate Mk2).
destruct(alloc_call_frame sk mk _ _ _ _ _(proj1 Msk)Enter2 Ev2)as(p2 & nb & Hp2 & Av2 & -> & _ & _ & _ & Cd2 & _ & Hn2 & Room2 & Lim2).
unfold heap_ptr_at in Hp2;rewrite Hk in Hp2;injection Hp2 as <-.
set(sk':=set_var(strlit "al_keys")(ValWord hk)(set_locals(locals sk)mk))in *.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kn)as Lnk2.
assert(Lnks:FLOOKUP(locals sk)(strlit "nkeys")=Some(ValWord nk)).
{ rewrite<-Lnk;rewrite Lnk2;unfold sk';rewrite set_var_key by discriminate;reflexivity. }
assert(Ek:eval sk keys_size=Some(ValWord(nk*n2w 52+(n2w 8+n2w 0))%w))by(cbn[keys_size eval extra.OPT_MMAP];rewrite Lnks;reflexivity).
cbn[extra.OPT_MMAP]in Av2;rewrite Ek in Av2;injection Av2 as Enb.
assert(Wn:w2n nb=w2n nk*52+8).
{ rewrite<-Enb,(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nk)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;reflexivity. }
pose proof(Room2 Uk)as Room2';change(w2n heap_limit)with 2952790016 in Uk.
change(w2n heap_limit)with 2952790016 in Lim2.
assert(Cs2:code sk'=guest_table)by(unfold sk';cbn[set_var set_locals code];rewrite Cd2;exact(proj1 Msk)).
assert(Init2:pointer_property(above_floor(w2n(heap_next hk nb)))sk')by(exists(heap_next hk nb);split;[exact Hn2|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont keys_node)sk' a msg_node _ Om Cs2 Fk Init2(cut_path_reaches _ _ _ _ _ Path2)D5)
as(ha2 & Ha2 & La2 & _).
rewrite Ha in Ha2;injection Ha2 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kk)as Lak.
assert(Lks:FLOOKUP(locals sk')(strlit "al_keys")=Some(ValWord hk))
by(unfold sk';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
exists hk,nk;split;[rewrite Lak;exact Lks|split;[exact Lnk|split;[exact Nb|split;lia]]].
Qed.


 
End Qhv.

Module Qa5I.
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
Import SourceSemantics.
Import QkT QZ QQ.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma mapped_stores_before (vs:list(word_lab 64)) dst mem mem' a:
mem_stores dst vs ordinaryDomain mem=Some mem' ->w2n a<w2n dst ->mem' a=mem a.
Proof.
revert dst mem;induction vs as[|v vs IH];intros dst mem Write Before;cbn [mem_stores]in Write;[injection Write as <-;reflexivity|].
unfold mem_store in Write;destruct(classical_dec _)as[Domain|]in Write;[|discriminate Write].
pose proof(ordinary_cell dst Domain)as(_ & Limit).
assert(Next:w2n(dst+byte.bytes_in_word)%w=w2n dst+8)by(change(w2n(dst+n2w 8)%w=w2n dst+8);apply frame_slot_offset;change(w2n dst+8<=33806089704)in Limit;change(w2n dst+8<18446744073709551616);lia).
rewrite(IH _ _ Write ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM.
destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Theorem mapped_store_effect_before {F}(s t:state 64 F) address rhs dst a r:
mapped s ->eval s address=Some(ValWord dst) ->w2n a<w2n dst ->
evaluate(Store address rhs,s)=(r,t) ->locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Proof.
intros(_ & Dom) D Before Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite D in Run.
destruct(eval s rhs)as[v|]in Run;[|injection Run as _ <-;repeat split;reflexivity].
cbn [ValWord]in Run;rewrite Dom in Run;destruct(mem_stores dst (flatten v) ordinaryDomain (memory s))as[mem|]eqn:Write in Run;injection Run as _ <-;repeat split;try reflexivity.
exact(mapped_stores_before _ _ _ _ a Write Before).
Qed.
End Qa5I.

Module QbGt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgu Qci QY QlS QaC QaM Qn2 Qrs QuT Qaa QN QkN Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYu QZ Qp5 Qa6 QaI Qat Qsv.
Import QXl QaB Qa0 QbQ Qfn QaL Qd0 QcR Qao Qcp.
Import panProps.
Import QTU QaM.
Import SourceSemantics Parameters.
Import QQ Qa5I QkT Qba QRl.
Local Opaque evaluate.
Lemma scalar_copy_destination {F}(s t:state 64 F) address source dst:
mapped s ->eval s address=Some(ValWord dst) ->
evaluate(panLang.Store address (panLang.Load One source),s)=(None,t) ->ordinaryDomain dst.
Proof.
intros [_ Dom] A Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite A in Run.
destruct(eval s(panLang.Load One source))as[v|]eqn:R in Run;[|discriminate].
destruct(scalar_load_word _ _ _ R)as[w ->];cbn [flatten ValWord mem_stores]in Run.
unfold mem_store in Run;rewrite Dom in Run;destruct(classical_dec _)as[D|]in Run;[exact D|discriminate].
Qed.
Theorem mapped_address_row {F}(s t:state 64 F) array j a:
mapped s ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(address_row_body,s)=(None,t) ->
memory t a=memory s a /\w2n array+(j+2)*8<dimword 64 /\has_word t warm_index(n2w(j+1)).
Proof.
intros M A I Before Fit Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & last & V & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body)as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail)as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump)as(w & _ & ->);destruct(assignment_state _ _ _ _ Next)as(w2 & _ & ->).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(array_slot_number array (j+1) Fit)as Offset.
pose proof(scalar_copy_destination en u _ _ _ M Dst Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);rewrite Offset in Limit.
destruct(mapped_store_effect_before en u _ _ _ a None M Dst ltac:(rewrite Offset;lia) Put)as(_ & _ & Keep).
split;[exact Keep|split].
- change(w2n array+(j+1)*8+8<=33806089704)in Limit;change(w2n array+(j+2)*8<18446744073709551616);lia.
- pose proof(nested_stride_sound warm_index address_row_body 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
Theorem mapped_address_loop {F} array a:forall j(s t:state 64 F),
mapped s ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(listed_address_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I Before Fit Run.
change(evaluate(While listed_address_guard address_row_body,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s listed_address_guard)as[[[w]| | ]|]in Run;try discriminate.
destruct(negb _)in Run;[|injection Run as <-;reflexivity].
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
destruct(evaluate(address_row_body,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row)as Exit;destruct r;try discriminate;contradiction. }
destruct(mapped_address_row (dec_clock s) u array j a M A I Before Fit Row)as(Keep & Next & Iu).
assert(Au:has_word u(strlit "al_addrs")array)by(unfold has_word;rewrite(QaM.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
rewrite(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Iu Before ltac:(replace(j+1+1)with(j+2)by lia;exact Next) Run);exact Keep.
Qed.
Import QTC QaZ.
Theorem mapped_address_builder {F}(s t:state 64 F)array a:
mapped s ->has_word s(strlit "al_addrs")array ->w2n a<w2n array ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->
memory t a=memory s a.
Proof.
intros M A Before Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
destruct(mapped_store_effect_before s u (Var Local(strlit "al_addrs")) _ array a None M A Before Put)as(Lu & _ & Keep).
pose proof(ordinary_cell _ (scalar_copy_destination s u (Var Local(strlit "al_addrs")) _ array M A Put))as(_ & Limit).
pose proof(mapped_preserved _ _ _ _ Put M)as Mu.
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
assert(Ptr:has_word st(strlit "al_addrs")array)by(apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]);
rewrite(mapped_address_loop array a 0 st last Mu Ptr (bind_same _ _ _) Before ltac:(change(w2n array+8<18446744073709551616);change(w2n array+8<=33806089704)in Limit;lia) E);exact Keep end.
Qed.
End QbGt.

Module Qcwq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgu Qci QY QlS QaC QaM Qn2 Qrs QuT Qaa QN QkN Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYu QZ Qp5 Qa6 QaI Qat Qsv.
Import QXl QaB Qa0 QbQ Qfn QaL Qd0 QcR Qao Qcp.
Import panProps.
Import QTU QaM.
Import SourceSemantics Parameters.
Import QQ Qa5I QkT Qba QRl.
Local Opaque evaluate.

Import QbGt Qpn Qls QdR Qa9 QJ.
Definition listed_cursor {F}(s:state 64 F)array:=
mapped s /\ has_word s(strlit "al_addrs")array /\ exists j,has_word s warm_index(n2w j) /\
w2n array+(j+1)*8<dimword 64.
Lemma listed_cursor_progress {F}(s t:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->evaluate(address_row_body,s)=(None,t) ->listed_cursor t array.
Proof.
intros Low(M & A & j & I & Fit) Row.
destruct(mapped_address_row s t array j a M A I Low Fit Row)as(_ & Next & J).
split;[exact(mapped_preserved _ _ _ _ Row M)|split].
- unfold has_word;rewrite(QaM.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A.
- exists(j+1);split;[exact J|replace(j+1+1)with(j+2)by lia;exact Next].
Qed.
Local Lemma no_store_after_copy {F}(s u:state 64 F):
~lreach(Seq address_count_bump bump_index)s listed_address_store u.
Proof.
intro At;destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & _ & Right)]];[discriminate Bad| |].
all:match goal with P:lreach _ _ _ _ |- _=>destruct(lreach_first _ _ _ _ P)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]end.
Qed.
Theorem listed_store_cursor {F}(s u:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->lreach listed_address_loop s listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros Low Init At.
change(lreach(While listed_address_guard address_row_body)s listed_address_store u)in At.
assert(Step:forall(x y:state 64 F) r w,listed_cursor x array ->eval x listed_address_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(address_row_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->listed_cursor y array).
{ intros x y r w Cur _ _ _ Row [->| ->].
- exact(listed_cursor_progress (dec_clock x)y array a Low Cur Row).
- exfalso;exact(byte_flow_sound address_row_body eq_refl _ _ _ Row). }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (M & A & j & I & Fit) & G & Nz & Row)];[discriminate Bad|].
rewrite address_row_code in Row.
destruct(lreach_dec _ _ _ _ _ _ _ Row)as[(Bad & _)|(acc & _ & Body)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Here|(z & _ & After)]];[discriminate Bad| |exfalso;exact(no_store_after_copy _ _ After)].
destruct(lreach_first _ _ _ _ Here)as[(_ & ->)|(q & y & Edge & _)];[|inversion Edge].
set(en:=set_var (strlit "acc")acc(dec_clock x)).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
exists(indexed_word array(n2w(j+1))8);split.
- change(eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8)));cbn[listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite(array_slot_number _ _ Fit);lia.
Qed.
End Qcwq.

Module QbGu.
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
Import QJ Qaf Qa9 QQ QN Qae QU Qba Qaa Qan QdR QkT QbGt Qcwq QTC Qad Qab QkF QB0 QaV QaL Qub Qch Qbn QaI Qat Qls QcD QXl QRl QaM Qbq Qa5 Qxf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QaN1 Q9Q Q61 QaAM QvT Qb7 Qa5 Qxf Qme Qgg QbX Qck Qay Qbg QHZ Qbt Qce Qcl QaN Qqs QXl QbH QuT Qrs Qbu QbP Qdx QBd QhZ.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition listed_write(p:prog 64):=match p with
|Store(Op _ [Var Local k;_])_=>bool_decide(k=strlit "al_addrs")|_=>false end.
Definition cut_builder:=before_mark process_message_binding address_output_builder.
Definition after_rows:=before_mark process_message_binding after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Q9Q.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase (before_mark mark_aa(transaction_after_fresh false)) m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qbg.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof(reached_aa_store m _ _ u At)as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(QcD.stores_above _ _ _ _ _ Range W a Low).
Qed.
End QbGu.

Module Qbyv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb3 QkO QaZ Qbq.
Import QGq Qnw QTW QSd QHZ Qaa QbB Qbm QaY Qac QaP.
Import Qai QJM Qkt Qtg QhZ Qm8 QQj QbZ.
Import Qy4 QaAM Qhv Q9Q Qaf Q61 QaN1 Qb7 Qan Qaay Qxf QbGu Qbt Qbp QaL Qky QlR QZ9 Qbg Qqa Qbu.
Definition environment_message_cut:=Eval vm_compute in before_mark mark_msg environment_allocation.
Definition environment_message_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg environment_message_cut.
Definition environment_store q:=match q with panLang.Store a _=>fresh_target a || listed_write q|_=>false end.
Definition environment_writer f:=allocator_site f || bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "keccak256").
Example checked_environment_message_spine:
forallb(piece_ok prefix_leaf (fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg environment_message_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || environment_store q)environment_message_sites=true /\
first_mark mark_msg environment_allocation=Some msg_node.
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Environment.
Context {F:Type}(start e:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Variable h:word 64.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells e h).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Theorem environment_message_frozen a:
mapped start ->(exists c,cells c) ->reached QG.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->inv e ->heap_ptr_at e h ->w2n h<=w2n heap_limit ->
(forall q,List.In q environment_message_sites ->environment_store q=true ->preserves_phrase environment_message_cut e P q) ->
(forall q f args,List.In q environment_message_sites ->(f=strlit "memcpy" \/ f=strlit "keccak256") ->
calls_here q f args ->preserves_invocation environment_message_cut e P q f args) ->P a.
Proof.
intros M Cells At Path Ie H0 Limit Stores Writers.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok environment_message_cut e P mark_msg environment_message_cut).
{ apply(spine_check_sound environment_message_cut e P (frozen_same bo arr pl rows n bs cells e h)
prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mm)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
pose proof(reached_byte_order _ _ _ _ Rloc)as Bu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
pose proof(frozen_core_at bo arr pl rows n bs cells e h u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu & Hu & _ & Hi) & _).
destruct(allocator_effect u t f args b ls rt ret hu Alloc Mu Enter Run Hu Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells e h Ie H0 u t hu Cu Hu);[| |exact Grow|exact Low|exact Keys].
-- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
-- rewrite Byte;exact Bu.
* apply(Writers q f args In);[|exact Here];cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;exact Cal. }
apply(cut_path_preserves_head environment_message_cut e P mark_msg (frozen_frame bo arr pl rows n bs cells e h)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ e Path (reached_root _ _) Ok).
apply frozen_of_core;split;[exact Mm|split;[reflexivity|split;[exists h;split;[exact H0|lia]|split]]];intros;reflexivity.
Qed.


End Environment.
End Qbyv.

Module QbB5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb3 QkO QaZ Qbq.
Import QGq Qnw QTW QSd QHZ Qaa QbB Qbm QaY Qac QaP.
Import Qai QJM Qkt Qtg QhZ Qm8 QQj QbZ.
Import Qy4 QaAM Qhv Q9Q Qaf Q61 QaN1 Qb7 Qan Qaay Qxf QbGu Qbt Qbp QaL Qky QlR QZ9 Qbg Qqa Qbu.
Import alignment.
Import Qbyv QZ Qa9 Qcj Qch Qce Qcl QcK Qdx Qay Qbu QcD Qly Qae Qat QbP Qxp QsU Qbt Quk QeY.
Local Abbreviation body:=environment_message_cut.
Example environment_clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u environment_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
End QbB5.

Module Qbvj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb3 QkO QaZ Qbq.
Import QGq Qnw QTW QSd QHZ Qaa QbB Qbm QaY Qac QaP.
Import Qai QJM Qkt Qtg QhZ Qm8 QQj QbZ.
Import Qy4 QaAM Qhv Q9Q Qaf Q61 QaN1 Qb7 Qan Qaay Qxf QbGu Qbt Qbp QaL Qky QlR QZ9 Qbg Qqa Qbu.
Import alignment.
Import Qbyv QZ.
Import Q61 Q9Q QaAM Qaay Qxf QtY Qa9 Qcj Qch Qce Qcl QcK Qdx Qay Qbu QcD Qly Qae Qat QbP Qxp QsU Qbt Quk QeY Qah Q4c QZn QaG QdD QeF QsM QbU Qa5H QlC Qa8 Qap Qa1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import QP8 QbB5 QtY QbZ.
Local Abbreviation body:=environment_message_cut.
Example sponge_keys_kept:forallb(fun k=>forallb(Qah.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

 
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

End FrozenWriters.
End Qbvj.

Module QbVp.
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
Import QJ Qaf Qa9 QQ QN Qae QU Qba Qaa Qan QdR QkT QbGt Qcwq QTC Qad Qab QkF QB0 QaV QaL Qub Qch Qbn QaI Qat Qls QcD QXl QRl QaM Qbq Qa5 Qxf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QaN1 Q9Q Q61 QaAM QvT Qb7 Qa5 Qxf Qme Qgg QbX Qck Qay Qbg QHZ Qbt Qce Qcl QaN Qqs QXl QbH QuT Qrs Qbu QbP Qdx QBd QhZ.
Import Qbyv QbB5 Qhv Qy4 QbGu.
Local Abbreviation body:=environment_message_cut.
Definition cut_builder:=before_mark mark_msg address_output_builder.
Definition after_rows:=before_mark mark_msg after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Q9Q.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QB0.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase body m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qbg.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof At as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(QcD.stores_above _ _ _ _ _ Range W a Low).
Qed.

Example remaining_environment_store:
filter(fun q=>environment_store q && negb(fresh_mark q)) environment_message_sites=[listed_address_store].
Proof. vm_compute;reflexivity. Qed.
Theorem environment_stores {F}(m:state 64 F)h bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h ->w2n h<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->
forall q,List.In q environment_message_sites ->environment_store q=true ->
preserves_phrase body m(frozen bo arr pl rows n bs cells m h)q.
Proof.
intros M H L I q Member Store;destruct(fresh_mark q)eqn:Fresh.
- destruct q;try discriminate Fresh;exact(QbB5.frozen_fresh_store m h (proj1 M) H L bo arr pl rows n bs cells _ _ M I Fresh).
- assert(Only:List.In q (filter(fun q=>environment_store q && negb(fresh_mark q))environment_message_sites)).
{ apply filter_In;split;[exact Member|rewrite Store,Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[<-|[]];exact(ordinary_listed_store m h bo arr pl rows n bs cells M H L I).
Qed.
End QbVp.

Module Qbvk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaN Qgu.
Import QYu QhO QjB.


Import QXl Qab.
Import QsU Q2W.
Import Q3k QZE QaG QbU QdD QeF QlG QTC Qhf.
Import Q1x Qa1 Qa0 Q0j Qgb.
Import QBm Qap.
Import Qng Qfj QZ QU QbQ.
Import asm.
Import Q3H QsB QaB QOA QTU.
Import QXZ QZH Qa9 QcR Qpn QdR Qls QaV QB0 QP8 Q9Q Qky QbPP QBd QvT QaM Qba.
Import Qme Qa5 QaN1 QaAM Qxf QG QbZ QhZ Qch Qad Qub QkF QZ9 Qbt.
Import QcjJ Qbyv QbB5 Qbvj QbVp Qhv Qy4.
Local Abbreviation body:=environment_message_cut.
Definition cut_key_tail:=before_mark mark_msg key_allocation_tail.
Definition cut_key_fields:=before_mark mark_msg fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Example ordinary_copy_sites:filter memcpy_site environment_message_sites=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q environment_message_sites ->calls_here q(strlit "memcpy")args ->
Qbvj.memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site environment_message_sites))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.

Import QtY QFU QhZ QaAM Q61 QlR Qbg.
Example environment_shapes:forallb site_shape environment_message_sites=true.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_message_frozen_frame {F}(start e a:state 64 F)h bo arr pl rows n bs cells st pad:
mapped start ->reached QG.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
heap_ptr_at e h ->w2n h<=w2n heap_limit ->(exists c,cells c) ->
transaction_request_invariant bo arr pl rows n bs cells e ->
(forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) ->
keccak_scratch_layout e st pad sponge_frontier ->frozen bo arr pl rows n bs cells e h a.
Proof.
intros M At Path H L Cells Ie Sp Lay;pose proof(path_mapped _ _ _ _ M At)as Me.
apply(environment_message_frozen start e bo arr pl rows n bs cells h a M Cells At Path Ie H L).
- exact(environment_stores e h bo arr pl rows n bs cells Me H L Ie).
- intros q f args Member [->| ->] Here;pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q) in Good;try exact Member.
+ exact(Qbvj.frozen_memcpy_site e h bo arr pl rows n bs cells Me H L Ie q args Good Here
(ordinary_copy_indices e h q args Me H L Member Here)).
+ exact(Qbvj.frozen_keccak_site e h bo arr pl rows n bs cells Me H L Ie Sp st pad Lay q args Good Here).
Qed.
End Qbvk.

Module QaBG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp4 Qho Qb2 QJH QEP QkO QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKM QNt.

Import QT8 Qcp QFl QhZ Qs7 Qi3 Quk.

Import QVc Qpt Qi9 QmD.
Import QVb Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVh Qbe QbW QbK Qds.
Import QtY QBd.
Import QbVo Qho QjV Qdl.
Definition block_header_floor {F}(s:state 64 F)bs low:=
forall row tab,List.In row(block_rows++[account_index_table]) ->
gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab.
Lemma bound_row_header {F}(s:state 64 F)bs rows items low:
List.Forall2(represents_block_row s bs)rows items ->
(forall row tab,List.In row rows ->gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab) ->
forall item,List.In item items ->low<=w2n(table_address item).
Proof.
intros P;induction P as[|row item more rest (Slot & _) Rel IH];intros Bound q In;[contradiction|].
destruct In as[<-|Next];[apply(Bound row _ (or_introl eq_refl)(proj2 Slot))|].
apply IH;[intros r t Member;apply(Bound r t (or_intror Member))|exact Next].
Qed.
Theorem prefix_catalog_read_floor {F}(s:state 64 F)hp bs pl rows n bo arr cell low:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
low<=w2n pl ->w2n bs<=w2n bo ->block_header_floor s bs low ->
forall dst,catalog_read_word s hp bs pl rows n bo arr cell dst ->low<=w2n dst.
Proof.
intros Hp C Pl Bs Headers dst Read.
pose proof C as((_ & _ & PEnd & _) & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & Gap & Out & _) & Idx & _).
pose proof Idx as(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
destruct Out as(_ & BoEnd & _).
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- unfold contained_word in Inside;lia.
- pose proof(instance_segment_after_header s hp q R b len Seg)as Bound;unfold contained_word in Inside.
assert(L:low<=w2n(table_address q));[|lia].
destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(bound_row_header s bs _ _ low Rw Headers q In).
+ rewrite Key in Name;injection Name as E;rewrite <-E;lia.
+ apply(Headers account_index_table tab);[apply in_or_app;right;now left|exact Slot].
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.
Import Qb8 QeH Qet Qkv QG Qc4 Qai QaP Qab Qaa Qak Qbc Qaf QnZ.




Lemma header_floor_frame {F}(s t:state 64 F)bs low:
(forall off,off+8<=80 ->gas_cell t bs off=gas_cell s bs off) ->
block_header_floor s bs low ->block_header_floor t bs low.
Proof.
intros Keep Floor r tab In Slot;apply(Floor r tab In);rewrite <-Keep;[exact Slot|].
apply in_app_or in In as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
Qed.
End QaBG.
