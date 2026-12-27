From Candidate Require Import ProofBatch0004 ProofBatch0006 ProofBatch0009 ProofBatch0013 ProofBatch0000 ProofBatch0023 ProofBatch0014 ProofBatch0030 ProofBatch0015 ProofBatch0005 ProofBatch0051 ProofBatch0016 ProofBatch0026 ProofBatch0037 ProofBatch0050 ProofBatch0040 ProofBatch0003 ProofBatch0052 ProofBatch0078 ProofBatch0007 ProofBatch0035 ProofBatch0024 ProofBatch0036 ProofBatch0044 ProofBatch0034 ProofBatch0022 ProofBatch0029 ProofBatch0018 ProofBatch0001 ProofBatch0033 ProofBatch0046 ProofBatch0047 ProofBatch0042 ProofBatch0075 ProofBatch0012 ProofBatch0049 ProofBatch0053 ProofBatch0019 ProofBatch0058 ProofBatch0060 ProofBatch0038 ProofBatch0117 ProofBatch0069 ProofBatch0073 ProofBatch0095 ProofBatch0061 ProofBatch0043 ProofBatch0070 ProofBatch0054 ProofBatch0067 ProofBatch0057 ProofBatch0039 ProofBatch0086 ProofBatch0068 ProofBatch0056 ProofBatch0059 ProofBatch0055 ProofBatch0072 ProofBatch0074 ProofBatch0076 ProofBatch0087 ProofBatch0064 ProofBatch0045 ProofBatch0091 ProofBatch0080 ProofBatch0106 ProofBatch0063 ProofBatch0065 ProofBatch0028 ProofBatch0027 ProofBatch0066 ProofBatch0081 ProofBatch0077 ProofBatch0090 ProofBatch0083 ProofBatch0082 ProofBatch0088 ProofBatch0084 ProofBatch0062 ProofBatch0089 ProofBatch0011 ProofBatch0041 ProofBatch0008 ProofBatch0020 ProofBatch0025 ProofBatch0017 ProofBatch0021 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0092 ProofBatch0071 ProofBatch0079 ProofBatch0085 ProofBatch0116 ProofBatch0101 ProofBatch0103 ProofBatch0111 ProofBatch0102 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QcWJ.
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
Import extra.
Import QaDb Qbdj QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QbB Qbm Qnw QTW QayU QaGM Qd0 Qaa.
Import QEP QeV QaDb QZ.
Theorem decoder_preserves_input_spans {F}(s t:state 64 F)arr n pl hp fp sp rv:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n arr+16*n<=w2n hp ->descriptors_below_payload s arr n pl ->
evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
descriptors_below_payload t arr n pl /\exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(decoder_prior_word s t hp fp sp rv a M Ptr Ord Low Run)as(endp & _ & _ & _ & Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p & l & P & L & R);exists p,l;unfold tx_length_cell in *;
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(decoder_prior_word s t hp fp sp rv (n2w 0) M Ptr Ord ltac:(change(8<=w2n hp);lia) Run)
as(next & P & O & Fit & _);exists next;auto.
Qed.
End QcWJ.

Module QcnI.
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
Import extra.
Import QaDb Qbdj QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QbB Qbm Qnw QTW QayU QaGM Qd0 Qaa.
Import QEP QeV QaDb QZ.
Import QcWJ QJZ Qag QaO QaF.
Lemma iterator_table_data {F}(s t:state 64 F) arr n pl:memory_globals t=memory_globals s ->
iterator_table s arr n pl ->iterator_table t arr n pl.
Proof.
intros E (Rows & hp & H & (h & fp & sp & Ptr & Ord) & Pl & Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold descriptors_below_payload in *;rewrite Mem;exact Rows|exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End QcnI.

Module QcCi.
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
Import QbrO QFi Qai Qs0 Qiy QlA Qih Qal6 Qa6I Qav Qgw.
Import Qga QacO QaG Qfz QaI QcD Qba.
Import Qi6 Qdh QlX QbyA QcC Qaf Qek Qaa Qjb.
Import Qf9 Qc4 Qb1 QdM QcV QbI.
Import QTW Qpv QbBP Qdy.
Import Qbr Qay Qce Qcl QbR QiQ Qbc QaY.
Local Example loop_after_output:
(forallb(cut_entry alloc_output_mark installed_tx_loop before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output QG.entry_call=true /\
before_cut alloc_output_mark installed_tx_loop before_block_output tx_loop=false /\
forallb(excluded_entry installed_tx_loop Qce.writer_family)(functions guestAst)=true /\
excludes_site installed_tx_loop Qce.writer_family allocate_output=true /\
forallb(excluded_entry installed_tx_loop clear_family)(functions guestAst)=true /\excludes_site installed_tx_loop clear_family clear_output=true /\
installed_tx_loop output_init=false /\installed_tx_loop(Seq clear_output output_tail)=false /\installed_tx_loop tx_loop=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem loop_descriptor_arenas input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_loop head ->lower<=clock head ->
exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo /\w2n bo+88<=w2n hp /\heap_ptr_at head hp /\guest_arenas head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start head lower loop_after_output M B U P At Cut)as(bo & out & Bo & Out & H & Path).
destruct(initialized_state_record_before_output input ctxt s0 k out bo D M Out H)as(bs & Before & Stable).
destruct(block_record_at_observer _ _ start head lower loop_after_output M B U P At Cut)as(bo' & hp & E & Hp & Gap & Limit).
rewrite Bo in E;injection E as <-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(paired_source_arena installed_tx_loop start head tx_loop lower);try eassumption;try reflexivity.
Qed.
End QcCi.

Module QcCj.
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
Import QbI Qi6 Qdh QlX QbyA QcV QcC Qaf Qek Qaa Qjb.
Import QbPW QCO Qb9U Qc4 Qb1 QdM QeO Qd2.
Import QbVu QJZ QbK8.
Import Qag0.
Theorem transaction_pointer_ordered_bounds input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start payload_pointer_decl t ->system_call_input_frame start lower ->
exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\installed_input_array start arr(w2n count)pl /\has_word t(strlit "pl")pl /\
gas_cell t pl 32=Word arr /\has_word t(strlit "ntx")count /\iterator_table t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ transaction_pointer_from_history (proj1 M) Root)as(s & Visit & Path).
destruct(initialized_history_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit Calls)as(pl & bs & n & Pl & Ntx & Front & Small & Block & Floor & Count & Rows).
destruct(after_history_transaction_spans start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' & N' & C' & R & hp & Ptr & Low & High).
pose proof R as(Room & arr & cnt & A & L & Bound & Order & Size & Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 QkS.block_pointer_after_init) after_history s _ t (path_code _ _ (proj1 M) _ _ Visit) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qag0.transaction_pointer_arenas start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcCj.

Module QcCk.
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
Import extra.
Import QaDb Qbdj QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QbB Qbm Qnw QTW QayU QaGM Qd0 Qaa.
Import QEP QeV QaDb QZ.
Import QcWJ QJZ Qag QaO QaF.
Import QcnI.
Theorem iteration_rows_from_process {F}(start s t:state 64 F)arr n pl:
mapped start ->reached QG.entry_call start tx_iteration s ->evaluate(tx_iteration,s)=(None,t) ->
iterator_table s arr n pl ->
(forall en z ret,reached tx_iteration s tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return ret),z) ->
iterator_table en arr n pl ->descriptors_below_payload z arr n pl) ->descriptors_below_payload t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(source_work_total statement_steps tx_iteration s)as(k & Work).
destruct(completed_tx_iteration s t k (proj1 Ms) Run Work)as(d & dz & en & z & tx & ret & dc & pc & D & _ & _ & Dom & Code & Begin & Mid & End & Exec & _ & _ & Visit & _).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold descriptors_below_payload;rewrite Same;fold(descriptors_below_payload z arr n pl).
apply (Process en z ret Visit Exec), (iterator_table_data dz en _ _ _ Mid).
destruct(iterator_table_data s d arr n pl Begin Inp)as(Rows & h & Hp & (hp & fp & sp & Ptr & Ord) & Below & Fit).
unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(decoder_preserves_input_spans d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After & next & P & O & Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End QcCk.

Module QaDv.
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
Import extra.
Import QaDb Qbdj QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QbB Qbm Qnw QTW QayU QaGM Qd0 Qaa.
Import QJZ QaP Qag0 QbVu QcnI QaY QbK8 QbI Qav Qai Qak Qbdj.
Import SourceSemantics.
Import QcCi QcCj QcCk Qah QkS ProtectedGlobal.
Import QbPW QbF QZ QaG Qap Qf9 Qab9 Qkd QdJ.
Local Lemma timed_pointer_block input ctxt s0 k init lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->lower<=clock init ->system_call_input_frame start lower ->
exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs /\w2n arr+16*w2n count<=w2n bs /\(0<w2n count ->w2n pl+136<=w2n arr) /\digit_workspace_before start pl /\input_nibble_order start pl /\installed_input_array start arr(w2n count)pl /\has_word init(strlit "ptxs")arr /\has_word init(strlit "ntx")count /\iterator_table init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ transaction_pointer_path C Visit)as(s & At & Path).
destruct(transaction_pointer_ordered_bounds input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) At Calls)as(pl & arr & count & bs & Bs & PlFit & Size & Order & Track & Pl & Cell & Num & Table).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia).
pose proof(pointer_after_digit_workspace input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(pointer_nibble_before_payload input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p & mid & [= <-] & E1 & q & last & [= <-] & E2 & _ & <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v |- _=>
assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);
pose proof(successful_descriptor_load s _ _ _ _ Addr Cell Read)as -> end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import QbRy.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=
forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len+8<=w2n bs.
End QaDv.

Module Qdur.
Import Base Classical.
Import words alignment.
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
Import extra.
Import QaDb Qbdj QeV Qgu Qcy.
Import asm.
Import lemmas.
Import QaP QcnG QbRy QJZ QSd Q71 QcnH Qap.

Import QbzG.

Theorem process_recipient_input_range {F}(start en:state 64 F) lower (bs tx:word 64):
mapped start ->reached QG.entry_call start tx_body en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs) ->
has_word en(strlit "tx")tx ->
exists key,gas_cell en tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs) /\
forall hp,heap_ptr_at en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(reached_transaction_caller_edge start en M R)as(u & At & Edge & G & Mem & _).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))as Tu.
destruct(dispatch_decoder_recipient_span_on_path start u M At
(fun iter Site To=>proj1(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)))
as(iter & p & len & base & key & To & Site & Args & Hp & Tx & Cell & K & Low & top & fp & sp & Ptr & Ord & Fit).
pose proof(process_call_transaction u en base (proj1(path_mapped _ _ _ _ M At)) Tx Edge)as Local.
unfold has_word in Named,Local;rewrite Named in Local;injection Local as <-.
destruct(Input iter ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) Site)as(Bd & Hi).
pose proof(bounded_iteration_pointer iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold gas_cell in *;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold heap_ptr_at in H;rewrite G,(proj1 Ptr)in H;injection H as <-;exact Fit.
Qed.
End Qdur.

Module QaMa.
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
Import alignment.
Import Qn1 QmD Qdr QaN QbzG Q71 QJZ Qap.
Import Q7M QaDv Qdur QbRy QaDb QZ.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(guarded_transaction_state first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis P:saved_pair_words QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v.


Theorem guarded_environment_recipient_range en (e:state 64 F) tx ts:
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
has_word en(strlit "tx")tx ->heap_ptr_at en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->
exists key,gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->
iteration_input_bounded iter /\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->
w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd & Ceiling);split;[exact Bd|].
destruct(guarded_iteration start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_ & [_ Catalog] & _).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(process_recipient_input_range start en lower bs tx M At Cut Span Named)as(key & Cell & Range & Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QaMa.

Module QaPf.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import QaA QaMC Q8o Qf9 Qah QbI Qav QGG QEi QaEv Qap Qak QaP Qbb QaE QaBf QQ Qab Qai QJ QoC Qaa QG Qbv Qad Qao.
Open Scope N_scope.
Import QN.
Local Opaque evaluate guest_table guestAst.

Import Qnw QFw.
Theorem entry_beneficiary_geometry input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->system_environment_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru (KeepBe _ _ R) Run Cv).
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc)))) bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.
End QaPf.

Module QaP7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaFB QdH Qpw Qaw Qcm Qar Qdp QjZ Qbe QbT Qbd Qa2 QaJ Qa3 Qaz QY QU Qac QaD QN QT QJ Qaf QQ QG Qad QbG Qam.
Import QayY Qb6 Qhw QaA Qb8 Qnj Qdl Qrd QbW QeL Qfk Qhj QaR QaG Qxy Qws QbJ Qcq QaX Qbj Qae QZ.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbJ Qbd QbT Qbe Qar QaH QaR Qa2 Qa3 Qad Qef QaX Qam Qcq Qe8 Qcr Qe0 Qb2 QT QU QJ Qko QQ QY QaJ Qak Qab Qa5 Qaj Qae.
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
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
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
Import QeH.
Import Qet Qcd Qd2 QdC Qe0 QaE.
Import QzE.
Import Qas.
Import Qbd Qa2 Qar Qaz QaH Qei Qgx Qam QbG Qae.
Import alignment.
Import Qx3 Qaf3 QaDl Qcr QaH QbJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition tables_avoid_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf:=
forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from(environment_gap bs bo)item.

 
Theorem layout_add_gap {F}(s:state 64 F) bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):
ordinary_mark_layout bs pl rows count bo arr tx log buf regions s ->tables_avoid_gap s bs pl rows count bo arr tx log buf ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
ordinary_mark_layout bs pl rows count bo arr tx log buf(fun b n=>regions b n \/environment_gap bs bo b n)s.
Proof.
intros(Active & Ext & Apart) Gap Lo Room.
pose proof Active as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)
by(unfold plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.

 
End QaP7.

Module QaOi.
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
Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp Qamr Q9A Qn1 Qkt QcC QJZ Qb3 QkO QGq QbZ QMd.
Import Q2r QLg Qf9 Qah QfL Qbb Qi6 Q7M Q71.
Import QdE.
Import Q9Y.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn1 QkO Qaf3 Qm8 QJM QbZ Qme Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGq Qb3 Qac Qae QQj QhZ.
Import QFV Qc4 Qet Qb1 Qkt Qaz QeH QfS Qa5 Q0l QN QT.
Import QuE QoC Qso QMd Qi6 QcC QEK QlX Qs7 Qdz QaZ Qkv Qcz Qtg QG Qbu QaP Qau Qbx QdW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaFB QdH Qpw Qaw Qcm Qar Qdp QjZ Qbe QbT Qbd Qa2 QaJ Qa3 Qaz QY QU Qac QaD QN QT QJ Qaf QQ QG Qad QbG Qam.
Import QayY Qb6 Qhw QaA Qb8 Qnj Qdl Qrd QbW QeL Qfk Qhj QaR QaG Qxy Qws QbJ Qcq QaX Qbj Qae QZ.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbJ Qbd QbT Qbe Qar QaH QaR Qa2 Qa3 Qad Qef QaX Qam Qcq Qe8 Qcr Qe0 Qb2 QT QU QJ Qko QQ QY QaJ Qak Qab Qa5 Qaj Qae.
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
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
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
Import QeH.
Import Qet Qcd Qd2 QdC Qe0 QaE.
Import QzE.
Import Qas.
Import Qbd Qa2 Qar Qaz QaH Qei Qgx Qam QbG Qae.
Import alignment.
Import Qx3 QaDl Qcr QaH QbJ.
Import Q6m QL7 QaP7 Qaf3 Qkt Qm8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

 
Theorem fresh_tables_avoid_gap {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start QcC.fresh_tx_call pre ->
evaluate(QcC.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_environment_rows pre bs bo ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
tables_avoid_gap m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_ & Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold segment_apart;left;lia.
Qed.

 
End QaOi.

Module Qao2.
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
Import QbF QlR QdH QU Qav Qy4 Qap Qak QaP QaE QaL QQ Qx3 Q17 QakW QafO QUz QJY Q4M QLg Qxy Qai QJ Qac QamC Qaa Qam Q7n QG Qaz Qao.
Open Scope N_scope.
Import QN.
Local Opaque evaluate guest_table guestAst.

Theorem price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage (reg:word 64->N->Prop):
let small:=sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->has_word p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64) ->
query_owned reg key ->ordinary_mark_layout bs pl rows n bo arr ts log buf reg p ->
query_owned small key ->ordinary_mark_layout bs pl rows n bo arr ts log buf small p ->
withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->
w2n ts+72<=w2n storage ->storage_root_cells ts storage p ->
ordinary_mark_layout bs pl rows n bo arr ts log buf reg e /\
forall b len a,reg b len ->contained_word b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+journal_bytes<=w2n a) ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(price_check_path input ctxt s0 k out p e lower D Out Site Path Cut)
as(bound & en & z & rv & Edge & Tail & Visit & Run & Time & InFrame & OutFrame & Name & BoundName).
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Name;exact Sender).
assert(Le:ordinary_mark_layout bs pl rows n bo arr ts log buf reg en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame en));rewrite InFrame;exact L).
assert(Lse:ordinary_mark_layout bs pl rows n bo arr ts log buf small en)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf small(state_frame en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(returning_check_regions input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia) Low Buf Code Ts High Own Q Le Ce)as(Lz & Cz & CheckWords).
assert(Ee:storage_root_cells ts storage en)by(change(storage_root_cells ts storage(state_frame en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia) Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_ & _ & Ez).
assert(Lb:ordinary_mark_layout bs pl rows n bo arr ts log buf reg bound)
by(change(ordinary_mark_layout bs pl rows n bo arr ts log buf reg(state_frame bound));rewrite OutFrame;exact Lz).
assert(Eb:storage_root_cells ts storage bound)by(change(storage_root_cells ts storage(state_frame bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:has_word bound(strlit "sender")key)by(unfold has_word;rewrite BoundName;exact Sender).
destruct(second_account_regions input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)
as(q & Seen & End & Sq & Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia) Low Buf ltac:(lia) High Q Lb Cb)as(Lq & Cq & LookupWords & Saved).
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge) Seen)as Rq.
destruct(price_journal_and_key start p lower bo M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Out Site)
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)as(sk & log0 & _ & _ & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite J in J0;injection J0 as <-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->contained_word b len a ->
w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+journal_bytes<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo (proj1(Names _ _ Rq)) SB ltac:(lia) Arr Fl Ts Low Buf ltac:(lia) Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))
ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;
rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))
ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia) Order Eb))) ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd & _ & _) & EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(state_frame bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia) ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qao2.

Module QMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QaPf QaOi Qao2 QaML QEi QaMC QL7 QnZ Qa5 QaKI QJY Q6m Q7M QalW QUz Qaf3 QcC Q7L QJ Qaf QG QU QN QT QdE QQ Qab Qaa Qak Qav Qy4 QHw QaL QlR Qf9 Qaz QfB Qam Qk9 QTD Qoo QaPY Qan Qae Qad Qme Qao Qai Qap QaK Qb3 QaHo QaMa Qcd QaE QbJ.
Import QaP QJZ QaPZ Qck Qbr QbF QaV QXp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

Import QaFS QfS Qar Qx3 QbW Qm8.
Import List.

Lemma mark_block_rows {F}(s:state 64 F) bs pl rows n bo arr ts log buf reg:
ordinary_mark_layout bs pl rows n bo arr ts log buf reg s ->
represented_rows s bs (fun xs=>forall r,List.In r xs ->apart_from reg r).
Proof.
intros ((h & old & fresh & Ptr & A & Cap & Bs & Ts & B & T & Bl & Tr & ND & Gr & Bounds) & Fit & Apart) hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(bound_instance_list_unique s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _ (or_introl I))).
Qed.

Definition beneficiary_position {F}(s:state 64 F)(bs bo:word 64):=
forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->
let a:=(env+n2w 32)%w in w2n a+8<=w2n bo /\w2n(block_key_address bs)+64<=w2n a /\
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n a.
End QMb.

Module QcnJ.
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
Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QbF.
Import Q4x Qy4.
Import Q17 Qpx.

Import QakW QamC Q6m QafO.
Import Qanp Qafv Qau.
Import QamD QamE Qamd Qag6 Qalq.
Import QalW QbzG.
Import QccY QaML QaMK QaLt QaJ8 QaHo QlM QlP Qhv Qazi.
Import QfS QQQ QIV QJY.
Import QbW.
Import QXp Qamr Q9A Qn1 Qkt QJZ QGq.
Import Qi6 Q7M Q71.
Import QdE.
Import Q9Y.
Import Q4M Qf9 Qbr QaV Qky QST.
Import Q7L QahK Q2r QLg Qah QfL Qbb QHw Q57 QFU.
Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import Parameters.
Import QH3 QdH QbJ Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qagq QFU.
Import Qao Qme QbZ QcC QaA Qau Qcz Qai.
Import Q6m Qad1 Qafj QdE.
Import QalW Qame.
Import QaLu.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 
Theorem guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall decoded,has_word e(strlit "tx")decoded ->gas_cell e decoded 152=Word(n2w 0) ->gas_cell e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(_ & tx & top & FirstName & Local & _ & _ & Keep & _ & Size & _).
unfold has_word in Name,Local;rewrite Name in Local;injection Local as <-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply frame_slot_offset;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply frame_slot_offset;pose proof(w2n_lt top);lia).
unfold gas_cell in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(creation_recipient_excludes_setcode start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.

Theorem guarded_creation_count_at_message_reach input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
caller_path mark_msg msg_node a environment_allocation e ->lower<=clock a ->
(forall decoded,has_word e(strlit "tx")decoded ->gas_cell e decoded 152=Word(n2w 0)) ->
exists te,heap_ptr_at e te /\w2n sponge_frontier<=w2n te /\has_word a(strlit "te")te /\(forall mv,heap_ptr_at a mv ->w2n te+200<=w2n mv) /\gas_cell a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(guarded_environment_band_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as((tx & key & te & Tx & _ & Floor & Hp & Room & _)&decoded & top & Named & Te & Htop & _ & Words & Keys & Band).
unfold has_word in Te;rewrite Tx in Te;injection Te as <-.
assert(Different:gas_cell e tx 0<>panSem.Word(n2w 4)).
{ exact(guarded_creation_environment_tag_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:good_locals size_good start)by(change(gl_map size_good(locals s0));rewrite(declaration_preserves_locals _ _ _ D);apply gl_empty).
pose proof(proj1(reached_good_locals size_good guest_sizes_good QG.entry_call start environment_allocation e (proj1 M) eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(ordinary_environment_creation_count start e a lower tx te M B U P Ge (initialized_store_locals input ctxt s0 k D) Re Way Ta Tx Hp Floor ltac:(lia) Different).
intros u array Ou H;destruct(split_caller_path _ _ _ _ _ _ _ Way (proj1 lr_checks))as(u' & First & Rest).
pose proof(caller_path_deterministic _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(allocation_listed_rows start en e u lower tx top array M B U P Input At ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Named Htop Re Tx (proj1 Keys) Band Words Ou Tu H)
as(_ & _ & naddr & Naddr & Size & _);exists naddr;auto.
Qed.
End QcnJ.

Module QNu.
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
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF.
Import Q4x Qy4 Qcy.
Import Q17 Qpx.
Import Q4M Qf9 Qbr QaV Qay Qky QbZ Qa5.
Import Q7L QahK Q2r QLg Qah QfL Qbb QcC Qme QHw Q57 QhZ.
Import Qagq QaJu Qk9 Qcd.
Import QaJ7 Qtg QFU Qbh Qez QBu QCO Qet QcV Qb1 Qkt.
Import QM2 Qhv Qazk QaDQ QaBG.
Import QaGe Qat5 QJY QLP QaIQ.
Import Qafv.
Import QalW Qn1 Q7M Qamd QJZ QGq QkO Qb3 Qag6 Qalq.

Import QFw QaNt QaL9 QaMM QST.
Import QdE Qaye QaLv.
Import QHB.
Import QaDv QaMa.
Import QaFS Qm8 QL7 QMb.
Import Qbks.
Definition ordinary_environment_at_message {F}(start site:state 64 F)bo arr pl rows n bs c:=
warmed_catalog_range start site bo arr pl rows n bs c(block_key_address bs) /\beneficiary_position site bs bo.
End QNu.

Module QcWK.
Import QoJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QKF Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QbF.
Import Q4x Qy4.
Import Q17 Qpx.
Import Q4M Qf9 Qbr QaV Qky QST.
Import Q7L QahK Q2r QLg Qah QfL Qbb QHw Q57.
Import Qagq QaJu.
Import QaJ7 Qtg QFU QBu QCO Qet Qb1 Qkt.
Import QM2 Qhv Qazk QaDQ QaBG.
Import QaGe Qat5 QJY QaIQ.
Import Qafv.
Import QIV QAr QHB Qd4 QaE.
Import QbHY Qm8 QaFS.
Import Qbks Qk3.
Import Qaxg QIx QaQ.
Import Qx3 Qxy QnO QnU Qds Qcw Qd7 Qlp Qff Qe3 Qcb Qap Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz QZ QaD Qb6 QaG.

Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import Parameters.
Import QH3 QcC Qao QaY QbQ QaA.
Import Qme.
Import Qagq QFU.

Import QaOX Qa2a Qbf9 QapJ.
Import Qbga Qat5 QafO.
Import Qad1 Qafj.
Import QM2 QU0 Qpw Qfy QbJ Qas QdH Qap Qad QcL QG QJ Qa5 Qbh Qez Qaa Qax QaP Qai Qby QU QN QT QQ Qak Qaf Qab.
Import Qd4 QKF.
Import Qy4 Qhv Qafv Qae.
Import QoJ QfS Qcm Qaw.
Import Qk3 QY.
Import QIx.
Import QHB QAr.
Import QbRw QbRx QbW8.
Import QccV Qpb.
Import QhZ QbZ Qb2.
Import words.
Import asm.
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qez Qan.
Import QFU Qme QcC Qa5 QaL QcI Qao.

Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Import Qb3 QkO QaZ Qbq.
Import QGq Qnw QTW QSd QHZ Qaa QbB Qbm QaY Qac QaP.
Import Qai QJM Qkt Qtg QhZ Qm8 QQj QbZ.
Import QcnE QbW9 Q7K Qn1 Qad1.
Open Scope N_scope.

 
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(guarded_journal_bound_at en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End QcWK.

Module QccZ.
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
Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QbF.
Import Q4x Qy4.
Import Q17 Qpx.

Import QakW QamC Q6m QafO.
Import Qanp Qafv Qau.
Import QamD QamE Qamd Qag6 Qalq.
Import QalW QbzG.
Import QccY QaML QaMK QaLt QaJ8 QaHo QlM QlP Qhv Qazi.
Import QfS QQQ QIV QJY.
Import QbW.
Import QXp Qamr Q9A Qn1 Qkt QJZ QGq.
Import Qi6 Q7M Q71.
Import QdE.
Import Q9Y.
Import Q4M Qf9 Qbr QaV Qky QST.
Import Q7L QahK Q2r QLg Qah QfL Qbb QHw Q57 QFU.
Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import Parameters.
Import QH3 QdH QbJ Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.


Import Qao Qme QbZ QcC QaA Qau Qcz Qai.
Import Q6m Qad1 Qafj.


Import Qagq QaJu Qk9 Qcd.
Import QaJ7 Qtg QFU Qbh Qez QBu QCO Qet QcV Qb1 Qkt.
Import QM2 Qhv Qazk QaDQ QaBG.
Import QaGe Qat5 QJY QLP QaIQ.
Import Qafv.
Import QalW Qn1 Q7M Qamd QJZ QGq QkO Qb3 Qag6 Qalq.
Import QFw QaNt QaL9 QaMM QST.
Import QdE Qaye QaLv.
Import QHB.
Import QaDv QaMa.
Import QaFS Qm8 QL7 QMb.
Import Qbks.
Import QcnJ QaLu QNu Qame.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 
Theorem guarded_environment_seeds input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
forall en m e,reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
environment_receipt_gap e bs pl rows n bo arr /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(guarded_environment_layout_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & _).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)
by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(guarded_environment_recipient_range start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts
(fun iter Time0 At0=>Spans iter ltac:(lia) At0) At Earlier Name H Keep)as(key & Cell & Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(guarded_creation_count_at_message_reach input ctxt s0 k first en m e a lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QccZ.

Module QJh.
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
Theorem timed_beacon_witness_catalog input ctxt s0 k b sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(first_beacon_catalog input ctxt s0 k sys lower D Sys Cut U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & lo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b0(proj1 M)At Site)as <-.
pose proof Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _).
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
rewrite B in Base;injection Base as <-.
pose proof O as(Before & _).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs ws (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia) Before)(conj Buffer KeyReg)))).
Qed.
End QJh.

Module QQ2.
Import Qac.
Import Qbu.
Import QaL.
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
Import Parameters SourceSemantics.
Import QbI QuE QbyT QaXO Qdz Qah Qnw QoC Qb3 QaZ QG QQ QN QT QJ QaP Qai Qab Qf9 Qaa Qag Qa5.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qc4 QcV QdM QNK Qaf Qcc.
Definition history_tail_effect(p:prog 64):=before_loop_effect p &&negb(early_system p).
Fixpoint history_tail_check(p:prog 64):bool:=if block_tx_spine p then true else match p with
|Dec _ _ _ q=>history_tail_check q
|Seq a b=>(read_only no_reads a ||history_tail_effect a) && history_tail_check b
|_=>false end.
Example history_tail_checked:history_tail_check after_history=true.
Proof. vm_compute;reflexivity. Qed.
Lemma history_tail_effects {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,memory_globals a=memory_globals b ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[symmetry;exact(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem before_loop_system_returns input ctxt s0 k initial lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start (Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->off+8<=88 ->
exists b bret h hret,reached QG.entry_call start first_system_site b /\
follows_route systems_to_loop first_system_site b (Seq tx_loop tx_loop_tail)initial /\
evaluate(beacon_call,b)=(None,bret) /\reached first_system_site b history_call_site h /\
state_frame h=state_frame bret /\clock h<=clock bret /\evaluate(history_call,h)=(None,hret) /\clock initial<=clock hret /\
(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(systems_before_loop start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route (proj1 system_effects_checked) C Path)as Way.
change(caller_path block_tx_spine (Seq tx_loop tx_loop_tail)initial (Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration block_tx_spine _ initial bret (strlit "lasth") One history_hash_init (Seq choose_history_hash history_call_site) eq_refl Next)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine (Seq tx_loop tx_loop_tail)initial (Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run; eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(read_only_observation (fun x:state 64 HostMemory.HostMemory=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ (proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret) h None (eq_trans(evaluate_code_invariant _ _ _ _ Beacon) C) Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall (s t:state 64 HostMemory.HostMemory),memory_globals s=memory_globals t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(history_tail_effects _ b initial _ _ _ (fun s=>memory s addr=memory hret addr) Same _ Tail history_tail_checked (path_code _ _ C _ _ Rt) Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
+ eapply block_fresh_preserves_record;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+ exact(history_ancestor_preserves_block input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia) Name Small Step).
Qed.
End QQ2.

Module QavF.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qig Qd0 QjD Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie Qit Qkr.
Import Qjl Qjs.

Import QlS Qtt QlA Qih.
Import Qsd Qsr QgY.
Import QbM.
Import Qs0 Qsl.
Import QtG Quh QuP.



Import Qhz QoE Qfn QhX.
Import Qvx QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo.


Import QOL.


Import QFL.
Import QGe.
Import QJL.
Import Qd3.
Import QOl Qck.
Import QGE QaB QaC QaI.
Import Qty QPR QPX QEI.
Import Qgy Qpy QgT.
Import Q8P QSe.
Import QHa.
Import Qe6.
Import Qc5 QLm.
Import QmT.



Import QFI QXL QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QAb.
Import QKv QkY.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 QMV QNj.

Import Q9V Qmk Qss.
Import Q2l Q2m.
Import QG7 Q2z.
Import QJ3 QNI Qt4 Q5M Q5v.

Import QeI Qhl QpZ.
Import Q9m QJS QiN QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QET Qj7.
Import QPY QSc QSy.
Import Q87 QLd.
Import QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.
Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.
Import QP1 QabX Qwi Qsx.
Import QQc QacX.
Import QQd BBPc.
Import QNk Qacy Qro.
Import QIL QacY QacZ Qac0 QQb QuL QyC QCm QLp.
Import BBCopy QHc.
Import QgQ QdK Qqy.

Import QIS QZW QeY.
Import Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QiL.
Import QJQ Q3J Q2N QG5 Qft QPI QXb Q2n Q3K Q3L.
Import Q3X Qdb.
Import QXs Q1f QXr Qui.



Import QC8 Qg1 Qrk Qmt QjL Qu4 Qa0 QpT QF8 QDI QsI.
Import QZV Qok.
Import Qem Qc2 QAS QKb.
Import QdB Qhi QaQ.
Import Q21 QZe QRL QdO QW4 Q1U QIq Qqo QqV.
Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I Qi0 QGD Qmg.
Import QK7 Qnl.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC QxB QzM QlY QjA Qnz QsD Qnu QtP Qwf Qmy Qcu Ql7 Qci QgK.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw QlQ.

Import QbU QlG.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qas QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QFN QiL.
Import Qr1 QLS QZo QKL QKe.
Import Qel QIS.
Import Qbk.
Import Qf2 QiD.
Import QWC.
Import Qiw QBt.



Import Qi4.
Import QgT Q2j Qo3 QG1.
Import QZ5 QEI Q54 Qpy.
Import Q4S.

Import Q27.
Import QNH Q5Q Q5e Qpz.
Import SiteEm QnW Qot QiC QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qjk QkJ Qls QjR Qpn Qoy QeF QdD Qmp Qo5 Qjv QhC QoX Qoz QoQ Qkj CoreSites3 QaA Qnc Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QJQ Q6V.


Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QHP.
Import Q5T Q7Y QAl.
Import QbP Q4A Q4B QKt.
Import Q8n Q5C.
Import QbX QaV.
Import Qtw.
Import QKj.
Import QKU Qu9.

Import QdK QeT Qdg.

Import Qob.



Import Q1X QLH Qbg QIC.
Import QDH QW5 QYp Q8l Q5d Q8W.
Import Q8X.
Import Q7J Q7Z QTZ.
Import QZ6 QHJ QIp.
Import QKR Q6e.


Import Q9O.
Import QbQ QiO Qfs Qmk Qug.

Import QGK Qu4 QC8.
Import QQA Qjg.
Import Qm2.
Import Qp8 Qjw QxK.
Import Q9t.
Import Qaaa QJt QRu Qng.
Import Qdb QuH QUJ Qq2 Qn8 Qa1.
Import QUT.
Import QaY.

Import Qiy QiJ QjU QcM Qap QE6.
Import QeY Q4c QbC QdO.
Import QacQ QpQ QjL.
Import QadG Q9k Qab7 Qqy.
Import QF8 Q9G.
Import Qq0.


Import QI7 QOi Qej.
Import Qg0 QNA QAv QAM Qwm Qqj QHs QBf.
Import QsF Qsv.

Import QI6 Qy8 QLq QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX Qnz QsD Qnu QtP Qwf Qmy QdV Ql7 Qci QgK.
Import Qf8 Qvg Q2o QAd QMU QEQ Qb0 Qar Qh4.
Import Qqa Qrm.
Import QDD Qct.
Import QFM QcB QhL Qay Qit QgY QcH Qbc.
Import QAc QMC QRe Qaee.
Import QNC Qaef.
Import Qdk.
Import Qai QNw Qxx Qpk Qfb Qaa Qb4 Qqq QyL Qg1 QtJ Qrk Qmt QcU QbI QbN QjK QaZ QaP Qxm QaK QyZ.
Import Qabr Qih QR3 QSH QfE Qwy Qmz Qwb QiQ QG2 QoS Qlu.
Import QGy QkG.
Import QdN.
Import QP6 Qk1 QJj Qzo.
Import Qg8.

Import QSX Qj8.

Import QUn.
Import QSa QI0 QT4.
Import QHe QUQ QTj QbV QQh QP7.


Import QvA Qb5 QrM.
Import Qpo QsZ Qc5 QbO.
Import QB3 Qqz Qbf Qec QeQ.
Import QpO Qc0.
Import QvV.
Import QvW.
Import QzN QBl Qoc Qtz QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH.
Import Qdm QBM.
Import QDN Qvd QsO Qev Qee QaU Qag.
Import QpP QoB.
Import QaS Qco QeX Qbs Qaf QG.
Import Qak.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof Qck Qx8 QmT.
Import QoU QRQ QFs.
Import QhG Qca QbL QbS QTV.
Import QUA QLa Qkc.
Import QVj Qax.
Import QQu QU2 Qw9 QtT QRF QbE.
Import QVx QTl QQk QFD QLO Qwk QtM QFH QaG Qfu.
Import Qo6 QTm Qqb.

Import Qeg QIF QKi.
Import QmQ QgV.
Import Qr0 QMS QNb.
Import QKs QNg QKl QuQ Qv7.
Import QqU Qku QjF QrS Qfg.
Import QwF QbM.
Import Ql3 QhB Qnl.
Import QKG Qd6 QvL Qs5.
Import Q0w Qbn Qao.
Import Qc2.
Import QpT.
Import QC7 QIy Qvz Qsg QeE QdL QdT.
Import QnN QbA.
Import QgR QPd QQn Quz Qi0 QbD Qj4 QcW Qnx Qcu Qdo.
Import Q0q QNk Qav QHC.
Import QLk.
Import Qda Qdj Qat Qhx Qft QaM.
Import QgB Qcs.
Import QGc QoE Qhz.
Import QGF Qgu.


Import QH6.
Import QDu QcG QbB QaF QaO QfG.
Import QuX QJ QGX.

Import QcY.
Import QS3 QTB QhM.
Import Qad Q4t Qae Qgy Qi1 Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr Q1W QfX Qdw.
Import Qj2 Qji Q4I QjP Qa0 Q5i.
Import Q3m QFy Q39 Q2G QHO QSI QSY Q3r Qpu QqK Q4N Qrc Qba QD7 QcS QQ Qdt Q4s Q0Z QEX QBD QrC QGj Qac Q49 QIk QkD QpA Q4O.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QCa Qsz QCP.
Import SourceAllocation.
Import Q22.
Import Q23.
Import QU1 QPB QYQ.
Import Qg2.



Import QHs.
Import Qlj Qir.

Import QmQ.
Import Q9v QKl QuQ.
Import QKs Qiw Qwm Q00 QAM Qg0 QiD Qmu.
Import QeB Qim.


Import QLj.
Import Qdi.
Import QJS.

Import Q6w.
Import QiT.
Import Qadf Q9y Qw3 QbP Qhv Q5b QabI Q3f Qf3 QjT QAb Qjg.
Import QBY QPv.
Import Q6S QpZ.
Import Qae0 Qag2.

Import Qel QaaZ Qrr QWE.


Import Qy2 QmA QiG Qky QEH Qea QhC Qpz Qic.
Import QFg.
Import QabJ.


Import Qag3 Qh0 Qaf5.

Import QHy.
Import QaMA.
Import Q5z Qql QX8.

Import Qafo.
Import QLe QJ3.
Import Qya.
Import QAS Qc7.
Import QaNp.
Import QoT QazY QIL QLk.
Import QyS.
Import QeK.
Import QdR Q7w QaeM Qaha.

Import QBf Qhz QgS QAv QaI.
Import Qeg Q7f.
Import Qmd Qt8.
Import QQI QAl Q60 Qca QhD.
Import Qady Q7V.
Import Qt3 QgV.
Import QjJ Qaea QeP.
Import Q5P Qae1 Qi7.
Import Q9P.
Import Qp7 QadV.
Import Qadb.
Import Qwk Qw9 Qqo.

Import QGm QPd Qxm.

Import QFA QuN Qd6 QjU Qiy QiJ QFM Qco.
Import Qahk.
Import Qag1 QGI Qhb.

Import QsT.
Import Qqw Qjo Qg8 Qkq QrS QaG Qa6 QbL QwF Qii QdT.

Import QfC QPk Qr7 Qdj QkI QaT.

Import QI8.
Import QqR.

Import Qr2 QmZ QrH QyZ QEM MessageFields.


Import Q1J QGU QpK QnL Qo6 QTo Qo9.
Import QacV Qpm Qev QZr Qqa.
Import Qur Qlm Qk1.
Import QaK.

Import QsS QMx Qsz QtT QMl QHO.
Import Qqt Qaca QIA QCW QSU QzT QdN Qej.
Import QHS Qacv Q9w QxP Qee Qfd Qjy QfH.
Import Q2M QCV Qr0 Qnx.
Import QqU QnN QbE.

Import QGh.
Import QK3 Qij.
Import Qte Qip Qq8 Qqb QiZ QIg.
Import QcW.
Import Qafh Qahm.
Import QCk QEy QqP QqV.




Import QXH Qjw Qm2 Qp8 Q2w Q5Z QkK Qjn.
Import Q7E Qtl Q9a Qo3 Qa0.
Import Qnl Qb4.
Import Qhl QGx.
Import Qacb QMK QcZ Quc.

Import QamU Q28 QmR.
Import QmY Qbt Qs5.
Import QdL.
Import QUo QcY Qfs QpV Qc6 QDD QMP.
Import QkG QQn QED Qdo Ql3.
Import QwH Qi0 QxJ QiN QiE.
Import QlI QE1 QLn.
Import Quz Q4h QhB QacW.
Import QIJ QGa QrG QbM.
Import Q5q QVE QsJ QaQ QqI QEm.
Import QWR QMf.
Import Q9S QLv.
Import QzB QMh Qxv Qdy.
Import QBT QCm QyC.
Import Qrp Qro.
Import Qyx.
Import QLp.
Import QIW.
Import QamT QJe QQb.
Import Q5c QVk QUf Q0O Qa9.
Import QDk.

Import Qg1.
Import Qc5 QGK Qmk QiO QjL QaB.

Import Qa4.
Import Qbo Qne QbH Qj4.
Import Q2F QmT Qbf QbO QaU.
Import Q93 QE9.

Import QbC.
Import Qyn.
Import QaeC.
Import QaeD.
Import QaeR QOq.
Import Qjp Qafm.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qfg QbA Qaq.
Import QEQ QhG.
Import QUX Qug QqX Qnu QwC.
Import QEv.
Import Qnz.
Import QMv Qcn QpP.
Import QaW QIP QTA QvW Q7R QZQ QvV Qdm QvA.


Import QabK QqJ QVF Qcs QbS Qbg.
Import Q51.
Import QgK Qcu.
Import QrD Qak4 QaaR Qaeq Qaaf QaF QaO QgT QgF QdG QrL QJA.
Import QmM Qbs.

Import QPT QIK.
Import Q82.

Import QaoX Qpf Qna QXf QVG.
Import QagK QS0 QZz.
Import QaoH Qnp Q18 Q98 QOW.
Import Q3Y.
Import Qvm Q2q.
Import Qdp Qeb.
Import Qe7 Qfq Qgh QhF Qt2.
Import QcS Qe8 QaC QmU QmF QcE QeN.
Import Qbx QeZ Qp5 Qi2.
Import QjZ Qei QbG Qqk.
Import Qfe Qhk Qs2 QcU.
Import Qe4.
Import Qba QOO QEk Qbp QcP QqB Qcv Qbn Qfx.
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT.
Import Qvy.
Import Qct QsG Q1Q.
Import Qg6 QI9 QgW Qcf.
Import Qup.

Import Qph Qb0.
Import QQC QWO.
Import Qsi.
Import Qh3 QbK Qko Qj3 QIG Qs3 Qd1.
Import Qgo.
Import QDC.
Import QapY.
Import Qas.
Import Qaw Qbi.
Import QcB QcX Qaqf Qe9 QFE Qhr Qfk Qil Qe3 Qff.

Import QJa Qb6 Qia Qcb QcM QhY QkS Qhe.
Import QNZ.
Import Qb8.
Import Qbd.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import Qaz QeH.
Import Qet Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzE QbT Qbe.
Import Qxc Qbl Qa2 QbJ.
Import Qcm.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Ast HostMemory.
Import QanU QIo Qeu Qhr.
Import Qxn Qb5 Qre Qxd.
Import Qwo QIT QI9 Qd1 Qbl Qca.
Import QakH QbK QLC Qef.
Import QlK Qak7.
Import Qh3 QzF Qs3 Qah7 Qog QacP.
Import Qph.




Import Qp6.
Import QjZ.
Import Qey Qgx.
Import QbT Qbd QeL Qdp.
Import QbJ Qfk.
Import Qhj.
Import QgW Qbe.

Import Qaml.
Import Qao7.

Import Qko.
Import QGl.
Import Qil QcX Qb6 Qia.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 Qul Qa7 Qr4 QvU Qcd QsV QfB.

Import QI1 QUO QTb.
Import QNB Qf8 Qc6 QVp QWa QqE QOF QTF QVq Qqf.
Import Qaz QPa.
Import QGg.

Import QLE.
Import QWP QVr QW2.
Import QXd QXF QPb.
Import Qja Q48 Q6g.
Import Qvj.
Import Qjd QIq Qqo Qa2 Qaw QaR Qlr Qar QaX Qht.
Import Qajz Qak9 Qaik QakI Qb0.
Import QLu Qakg QQC Qaaw Q8g QaoD QqI Qapq QapL.
Import QIG.

Import Qcc QaM QaG QfZ QeZ Qdg QcD.
Import Qbs Qch Qjc Qbz Qf1 Qai QbN.
Import Qgd QfE QbY.
Import QjC Qj9 Qka QhF QcO Qcf QcE QcS.
Import QjE Qg4 Qib.
Import QcF Qfq.
Import Qg3 Qe7 QeN.
Import Qkb.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei Qe4.
Import QcQ Qdt QbG.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qll QmO QkP Qj1.
Import Qrb Qbx QjB Qqh Qi8.
Import Qbw QaD.
Import QaJ.
Import Qdl Qt7 QiS.
Import Qpq Qb8 Qww Qg2.
Import Qa3 Qod.
Import QwK QwL.
Import QwQ Qbu Qb7 Qwq Qem.
Import Qwl Qdc Qbb QcI.
Import QdZ QamN.
Import Qapo Qns Qnq QmV.
Import Qrv.
Import QrZ QhY Qcb QapX Qhe.


Import QJa QFE.
Import QapZ Qapr QNi Qye QSA QJn Qtp QH1 Qbi QKZ QML.

Import QES Qyy Qe3 Qff Q4b QhD Qe2 Qam.
Import QFu QaH Qgo Qzg Qsi Qg6.
Import QDC QhW QakJ Qanh.
Import Qaj1 Qajg Qacu Qj3.
Import QPl.
Import Qba Quy Qpi Qes.
Import Qq5 Qw0 Qcy QbQ QaA.
Import QAn QU9 QTX Qek.
Import Qqg.
Import QG Qarb.
Import QaL Qac.
Import Qamz Qap2 QIu Qfx Qmw QGw QcZ.

Import QaW Qd3 QaS Qag QaF QaO.
Import QbV Qsh Qard QdS Q8Q.
Import Qe9 QgY Qoi Qbh.
Import QbH.
Import QcB.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qad Qrs QGp QhO Qgg QuT Qn2.
Import QmK Qap Qie QcH.
Import QBm Qao QaN QbU Qjr Qcl.
Import QgU QdF.
Import Qfh Qc9 Qly.
Import Qce QcK QhL Qfo.
Import QJS QHS QiN QWE.
Import QpZ Qhl Ql3 Qw9 QaQ Qbk.
Import Qae QbP Qhv QIK.
Import QdR Qyx.
Import QPv Qic QEH Qrp Qaa Qjg.

Import Qah Q2M QCV QapI QB6 Quq Qfs.
Import Q3Y Q2q Qnp.
Import Qy2 Qij Qq8 QqJ.
Import QgC QahY Qcg QKO.

Import Qrm QahB.
Import QrQ Q0N Qav Qak QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import QFz Qea Qel Qais.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import Qagm Qpz QKV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.




Import QMf.

Import QabH.
Import Qacw QacU Qic QJp Qaby.
Import Qadw Qro.
Import QadN Qadx.
Import Q6R Qakq.
Import Qj7 Qir Qhp QiR.
Import QhC.
Import Qabg Qafg Q7D QyS Qya Qna.
Import Qaf4 Qjv QhH Qe5 Qaiq Qajh Qt4 QOq QEx QV9 QYy QIc QkY.
Import QdR.
Import QBT Qan4 Qair QMg.
Import QEH QPv QAb Qjg Qai5.

Import Qi9.
Import Qni.
Import Qaip QzB QWR.
Import Qrp.
Import Qamb Qm9 QaoS QaoT QaoU QLp.

Import QwH QeI.


Import QadM QQk QtM.
Import Qhn.
Import QaoG QU1 QsS Qlr.
Import Qhz.
Import Qor QFP.
Import QI5.
Import Q9R Qi4 Qadv QTm.

Import Qfw Qhq.



Import QanV QJE QtT QMx.
Import QlY.
Import Qw9 Qwk.

Import QqI.


Import QnL Qqa.
Import Q97 QsT Qrw.
Import QpZ.
Import Qaj2 Qam7.
Import QYQ.
Import QHj.
Import Qgy Qm4.
Import QfZ Qfj Qkl Qha.
Import Qji Qj2 Qi1.

Import QjP Qpu.
Import Qdw.
Import QqK.
Import QlB Qsy.

Import QGo.
Import QCe QpA.

Import QsL Qagb.
Import Qdt QSY QHO.
Import QTu QSI QaiE.
Import Q3M Qsz.
Import QJo QIQ QJv QJB Qtm QFe.
Import QoY QHr.
Import QfX QJk Qrc.
Import QJG QJy.
Import QKc QiX QB4 QJ6.
Import QHu QBq QCz QiU QKE QKh QJ7 Qn0 QJP Qsk QuZ QAA Qh7.
Import QMH QMI QKT.
Import QM0.
Import QNe QM5.

Import QNV QM1 QNO.
Import Q4u QOr.
Import QQV.
Import Q7e.
Import Q7y Q6N.
Import Qg2 QdS.
Import Q3Y Q2q.
Import QanR Qaoh QanS QalQ.
Import QX8 Qan3.
Import QqU QhB QnN.
Import Qarm Qaqi Q0N Qno Qapn.

Import Q5q Qaqy.
Import QlI Qqt Q3W QMN QE9.
Import QsJ QcW QEm.
Import QpC QrQ QcJ Qkd.
Import QG7 Qw3 QNI QdV Qlj Qaqh Qii Qpz.
Import Qaln.
Import QIJ QHS Ql3 QGh QzT QiZ.
Import QLj QQm QarK.
Import Qamp.
Import QMB.




Import QUl Qaqc Qdy.

Import QFD QLO Qo9 QpK Qarf.

Import Qarp QZr Qip Qo6 Q1J QIg Qqb.
Import Qpm QK3.
Import Qq8 QiN Qdo.
Import Qpk Qqi QxJ.
Import QMK Qhl Quc.
Import QSQ.
Import Qfp QeA QfV QfN.





Import QdP QdA.

Import QfY QeW Qf0 QfK.
Import Qgc Qge Qf7 Qgf Qgn Qgl.
Import Qgm Qfr Qek.
Import Qga Qfz QbF QgG.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr.
Import Qet Qd2 QdC.
Import Qe0.
Import Qfk Qhj.
Import Qx6 Qou Qhw.

Import QWa QOF.
Import QVq QPa QPb Qzg.
Import QML QKZ QWP QVr QW2 QXd QXF.
Import Qqj QuC Qkf.
Import Qhf Qo3 Qrr Qfn.
Import QrD Qlm Qr2 QuK Qk1 QlU.
Import Qti Qu7 Qvv QvI.
Import Qu8 Qtn Qt1 Qw6 Qwd Qvr.
Import Qv6 Qv1 Qyo.
Import Qt3 Qy5 Qzy QmQ Qzq.
Import Qur Qzr.

Import QYw Qak8.
Import Qamm QalB QNG Qal8 QaeG.


Import QadX Q2i.


Import Q7g Q4U.
Import Q9u.


Import QRU.
Import Q20.
Import Q7h Qacq.
Import Qadr.
Import Qan1.
Import Qke QanT QamP.

Import Qaps QTP.

Import QPl.

Import Qok QaqA.
Import QaqC.
Import Q28 Qaqj.
Import QaqT QaqU.
Import Qarq Qarr QaqB Qp7.
Import QarM QarN.
Import Qars QahC Qan5.
Import QarO.
Import Q65 QjF.
Import QkG QarP.
Import Qaqk QB7.

Import Qast.
Import Qas1 Qmk QdL QiO.
Import Qas2.

Import QEz Qank Qanl.

Import QOL.

Import QDC Qgo.
Import Qai6 QH1 QsX.
Import QhS QBY.

Import QNX Qar4.

Import QapH.
Import Qalb Qmd Qanj QqJ Qnp.
Import QDQ QDo.
Import QarL QI3 QJX QjJ Qar2 Qmt Qrk.
Import QpV.
Import Qij QGJ.
Import QJn.
Import QI9.

Import QaqN QOE.
Import Q1H Qaqv Qal7.
Import Q3q.
Import QLE QLu.
Import Qja Q15 Qam4 Qsi QhW Qar1.
Import Qamn.
Import Qpy.
Import QIG Qaoi.
Import QKO QiE QgK Qct Qi0 Qnl.


Import QkD Quo Qh4.
Import QLC Qwo QIT.
Import QazS.
Import QaHT Qwp QoH Q4Y.
Import Qw7 Qv2 QzJ Qate.
Import QzY QaBc QayZ Qawj.




Import QRQ QaNb.
Import QeM.
Import QfE.
Import Qvm QaqV QDj Qalc Qk6 QB1 Qky.
Import Ql4 QaSx QnS.
Import QiC.

Import Qsd Qsl QaWg QaRA QaWh QaXC Qru QaWi QaM8.
Import QbV QiT Qsp Qmh.
Import Qlk Qp1 Qm1 Q2v.
Import Qiy.

Import QaSI.
Import Qyn.

Import QasV.
Import Qxn.
Import ReachReturning QWN.


Import QOV.
Import QaoI QxD Qqc.
Import Q8y.
Import Qf2.
Import Q2Z QIS Qel.

Import Qjn.
Import QiG Qqe QIF Qagd.

Import QYl.
Import QgZ QqX.
Import QrM.
Import ReachKey QGY QJl QEC Qxd Qb5.
Import QmK Qp2 QnQ Qq4 QeU.
Import QhL QgY.
Import QrF Qy9 Qnt.
Import Qu5 Q8u.
Import Qsh Qab6 Qal5 QAh.

Import Qa1w.
Import Qg0 QsD.
Import Qq2 QeB.
Import Qa1v Qez Qjp.
Import QRR.
Import QmY QmM.


Import QqM QdG.
Import Qave QVo Qty QwA.


Import Qvj Q1w.
Import Q4V QOj Qu9.


Import Qaxc Qaf8 QakQ QaJW QmR Qtl Qre.
Import Qb4 QbB Qvl QXE Qea Qq0.

Import Qa27 Qbfz QbfA QbdG Qg1 QtJ Qc2.

Import QVE Qwu.
Import QbjM Qts Qaso QSZ.



Import QWg QaKE QaJX QSV BBCall QaDV QaO5 QaoZ QbhE Qade QabG Qabx Q89 Q5a Qabf Qa4o Qwb.


























Import Qa83.




Import Qeo QcL Qc8 QbY.
Import Qbr Qfa QeG Qa1.
Import Qew Qfc QdX.
Import QcH QdF Qdl QcF Qcr.
Import QdZ.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm.
Import QdW QfR Qfo QfO QfD Qfh.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qdz.
Import Qgs Qb3.
Import QeH.



Import QY3 QYK.


Import Qaak.




Import QgT QmZ.

Import Q7A Q4w Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ.
Import QadJ.
Import QhE Q8z.
Import Qdn Qdb Qjy.





Import QZx QqO QLt.
Import Q86 Qr6 Qbz Qd9.

Import QtC QrP.






Import Q4K Qhe Qnq.
Import QNP QajU QuJ QapF.

Import Qg6 Qa39 QTF.



Import QvF.
Import Qat3.
Import Qbhj Qbfj QqE Qa6J.
Import Qbhk Qbhl Qbhm Qbhn.
Import QaVo QaCG.
Import QaVp QaSJ.
Import QaRF.
Import QxU.
Import Q1z.


Import Qil Qe9 Qcx Qe3 Qff Qcb Qia.

Import Qe7 Qfq Qgh QhF Qt2.
Import QcS QmF QeN.
Import QeZ Qp5.
Import Qqk.
Import Qs2.
Import QEk.
Import QVT.

Import Qyy.
Import QGl.
Import Q4b.

Import QUO QTb.
Import Q8f.

Import QgW QjZ.

Import QES Qa7 QGg QfB.
Import Qara QWB Qaqd QaxP QQ6.
Import QjK QSp Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qib QS4.
Import QhT QqL Qkk QuB QeT.
Import QT5 QoP.
Import Qp9.
Import QTY QV8 Qlu Qbf.
Import QW1.
Import QNo QJ2.
Import QNU.
Import QN6 QSW Qer.

Import QaT.
Import Qfx.
Import QOy.
Import QlC QcP.
Import Q4J QhI.
Import Qeb QmU Qi2.
Import Q3p.
Import QaMw.
Import Qa5w.
Import Qpo QsZ Qc5 QaU Qec QbO QaF.
Import QB3 QiW.
Import QcY QpO.
Import QbM QzN QBl Qoc Qtz.
Import QBe QAE QhV.
Import Qfd QfH Qku.
Import QBM.
Import QDN QsO.
Import Qof.

Import QeS QrK Qx8 QmT.
Import QEs.
Import QFs.




Import Qly.




Import Qpg.

Import QF4 QGk.






Import Qazw.



Import QcE.
Import Qgg QgU Qcg QaN.
Import Q55.
Import Qbfv.
Import QYv Qxk QER Q2K.
Import Qqf.



Import Qa4d QM6 Qaxs Qahi QI1 QVp QNB Qa6L QaNX QaTF Qa1C QaTE QaE2 Qbdt QadK Q06 Q9M Qaav Q7z Q6f.
Import Q5m.
Import QaWX Qbf3.



Import QoS Qdk.






















Import Q56 Q1C.



Import QbI.

Import Qdh.



Import Qb1.

Import Qcd.



Import QHn Ql6 QmV QmX QC0 Qbx.
Import QqB Qr4.
Import Qfy QsV.
Import QGs QJV QKY Qvy.
Import Q2h.
Import Q0A.


Import Qxc.




Import Q7x.

Import Qoj.
Import QWD.

Import QcC.

Import QvU.
Import QzE.





Import Qi6.


Import QFj Qho.
Import QFO QK0.


Import Qbb.

Import Qdc.
Import Qc4 QcV QdM.
Import Qhk.

Import Qahj Qay0.


Import QbX QeX.
Import Qck.
Import QgH QaV Qcy.
Import Qcv Qcp.
Import QkN.
Import QbR Qjl.
Import Qjs QcB.
Import Qaax QaJj QaP6.

Import Qarv Qs8.
Import Qi7 QeQ.
Import Q7j QmE QFk.
Import Qrj QHB Qcm.
Import QKF QacS QRK.


Import Qbav.

Import QaZo.
Import Qa1W Qjz Qbd6 Qag4 Qa4t QYB.
Import QrJ Qa65 Qa5P.
Import Q8x.
Import Q1o Qhu Qft.

Import Qxr Qks.
Import QAQ.


Import QaUJ.
Import Qbf4.
Import QYk Qfg.
Import QahZ QaMx Qej.
Import QRW QaTL QPM QaQN QhK QSz QCH Q6K QazR.
Import QOB Q1y Q3l Q8e QaC.
Import QhG Qh8.
Import QnT Q4H.
Import QPi.

Import QIz Qbv Qqv QsR QbS QhN.
Import QaaW.
Import QhP QavT.
Import Qayd QMp.
Import QPj QaFs Q4T Qanf QagD.
Import Q3S Qj8 QaHK.
Import QabQ.
Import Q9F QcX.
Import Qa8b QH7.
Import QRH Qv5 QKw QasT Qam3 Qb7.
Import Qul Qu0.
Import QRT Qyr QgN.
Import Qqw QdT Qjo Qkq.
Import Qnx.
Import QqV Qabu QN5 QOd Qd6 QnX QiJ.
Import QuN QFA QAJ QEA QGS QGm QaO.

Import Qf8 Qa4i Q8i QaUt Qzx Qcu QWK QdN Q6P QadI.
Import Qeg.
Import Qg8 Qkc.
Import Qhb QR0.
Import Qev Qe6 QpP Qdm.
Import QatI QN3 QOz Qee.
Import Qa0f.
Import QboD QaWm Qbmb QqP.
Import QaY5 Qbrt Qqr Qvd.
Import QbaP QrT QgV QmG.
Import Qbo Quk.



Import QZp Qrl QkX Qs6 QmH QGR Qcn QbH QCb QJr Qpj Qca QbA Qav Qqo QuV QdB Qhi QBp Q8E QgL QfS Qeq Qc7 QiI Qbk QPJ QAi QgC Qajx QfC Qco Qd3 QaS QeC Qak Qai QdE.
Import Q6j QakP.
Import Qxw.
Import QajH Qaks Q1T QdJ Qik Qb6 QwU Qaz QJN QapM Qalk QJI QyX QhD Qnh QtR QBN QBO.
Import Q58 QOI Qapt QaaA Qapb Qapc Qam9 Qaer QG6 QEu Qaf6 Qakt Qaj4 QD4 Qo8 Qaet.

Import QQ1 Qbt QeY.
Import QG9 Qjx Qcc QdO.


Import QuM QbT Qbd QaR Qb8 QaJ Qa3 Qrd QbJ Qnj.
Import QgA Qd7 QiM.

Import Qa0A Qa0B QajY QRm QP0 Qfl.
Import Q6u QaJR QiS.
Import Qa8H Qagi.
Import QahI Qp8 Qjw Qh0.
Import Qn4.
Import QLw QaiP Qm2.
Import Qaa1.
Import Qbs Qbp.
Import QbrY.
Import QYa QaY.
Import QFh QaDU QcZ Qaam.

Import QcU QaZ.
Import QbD Qa6 Qfe Qax QgO Qlq Qm3 Qnb.
Import Qk7 QcI Qgb Qem.
Import Qpd QcM Qx9.
Import QyG Qm7 QbL.
Import Qan Qaj QeK QbC Qcz.
Import Qe8 QrY QOO QFp Qdp Qbm QbN QaNd QSR ProtectedGlobal QaW.
Import Qbc Qbn Qbh Qc0 QtL Qe2 QGr Q3o Qu1 Qrv Q2e QKS QaM Qbq QaI QoU QzI QaK.
Import QuD QbV1 QaZF QyH Qqd QzO QiQ Qh1 Qk3.
Import QHG.
Import Qvn.
Import Qaed QabL Q8D QQw QaaB QxR.
Import QXI QaeN Qbg.
Import Qvk Qa9.
Import Q8k QaR0 Qaec Qa8 QUB QUS Qas.
Import QbpL QaR1 QadO QDZ.
Import QtS Qcq Qxj Qa4 QpB QNN.
Import Qag QGv QjT QaA Qf3 QtD.
Import Qh3.
Import QafJ.
Import QGO QvM.
Import Qr1 Q7B QG5 Qri Qtd QnM QiL QaE.
Import Qbe.
Import Qht Qc6 QbE Qaq.
Import Qbj QbP Qci Qdj QlR QtY QbZ Qba Qb9 Qay Qaay Q9Q Q61 QZ9 QP8 Qap QZ Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR2 Qa2 Qdx QaB Qrs Qme Qa0 QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn2 Qagj QAr QhX Q6h.
Import Qhv Qau Qg5 Qcf Qafq Qpb.
Import Q0n Q88 QMz QagL Qdi Qd1.
Import QxX Qup Qby.
Import QYM QqG QaQ Qaw QuW QQE Qbl QBB QdH.

Import QOs QdI QYP Qn9.
Import Qdu QX3 QF9 Qep Q8B Qadg QgX.
Import Qafx QafK QafL.
Import QacR QeL QhU Qdf QiP Qcw QnA QNR QfF Qk8 Qva Qxz Qah Qaf Qab.
Import QQl QNs.
Import Q0K Qtk.
Import QaeK.
Import Qar QaH Qjd QaX Qad8 Qgx QbW Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import QxA QlK Qko QAy QzL QCZ Qei QcO Qef Qj3.
Import QabU.
Import Qabw.

Import Qve QUx QbG QcQ.
Import QH0 QkL.
Import QafM Qad0 Qb0 Qjq Qlw.
Import Qaf7 Qacx.
Import QBK Qhy Qio.
Import QTw Q5A QQG QbK.
Import Qkw QXt.
Import pan_commonProps.
Import Qaz QbZ Qb2 QdY.
Import QbJ Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd2.
Import QrN.
Import Qh4 Quo QiX QEU.
Import QhU QaE Qfw QjX.
Import Qio.
Import QuW QF9.
Import Qjd.




Import QkL.
Import QacT Q0B Q4L Quj Qdt Qwh.
Import QV2 Qn9 QdH QiP Qdu Qbd QxR.
Import Qdl.


Import Q8D Qag5 QadO QUS QabL Q5r QFh Qqk QmU Qi2 QkT Qagk Qg4 QQV.
Import QNh.
Import QbK QJO.


Import Qef Qcm.
Import Q0n Qhy.

Import QTw Q4z QabW QiI.
Import Qf8.
Import Q59.
Import Qaur.
Import QavD Qadh QaDU Qaam.
Import Qasv QbHR Qay6 QB0 QPo QaR1.

Import QbzE QSC Qbic.


Import Qc6 QbE.
Import QZp QG9 Qkw QdI QgL Qfl Qe2 QtR QKS Qako QdO QeM Q5l Qby QgC QBN QBO.
Import Qo8 QasI.
Import QasY Q6j QaqS.
Import Qhu Qbl.
Import Qgb.
Import QaL Qaa0.
Import QkO ProtectedGlobal Qbh Qbu QsH Qjn.
Import QaW Qaux.
Import QyX.
Import Qor QDe Qa8 QlC QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj.
Import Qqs Qbx.
Import Qgd Qfj.
Import QLf QcL.
Import QKJ QMk.

Import Q4X QqN.
Import QNJ.
Import QtW QJb QIU.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8.
Import Qabc QTG.

Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qafr QaeU Qaes Qafs.
Import QafG QafZ Qaf0 Qaf1 Qtk Qd4.
Import Qaft Qads Qafc Qqa QabT.
Import QiB Qapp.
Import Qaqw Qaqg QcP.
Import Qrf Qcw QfF Qtc.
Import Qalo QBK Qep QaaY.
Import Qdf QaaB QbW.
Import QanK Qabh Qds.
Import Qaw Qa3 Qb8 Qa2 QaH Qbe QaR.
Import Qdi Qbi QaQ.
Import QMz QHL Qni Qpb QHH.
Import QdA QjZ Qe4 Qjq.
Import QcN.
Import QU8 QWn QAn QbG Qey.
Import QVB.
Import QRS QWA.
Import Q2Y Qi8.
Import QcS Qcf Qei QcE QaD.

Import Qgx.
Import Qi9 QaJ Qb9.

Import QY4 QanW QDZ.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qlr QP8 Qav.
Import Qagn QanI QtS QYa.
Import Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.
Import QaoV QamA Qaec QXI QaeN Qcc Qjx Qac Qbg.
Import Qanm QmH Qnh Qvn Qah Qcn QcO Qb5 QPi.
Import QanJ QxX Qb0 QGv Qcq.
Import QYo QalU Q8V QalG QahJ.
Import Qaxz Qawr QawO QawP Qgg.
Import Qaeu.
Import Qau QcX Qes QbP Qa1 Qbq Qatw.
Import QadW QaZ Qaoj.
Import Qark QKz Qx7 Qbm QbX QaV Qtu Qcp.
Import Qyg Qauk Qaqx.
Import QauE Qyk.
Import QavB QavZ Qjv.
Import Qav0 Qawl.
Import Qawk QavA.
Import QaxA QaxB QawM QyR Qyw Qaw7 QcT QhN Qdg QavY Qvb Qr9 QjT Qpz Qjw Qp8.
Import QFM QN QT QJ Qaf Qan Qaa Qae QbH Qab QpS Q7F Q8u Qa9 Qpl Qao Qaro QPN Qass Qad QZ Qdb QU QY.
Import QxB QzM Qf3 QdR Qj6 Quv QQ QlQ Qaq Qyd QaeY Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q16 Qay Qbc QQw.
Import Qit QmK QG QcH Qap Qak Qie QbU Qjr QgU.
Import QeY Qmg Qvk Qag Qa4 QbC Q5R QavC QatR Qam8 QtB Qbo.
Import Qann Qaxa Qawp Qawq.

Import Qayg Qr9 QaxW Qawo Qawn QGn Qavd Qaw9 Qavc Qaxx Qat7 Qarn.
Import QGv Qf3 Qb0 QNN.
Import Qko Qg2 QtD Qjd Qef.
Import Qakp Qbe QaD Qai3 QpB.
Import Qbc Qmg.

Import QbF Qbb Qbv Qch.
Import Qaeu Q99 QLw QDZ Q4z QatS QtS Q8V Qn4 Q6k QfB QaE QfL Qav Qaz Qcd Qce Qa7 Qas.
Import Qaxb.
Import QsP QhN QdZ QdU Qbm.
Import QaU.
Import Qls Q16 Qcj QdR Qa9 Qdv.
Import QFh Qub Qaql Qvk.
Import Q8j QaB QOc Qmf Qn8.
Import QbN QYa QaqD QbX QaV QB0 Qath.
Import QjT.
Import Qaur Qar5 QxX QNh QJO.
Import QaH Qaw QaR QaJ QbT Qbd Qbl.
Import QaoW Qc1 QcN Qdc QcT Qbr Qzu.
Import Qaa2 Qaku Q5R QYo QJ4 Qdb QHH Qc6 QbE Qhy.
Import Qxj Qbw Qar Qcq QaX QcO.
Import QeL.
Import QY4 Qbi.
Import Qo8 Qhv Qby QP8 QcP QaL.
Import QsH QcR Qg7 QfG.
Import Qgb.
Import QaM QaTJ Qjn.
Import QaA QbP QhX QbG.
Import QaCk Qaa0 QQw.
Import Q59 Qacx.
Import QavD QaVL.
Import QaWY Q5r QHL.
Import QagD Qcr Qqk Qal5 Qa5 Qbs Qab6 QpH QaoQ QhD Qaou.
Import QaoB QazQ QaxQ Qaer QayG.
Import Qez Qmw Qbx Qfx.
Import QyX Qax Q9F QabQ Q4T Qjw Qp8 Qm2 Qat QQ QeY QaQ QgL Qfl Qam Qkw QdI Qep Qbj Qa2 QZ QbH Qab Qak QG6.
Import Qnh Q4d Qbp Qac QG9 Qbg Qabv Qq5 Q5l Qao.
Import Qb6 QbC Qe8 QrY.
Import Q7k.
Import QoU Qof QeS QrK Qbt Qa4 QJ Qaf Qan Qah Qcn QaG Qev QeK.
Import QN QU QgP.
Import Qag Qcc QT.
Import ProtectedGlobal.
Import Qa0 QcY Qaq QaT QaI QY.
Import Qao1 QJN Q1K QeM QaW.
Import Qcx Qsw QbR Qjr QgU Qgg Qcl QaN QcK.
Import QaP QG Qq4 QhL QgY QcX QcB Qay QdO QaY Qaa Qae Qad.
Import Qay6 QPo.
Import HostMemory.
Import QaFK QaII QaIH QbM QdL Qtw QmA QeK Qnc.
Import QaIJ QbC QdN QKy.
Import QnC.
Import QBk Qa0 QaM QaC QgZ QfG QaB QbQ QaT Qdj Qcs QaA.
Import QaK7 QyT Qg7 Qyi.
Import QaLQ QlC Qly Qci.
Import QJj Qawe QazK QaW QGE Qaj QaI.

Import QaPF.
Import Qoy Qvb Qyz Qux QGn QgO QcP.


Import QafI QJx Qes QcX QbP Qj7 Qoh Qy7 QdR QaGi.


Import Qf3.

Import QbV QkZ Qg0.
Import QdV QgK QPv QHy QyS Qyx QiE Qdo Qic Qct QEH Qea Qrp QBY QAb Qjg.
Import Qg6 Q48.
Import Qsi.
Import Q2w.
Import QpC.

Import QadL QgX.
Import Q5A.
Import Qadh QBK.

Import QL6 QarQ QgL Qfl Qep.
Import Qat9 QaqY Qan7 Qko Q4z QkL QH0 QiM Qhy QJO.
Import QtS QDZ Qhv.
Import QaQ.
Import QB4 Qef Qn0.
Import Qat2 Qabs QAA QaH Qlw Qb0 Qvj Qjd QOD Q1a.
Import Qauw Quo Qh4 Qbi.
Import Qai7 Qd1 Qc6 QbE Qpb QQm Qhu Qaq.

Import Qx3 QnO QnU Qcw QdH Qd7 Qlp Qbj Qa2 Qbe Qb8 Qbd QaJ QbT Qcq Qar Qam Qaz Qas QbJ QaD Qac.
Import QhU Qdf QalD QfF Qby QgA Qn6.
Import QIV QfS QjV QaX.
Import QB9 QZ7 Qk9 Qqx QaAj QOO QEk QqB Qxy.
Import QjZ QbG.
Import QTe QLg QaBH Qcf.
Import QaAN Qay1 QapJ QeL Qj3 QbW Qdl QaR.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8 Qeb Qb9.


Import Qnj Qbx.
Import Qabh QHH Qds QHA QbK.
Import QanW QanK.
Import Qaa2.
Import QY4.
Import QaqV.
Import QQC QawG.
Import Qi9.
Import QMz Qaxf QauS QWO QfB.
Import QagN QaH5 Qdp.
Import QPb.
Import QcT QYo QalU Q8V QalG QahJ.
Import Qay4 Qabv Qq5 Qpz Qr9 Qcx.
Import Qaws.
Import Qob Qa8.
Import Qwr QI2 QvT ProtectedGlobal Qd9.
Import QaE5 Qaeu QpB QNN Qau QeT.
Import Qam8 Qann Qaa1 QLw QQw Qa9 Qn4 QYa.


Import Qp9 Qw2 QbU Qf1.
Import Qwe QapG Qi3 Qie Qc8.
Import QkF QCC QzQ Qajy Qawi.


Import Q1K QyX.
Import QrZ Qrv QmX Qns Qnq Qew QkS.
Import QhY.
Import Qia Qay6 QJa.
Import QaGU.
Import Qq4 QrI.
Import QmK.
Import QadT QsM QdD QeF Qa1 Qm2 Qp8.


Import QhD Qh1 QasT Qe2 QZ.
Import QsR Qco Qnh Q4T Qjw.

Import Qbm QaV QbX Qbh Qoi Qat QU Qbr Qbz.
Import Qart QaqO Qwg Qwc QbS QdK QTO QKx Qa5 QafY.
Import Qsh QwW Qb7.


Import QaAn.
Import Qiy QOd Qd6 QnS Qd3 QhL QiC QiJ.
Import QN5 Qj8 Q3S Qeq.
Import QaaA QJN.
Import QaCg Qs1.
Import QvR QuB Qcl QcK.

Import Qch Qdx Qdy.
Import Qjx Qcc Qbp QbH QeY Qbt Qag Qbo Qh8.
Import QhN Qao5 QnX Qa3 QgH Qbn.
Import Qaw4.
Import QaAH QtR.
Import QY Qce Qbv QaS QaoB QMp QdU Qbb Qhe Qpg QIz Qqv QcU.
Import QdP Qs2.
Import QjM QI4 Qde Qdn Qlf Qcg QaP QaN QeJ QT Qbc Qab Qap QcJ Qatd QvF.
Import QaaW.
Import QbN QeW QaL QaBD Qay.
Import Qadd.
Import QrF Qb6 Qah Qab6 Qp2 Qav Qak QaG QQ QG6 Qcb Qai QaDO Qaf QfE Qan QJ Qaa QN Qad Qa4 QG Qao Qe3 QaBE QaE3 Qae Qff.
Import QaDT QPl Qaou QaoQ QpH Qax.
Import QaE6.

Import Qaq.
Import QaH6 QpH.
Import QaGk QaGV.
Import QQW QL6 QaiM QH0 QcQ Qaw Qbl Qas Qp9 Qa2 QaJ Qa3 QaR QZ Qam QaD.
Import Qaet QrY Qg4 QbX Qqv.
Import Qe6 Qev QWz Qhf.

Import QagN Q7C Qcr Qe8.
Import Q1T Qb6 QeY Qbt Qbp Qcc Qac QbC Qa4 Qjx QQ QG Qaf Qab Qbk Qad QdB QaQ Qby QU QN QT Qat QJN Qabv Qq5 QyX QeM QaW ProtectedGlobal Qp8 QdO.
Import QawT Qay7.
Import QaDu Q4d.
Import QG9.
Import QaGl.
Import Q1A Qae Quu Qaj Qbc QlF QaT QqD Qay Qu5 QtB.
Import QJ Qaa Qan QcM Qah QY QaM Qbo Qao QbP QbH.
Import QaR2 QaKO QPo QIK Qf3.
Import Qag QaB Qa0 Qmf Qhv QaY QjT.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qa3l QaWZ Qp8 Qadh QaWF QaR2 Qao QjT.


Import Qcr Qe8 QmF Qe7 QcO QeN Qi2 QcE QmU QwD Qay QNN Qh8 Qe6 Qag QbH Qa4.
Import QaqZ QagN Qj3 Qqk Qpb Qai7.
Import Qn4 QKV Qpz QaA9.
Import Qa9.
Import Qkw QdI Qep.
Import QaR1 QY4 QHL.
Import QXI QPo.
Import Qasv Q8j.
Import Qbm.
Import Qayy QaeN Qaec QG9 QaY.

Import QaCk.
Import QJt QxK QjA QLH Qbg Qbs.
Import Qb5 QIP Qbo ProtectedGlobal QaW Qaj.
Import QIC Qbx Qf8 QOF QlC Qa8 QAd QaD QaI.
Import Qa1 QeF QdD QadT QbU QsM Qoy QaG QauD Qar QaX Qbi Qb0 Qd1 QbE.
Import Ql0.
Import Qby.
Import QaBj QYC Qhv.
Import QG QT QN QJ Qaf Qaa QQ Qaq Qq0 Qayv QDH Qcj QbQ Qau QsH QdK.
Import Q1V.
Import QW5 QYp QaEt Qbk Qac QY Ql7 QU Qab Qae Qad QZ QaDn.
Import Parameters.

Import Qfy Qul.
Import QaS5 QaHX.
Import QfE.
Import QaDu QawT.
Import QgX Q1c QdB Q4Z.
Import QxQ QKN QOs Q2k QL6 Qhi Q4e QAf Qzt QoJ QcQ.
Import QO4 QdK Qw8 QMR Qbk.
Import QaN4.
Import Qabw Q4Y.
Import QaDS QaqY.
Import QCg QbW Qby QiM.
Import QgA Qvc.
Import QadL QdI QaQ Qaw QaH Qas Qbl QnO QnU Qn9.
Import Qbi Qbe QanH Qrn QPt Qab.
Import Qdi QkL Qep QHL.
Import QaAO Q8B Qjd.
Import QaaY QaO1 QH0 Qko.
Import Qai7 QaQ3 QarQ Qj3.
Import QagN.
Import Qaxf.
Import QaE1.
Import QaQ4 QaqZ.
Import QQ QaD Qcf QQB Qaf Qgt QT QN QCn Qba QU QY.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau.
Import Qaum Qbx Qcs QER QaL QaZ.
Import Qod QaE QZ QaI.
Import Qjg Quw.
Import Qos QaB.
Import Qeu Qfj QlC QaoC Qad Qha QcP QaDJ.

Import Qfw Q0z Qbn.
Import Qar0 Qcz.
Import Qd8 Qhu.
Import Qavb Qd1 Qb0 QAy.
Import Qhq Q1h.
Import QSK QEN.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo.
Import Q7C.
Import QeY.
Import Qjx.
Import Qay7 Q4d QG9 QaY.
Import list rich_list.
Import QsC Qg9 Qbn Qu5 QrI Qm9.
Import QawT QaDu Qay7.
Import QaKO.

Import QjT.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import QaGj QaL2 QaKC Qh8 QNN.
Import QaL3 QDH QYC.
Import Qan.
Import QPi.
Import Qn4 QYk Qpg QlW.
Import Q9z Qy7.
Import Qay Qap QG.
Import Qbc Qie QbU Qav Qjt QmK Qit.
Import QiC Qdy Qai Qax QbN Qce QgY.
Import QaQT Qazy QU4.
Import QaA QT QU QZ QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qao Qau QbH Qae.
Import QN.
Import QasW.
Import QaW QbP QaM.
Import QaEy Qbk.
Import QaRN QaHr.

Import Qa0V QaYe QaJ6 QXI Qayy Qdv.
Import Qasv Q8j Qdb.
Import Qa4O QaS6 QaYd Qa3m QaWZ.
Import FunctionalExtensionality PropExtensionality.
Import QaYd.

Import Qa64 QaDH Qd3 Q56 QgL.
Import QbS QeQ Qu0 QUl Qrj Qai Qax Qih Qv5 Qc7 QeC QR0 Qjo QbL Qcv Qyr QaS Qbn QkN Qev.
Import Qaq Qg8.
Import Qxu QLs.
Import QjM QcJ.
Import Qa65 Qeq Qia.
Import Qafb Qc4 Qb1 Qfz.
Import QdM QcV.
Import Q2Y Qoj.
Import Qdr.
Import QmD QboA.
Import Qaj.
Import Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc Qcy QbQ.
Import QDe Qa0l QaY0 QaB Qa0.
Import Qa37 QazP QaA Qpt QRS QHm.
Import QaNg Qa38 QaSG QapE Qao6 QaXG Q6M Qab Qa2Y.
Import QcU Qb6 QAn QTX.
Import QEk QdP QadF.
Import Qhk QhT.
Import Qaij Qi9.
Import Qb2 Qe0 QSQ Qbd QbT Qaw.
Import Qa58 QDZ.

Import Qa4s Qzu Qcd QdU Qdc Qan Qcl QcK Qa4p Qa4q Qav Qak.
Import Qa3 Qaz.
Import QbF QT Qah QaV Qbb QaE Qbr QQ Qaf QJ QeG QaN QbN QbO7 Qbm Qaa QN QG QtI Qbv Qch Qcz Qao Qau Qae.
Import QaGl Qd8 QdB QaL3 QaKC Qbl QO4 Qhy QBK QgX Qavb QcQ QaH QaG.
Import Q6k Qik QfL Qay6.

Import Qxr.
Import Qbf4.

Import QbpL.
Import QLg QMR Qcf QbJ QaR QaJ Qdl Qbe QaD Qar Qbj Qbk Qad QZ Qb8 QY QU Qac.
Import Qbic QuD Qi7 QaZF.
Import QbzE QSC.
Import QbHS QoJ.

Import QbHT QbsE QaL8 QRo QaaI.
Import QccU QauW QRM.
Open Scope N_scope.


 
Theorem set_delegation_of_rd2 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
invoke_helper_named_s6(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(preparation_is_reached p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(reached_trans _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached depth_prepare en deleg_body(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in *.
assert(Same:memory_globals call=memory_globals p)by exact(eq_trans(delegation_reached_memory en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(reached_be _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)),(reached_be _ _ _ _ AtP);reflexivity).
destruct Sc as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & fence & first & owns & S & Ix & B88 & Pk & Cover & Opk & BsA & ArrF & Jp & StP & RdP & JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(registered_scan_same_data p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call child 112 msg ActC(scalar_frame_access call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold gas_cell;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:ordinary_recipient_cells call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr & L & Hh & A & B).
exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=preparation_outcome raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc ScanC Own Rd RecC Run)as(written & second & stop2 & head & last & te & ben & auths & count & r2 & CutBody).
pose proof CutBody as(H & Base & Order & St & New & Sg & Fg & Site & Ev & Good & Clock & End & _ & _ & _ & _ & Wh & Sh & _).
assert(Pcall:prep_links call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(prep_links_move s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh & aa & Hh & Alh & Limh & _).
pose proof(prep_links_written call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(reached_subrun_clock _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start authorizations_loop head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns
Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base
(authorization_tables_initial head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a).
{ pose proof(proj1 Pcall)as(hpR & _ & _ & _ & HR & _ & _ & _ & _ & _ & MsgR & TopR & _).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold heap_ptr_at in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n heap_limit<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite frame_slot_offset by(pose proof(w2n_lt written);lia);lia. }
destruct(deleg_attempt_floors input ctxt s0 k call D(reached_trans _ _ _ _ _ _ Ren Rcall))as(st & bsF & wsF & Vst & FromSt & Room & Sp & Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(message_prefix_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw & _ & _ & _ & Hw & _ & _ & W1 & W2 & W3 & W4 & W5 & _).
pose proof(warm_heap_unique _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(carried_storage_before p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9 & os9 & fs9 & wr9 & Hc9 & Alc9 & Limc9 & BsTx9 & TxF9 & FM9 & MF9 & FH9 & Gbs9 & Gts9 & _ & _ & _ & _ & _ & Bounds9).
destruct(tail_transaction_floor input ctxt s0 k st deleg_body call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0 & KL9 & LT9 & Jst9).
assert(KeepJ:forall key p0 u0,fixed_journal_global key ->reached initialized_attempt_tail st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(reached_keeps_key _ _ All _ _ _ _(path_code _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK & CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n heap_limit)by lia.
pose proof(block_key_above_record bs BsH9)as KLo.
destruct(initialized_tail_journal start st M(declaration_base _ _ _ D)Vst)as(buf09 & actual9 & stop09 & (Gj9 & _ & Cap9 & _) & _).
assert(JNames:forall hs,lreach authorizations_loop head valid_authority_body hs ->forall p0 u,reached valid_authority_body hs p0 u ->creation_journal_names u log).
{ intros hs LexH p0 u R0.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt Site)(lreach_reached _ _ _ _ LexH))R0)as Full.
unfold creation_journal_names;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(warm_heap_unique _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(block_key_address bs)64).
{ apply Cover;unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions,system_key_region;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log journal_bytes).
{ apply Cover;unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions,request_output_regions,system_key_region;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_ & _ & KW).
destruct(Bounds9 _ _ OwnLog)as(_ & _ & JWl).
assert(KHi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(block_key_address bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(preparation_returned_open start p(proj1 M)AtP)as(o0 & ls0 & rt0 & child0 & t0 & m0 & Ro & Enter0 & Run0 & Ep & _).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(opened_root_layout input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_ & Lay0).
pose proof Lay0 as(_ & Ev0 & _).
pose proof Act as Act0;unfold active_child in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(initialized_block_nibble input ctxt s0 k st D Vst)as(bs0 & nib & Gb & Gn & RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys initialized_attempt_tail st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached initialized_attempt_tail st p0 u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(reached_keeps_key _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n heap_limit).
{ pose proof(proj1(Keys _ _(reached_trans _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq & os0 & fs0 & ws0 & Hq & Alq & Limq & BsTx & TxF & FM & MF & FH & Gbs & _).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,watch a ->memory u a=memory head a) /\
prep_links u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child /\storage_before u tx fence /\tx_rows_ready u tx).
assert(SameJ:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:runtime_tables_owning x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@joint_same_data_rd _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)
bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached authorizations_loop head q u ->active_child u child).
{ intros q u Rq;pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ Site Rq)))as G0.
unfold active_child;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(carried_storage_before call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GtsH & _);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:tx_rows_ready call tx)by exact(tx_rows_ready_same p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:tx_rows_ready head tx).
{ pose proof Fg as(_ & DomH & BeH & (hp0 & top0 & Hp0 & Ht0 & Le0) & KeepH).
pose proof(warm_heap_unique _ hp0 written Hp0 H)as E0;subst hp0.
apply(tx_rows_ready_low call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(authorization_tables_initial head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0 & aa0 & Hh0 & Alh0 & Limh0 & _).
assert(SubA:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(run_authorization_site head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(selection_site_joint_rd input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)
D Rhead Vst(reached_trans _ _ _ _ _ _ FromSt Site)Ren E Lay(reached_trans _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH
(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)
OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside
s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_ & Plast & _).
exact(prep_links_move last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QavF.

Module QbDg.
Import QoJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QKF Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QaG.
Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QbF.
Import Q4x Qy4.
Import Q17 Qpx.
Import Q4M Qf9 Qbr QaV Qky QST.
Import Q7L QahK Q2r QLg Qah QfL Qbb QHw Q57.
Import Qagq QaJu.
Import QaJ7 Qtg QFU QBu QCO Qet Qb1 Qkt.
Import QM2 Qhv Qazk QaDQ QaBG.
Import QaGe Qat5 QJY QaIQ.
Import Qafv.
Import QIV QAr QHB Qd4 QaE.
Import QbHY Qm8 QaFS.
Import Qbks Qk3.
Import Qaxg QIx QaQ.
Import Qx3 Qxy QnO QnU Qds Qcw Qd7 Qlp Qff Qe3 Qcb Qap Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz QZ QaD Qb6 QaG.

Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import Parameters.
Import QH3 QcC Qao QaY QbQ QaA.
Import Qme.
Import Qagq QFU.

Import QaOX Qa2a Qbf9 QapJ.
Import Qbga Qat5 QafO.
Import Qad1 Qafj.
Import QM2 QU0 Qpw Qfy QbJ Qas QdH Qap Qad QcL QG QJ Qa5 Qbh Qez Qaa Qax QaP Qai Qby QU QN QT QQ Qak Qaf Qab.
Import Qd4 QKF.
Import Qy4 Qhv Qafv Qae.
Import QoJ QfS Qcm Qaw.
Import Qk3 QY.
Import QIx.
Import QHB QAr.
Import QbRw QbRx QbW8.
Import QccV Qpb.
Import QhZ QbZ Qb2.
Import words.
Import asm.
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qez Qan.
Import QFU Qme QcC Qa5 QaL QcI Qao.

Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm QaT Qax Qjb QHR Qqp.
Import QaZ Qbq.
Import Qnw QTW QSd QHZ Qaa QbB Qbm QaY Qac QaP.
Import QJM Qtg QhZ QQj.
Import QcnE QbW9 Q7K.
Import Q4M Q7n.
Import QakW QamC QafO.
Import Qanp Q7L QaV Qay Qky Qbr.
Import QamD QamE.
Import QbzG.
Import QccY QaML QaMK QaLt QaJ8 QaHo QlM QlP Qhv Qazi.
Import QfS QQQ QIV QJY.
Import QbW.
Import QXp Qamr Q9A Qkt QMd.
Import Q2r QLg Qf9 Qah QfL Qbb Qi6 Q71.

Import Q9Y.
Import Qao Qme QbZ QcC QaA Qau Qcz Qai.
Import Q6m Qad1 Qafj.


Import Qafv.
Import QalW Qn1 Q7M Qamd QJZ QGq QkO Qb3 Qag6 Qalq.
Import QFw QaNt QaL9 QaMM QST.
Import QdE Qaye QaLv.
Import QHB.
Import QaDv QaMa.
Import QaFS Qm8 QL7 QMb.
Import Qbks.
Import QcnJ QaLu QNu Qame.
Import QcWK QccZ.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n arr+128) /\
(forall msg,has_word sc(strlit "m")msg ->warm_link_at sc msg 152 /\warm_link_at sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QbDg.

Module QrW.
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
Definition receipt_vector_seed {F}(first:state 64 F)bs pl rows n bo arr ws:=
exists rcs count logs logdata stable data,
output_fields first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions first(w2n data+128) /\w2n bo+88<=w2n rcs /\
w2n rcs+w2n count*16+16<=w2n logs /\w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n arr /\
w2n arr+128<=w2n stable /\w2n stable+24<=w2n data /\
vector_words first logs logdata 0 16 /\vector_words first stable data 0 16 /\
vector_catalog_geometry first logs bs pl rows n bo arr (fun c=>c=ws).
Theorem first_receipt_vector_geometry input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_vector_seed first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_beacon_receipt_vectors input ctxt s0 k sys lower D Sys Cut U P)
as(b' & out & rcs & req & count & logs & logdata & stable & data & At' & _ & Space & Size &
Head & End & Stable & Data & Fields & Installed & Lw & Sw).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(output_fields(state_frame first) out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:installed_builder_regions first(w2n data+128)).
{ change(installed_builder_regions(state_frame first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:vector_words first logs logdata 0 16).
{ change(vector_words(state_frame first) logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:vector_words first stable data 0 16).
{ change(vector_words(state_frame first) stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req ltac:(cbn;tauto))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
destruct(initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)
as(pub & rr & cnt & _ & _ & _ & Bs & _ & _ & Miss).
destruct(proj1(proj2(proj2 F)))as(hp & H & Fit & Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(raw_receipt_vector_geometry first hp bs pl rows n out req (fun c=>c=ws) logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity) ltac:(lia) L);
try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End QrW.

Module QPE.
Import Base.
Import panSem.
Import QY QIx Qac QE2.
Lemma message_sender_same_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->message_sender_region s bs tx msg fence first ->message_sender_region t bs tx msg fence first.
Proof.
intros Frame (sender & regions & Cell & Query & Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)Cell).
- exact(conj Query(runtime_tables_frame s t bs tx msg fence first regions Frame Tables)).
Qed.
End QPE.

Module QOX.
Import Base Classical.
Import words.
Import panSem.
Import Qbk Qk3 QY QZ.
Open Scope N_scope.
Definition environment_word (msg te a:word 64):=
a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.

Lemma empty_environment_frame {F}(s t:state 64 F)msg te:
empty_message s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->
empty_message t msg te.
Proof.
intros(Cap & Gap & Link & Zero) Keep;split;[exact Cap|split;[exact Gap|split]];
unfold gas_cell in *;rewrite Keep;auto;unfold environment_word;auto.
Qed.

Lemma creation_packet_environment {F}(site route:state 64 F)ls msg te packet stop:
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_message route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)
by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold gas_cell in Zero;rewrite Older in Zero by(rewrite frame_slot_offset by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_ & Gap & _).
apply(empty_environment_frame site route msg te E);intros a [->|[->| ->]];apply Older;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma environment_word_bounds {F}(s:state 64 F)msg te a:
empty_message s msg te ->environment_word msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros(Cap & Gap & _) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition empty_creation {F}(s:state 64 F)msg te:=
empty_message s msg te /\gas_cell s msg 104=Word(n2w 0).

Lemma empty_creation_frame {F}(s t:state 64 F)msg te:
empty_creation s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->empty_creation t msg te.
Proof.
intros(E & Code) Keep;split;[exact(empty_environment_frame s t msg te E Keep)|].
unfold gas_cell;rewrite(Keep _ (or_intror(or_intror eq_refl)));exact Code.
Qed.
End QOX.

Module QIM.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qhv QAr Qcm QbW Qar Qbj Qad QY QZ QcQ Qam Qbk QaQ Qhu Qbl QU Qae.
Open Scope N_scope.

Definition creation_key_at_route {F}(s:state 64 F)bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem reserve_creation_key {F}(s t:state 64 F)bs tx msg fence first packet stop owns:
88<=w2n msg ->cold_message_rows s bs tx fence ->created_warm_key_range s msg msg ->
message_tables_owning s bs tx msg fence first owns ->table_heap_frame s t packet stop ->
w2n packet+24<=w2n stop ->creation_key_at_route t bs tx msg fence first(add_interval owns packet stop).
Proof.
intros Low (cold & added & Cb & Ct & Cready) (_ & key & lo & hi & hp & warm & Cell & H & _ & _ & Lo & Size & End & Query & Cw & Separated)
Tables Frame Growth.
destruct Tables as(h & os & fs & ws & P & Al & Max & Bl & Tx & Fence & After & Bound & Bs & Ts & B & T & W & Group & ND & Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
assert(Cold:os=cold).
{ apply(bound_instance_list_unique s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(bound_instance_list_unique s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(bound_instance_list_unique s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun (b:word 64)(len:N)=>b=lo /\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:message_tables_owning s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A);split;[exact R|].
intros b len d size [O|(-> & ->)] Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(instance_span s fence r d size (Cready r C) Seg);unfold segment_apart;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len [O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as <-.
pose proof(reserve_message_buffer s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia) BG TG Dom Byte Keep)as G.
set(final:=fun b len=>add_interval owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold gas_cell in *;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split.
+ apply(runtime_table_restriction t bs tx msg fence first (add_interval wide hp stop) final);[unfold final,add_interval,wide;tauto|now apply seed_owned_runtime_tables].
+ destruct Query as(Fit & Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)].
Qed.


Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QEt Q7C QiQ QJ Qaf QT QN QbP QpZ Qab.
Definition creation_deploy_operand {F}(s:state 64 F)bs tx msg fence first owns :=
deployable_key_region s bs tx msg fence first owns /\
forall key,has_word s(strlit "addr")key ->gas_cell s msg 32=Word key.

Lemma deployable_key_at_entry {F}(s:state 64 F)bs tx msg fence first owns ls rt:
code s=guest_table ->has_word s(strlit "msg")msg ->creation_key_at_route s bs tx msg fence first owns ->
QJ.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
creation_deploy_operand (set_locals ls(dec_clock s)) bs tx msg fence first owns.
Proof.
intros C Msg (key & extra & Cell & Rows & Query)(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(w & -> & Local & _).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(frame_operand_cell s (strlit "msg")32 w Read)as(ptr & Named & Value).
unfold has_word in Msg,Named;rewrite Msg in Named;injection Named as <-;rewrite Cell in Value;injection Value as <-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as <-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h & os & fs & ws & Hp & Al & Max & _).
exact(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first h h _
Rows Hp Hp Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun a _=>eq_refl)).
Qed.


Theorem creation_key_from_wrapper {F}(site route:state 64 F) ls ptr bs tx msg fence first packet stop owns:
code route=guest_table ->owns bs 80 ->cold_message_rows site bs tx fence ->
message_tables_owning site bs tx msg fence first owns ->
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site)) route packet stop ->w2n msg+176<=w2n packet ->
w2n packet+24<=w2n stop ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
forall loc rt,QJ.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)loc rt ->
creation_deploy_operand (set_locals loc(dec_clock route)) bs tx msg fence first(add_interval owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold gas_cell in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia).
unfold gas_cell in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Bl & Tx & Mt & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bs 80 Bs).
exact(deployable_key_at_entry route bs tx msg fence first _ loc rt C Named
(reserve_creation_key site route bs tx msg fence first packet stop owns ltac:(lia) Cold (Key Eq) Tables SiteFrame Span) Enter).
Qed.

Import QoJ QxQ.



Import Qac Qag.
Lemma creation_key_data {F}(s t:state 64 F)bs tx msg fence first owns:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
creation_key_at_route s bs tx msg fence first owns ->creation_key_at_route t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key & extra & Field & Gr & Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h & os & fs & ws & H & A & Max & _).
exists key,extra;split;[unfold gas_cell;rewrite Mem;exact Field|split;[|exact Query]].
refine(reserved_tables_across_older_frame s t bs tx msg fence first h h _ Gr H _ A (conj(N.le_refl _)Max) _ _ Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition creation_process_seed {F}(s:state 64 F)bs tx msg fence first owns:=
creation_cold_rows s tx fence /\creation_key_at_route s bs tx msg fence first owns.
Lemma creation_process_seed_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->creation_process_seed s bs tx msg fence first owns ->creation_process_seed t bs tx msg fence first owns.
Proof.
intros E (S & K);split;[change(creation_cold_rows (state_frame t)tx fence);now rewrite E|].
exact(creation_key_data s t bs tx msg fence first owns (f_equal (@memory_globals F)E)
(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E) K).
Qed.

Import QOX Qk3.
Lemma creation_packet_seed {F}(site route:state 64 F)ls ptr msg te packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_creation route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(creation_packet_environment site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QIM.

Module QKn.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qhv QY QZ Qbk.
Open Scope N_scope.

Definition creation_placement {F}(s:state 64 F)msg :=
forall key,gas_cell s msg 32=Word key ->aligned 3 key=true /\w2n msg+176<=w2n key.

Lemma creation_placement_keep {F}(s t:state 64 F)msg:
gas_cell t msg 32=gas_cell s msg 32 ->
creation_placement s msg ->creation_placement t msg.
Proof. intros Eq Before key At;apply Before;now rewrite <-Eq. Qed.

Lemma creation_placement_at_route {F}(site route:state 64 F)ls ptr msg packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->creation_placement route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_ & k & lo & hi & hp & warm & Cell & H & Al & Floor & _).
apply(creation_placement_keep site route msg (Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as <-;auto.
Qed.
End QKn.

Module Qavi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qacc Qcv QJ Qbt Qac QbC Qa4 Qaf QaK QQ QG Qaa QT QN QU Qab.
Open Scope N_scope.
Definition child_value:exp 64:=Var Local(strlit "child").
Definition deposit_test:=match creation_child_tail with Seq(If g _ _) _=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition restore_snapshot:=discard_call(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:creation_child_tail=
Seq(If deposit_test
(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev child_value)
(Dec(strlit "err")One(Const(n2w 0))
(Seq deposit_catch_call(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return child_value))))))panLang.Skip)
(Seq restore_snapshot(panLang.Return child_value)).
Proof. reflexivity. Qed.

Local Opaque evaluate creation_child_tail deposit_catch_call.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition scoped_phrase (before after:state 64 F->Prop)(p:prog 64):=forall s r t,
reached root start p s ->before s ->evaluate(p,s)=(r,t) ->launch_flow r ->after t.
Lemma scoped_seq A B C p q:scoped_phrase A B p ->(forall s,B s ->C s) ->scoped_phrase B C q ->scoped_phrase A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as <- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl (A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,state_frame t=state_frame s ->C s ->C t) ->
scoped_phrase B C q ->scoped_phrase A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as <- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma scoped_if A B g p q:scoped_phrase A B p ->scoped_phrase A B q ->scoped_phrase A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma scoped_set_ev (A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->
scoped_phrase A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(Apply s v At Live V)|contradiction].
Qed.

Context (P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s /\has_word s(strlit "child")frame /\has_word s(strlit "msg")message.
Let active(s:state 64 F):=P s /\active_child s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s /\has_word s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start deposit_catch_call s ->active s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->active t.
Hypothesis restore:preserves_phrase root start P restore_snapshot.

Lemma return_child_keeps_P:preserves_phrase root start P(panLang.Return child_value).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _ <-;
match goal with |-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem placed_creation_tail:scoped_phrase named P creation_child_tail.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply scoped_if.
- apply(scoped_decl named named P);[|exact same|].
+ intros s v (Ps & Name & Msg) _;split;[exact(same s (set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold has_word in *;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+ apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
* apply scoped_set_ev;intros s v At (Ps & Name & Msg) E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold has_word in Name;rewrite Name in E;injection E as <-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold active_child;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v ((Ps & Ev) & Msg) _;split;[exact(conj(same s (set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At (A & Msg) E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply scoped_set_ev;intros s v At (Ps & _) _;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At (Ps & _) E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;exact Ps.
Qed.
End Scope.
End Qavi.

Module Qayz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qacc Qavi Qxf QaL Qjn Qcv QcU Qyr QeC Qajv QcL QG9 QeY Qbt Qag Qac Qbp QQ QG Qab Qaa QJ Qaf Qan QbC Qyn Qa4 Qaq QbS Qad Qae Qbk QN QT QU Qao QaY Qbn Qnt QnC Qbh Qat QaS.
Import QMR QoJ QlQ QiQ Qhv QajZ QbP QZ QY.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_creation_clear:=Seq(discard_call(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Local Abbreviation clear:= (discard_call(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear after_creation_clear)).
Lemma bind_prefix_step {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run (DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.

Lemma dec_prefix_value {F} mark target (u s:state 64 F) key sh e b:
mark(Dec key sh e b)=false ->caller_path mark target u (Dec key sh e b)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.

Theorem cleared_creation_prefix {F}(en site:state 64 F)msg tx fence:
mapped en ->has_word en(strlit "msg")msg ->storage_before en tx fence ->
caller_path (child_binding(strlit "process_message"))create_route site creation_body en ->
exists z,reached creation_body en after_creation_clear z /\
caller_path (child_binding(strlit "process_message"))create_route site after_creation_clear z /\
memory_globals z=memory_globals en /\memaddrs z=memaddrs en /\be z=be en /\
forall key,gas_cell en msg 32=Word key ->has_word z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=child_binding(strlit "process_message"))in *.
destruct(bind_prefix_step mk create_route site en (strlit "snapshot") One (strlit "state_snapshot") [] target_decl eq_refl Path)
as(p & ls & rt & value & mid & (vs & Args & Look & Tick) & Snap & Step & DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in *.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 10(strlit "state_snapshot")eq_refl vs p ls rt Look (set_locals ls(dec_clock en))mid _ (proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D & _ & B & _).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v /\One=shape_of v /\caller_path mk create_route site (Seq clear after_creation_clear)(set_var(strlit "target")v d)).
{ exact(dec_prefix_value _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v & Read & Sh & SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(shaped_one v(eq_sym Sh)). }
destruct Word as(w & ->);set(caller:=set_var(strlit "target")(ValWord w)d)in *.
assert(Rc:reached creation_body en (Seq clear after_creation_clear)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qhv.path_seq_r _ _ mk create_route site _ _ caller Rc SeqPath eq_refl)as(z & Clear & Rest & Rz).
destruct(plain_call_none caller z _ _ Clear)as(pc & env & sh & v & fin & (argv & Actual & Lookup & Ck) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lookup)as ->.
assert(Empty:storage_before (set_locals env(dec_clock caller))tx fence).
{ refine(carried_storage_before en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(destroy_storage_empty_frame (set_locals env(dec_clock caller)) fin v Md (storage_before_empty _ tx fence Empty) Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1 & _ & B1 & _).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:has_word d(strlit "msg")msg)by(unfold d,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(frame_operand_cell d (strlit "msg")32 w Read)as(ptr & Named & ReadCell).
unfold has_word in Nd,Named;rewrite Nd in Named;injection Named as <-.
change(gas_cell mid msg 32=Word w)in ReadCell;unfold gas_cell in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(gas_cell en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as <-.
unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qayz.

Module QcnK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxQ Q2k Qbvl QKN QL6 QdB QaQ Qhu Qhi Qaw Qam QaR QaJ Qar Qb8 Qbe Qau Qdp QaA QaD Qat Q7C QT QN QG QQ Qab Qac Qaf QU Qas Qbl QY QZ Qad.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem created_mark_registered {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(creation_cold_rows s tx fence ->creation_cold_rows t tx fence) /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M (Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(mark_read_call 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (mark_read_call 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply return_zero_state in Tail;subst t.
destruct(returning_mark_read s mid 56 "addr" tx (table_address stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 56=Word(table_address stored)).
{ change(gas_cell(state_frame en)tx 56=Word(table_address stored));rewrite Entry;exact(proj2 Slot). }
destruct(registered_transaction_owned_set_mode false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec (table_address stored) key (n2w 1)value wide (fun b len R=>or_introl(Base b len R)) Me
(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))
Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr & Catalog) & Words).
split.
{ intro Old.
assert(Seed:creation_cold_rows en tx fence).
{ change(creation_cold_rows(state_frame en)tx fence);now rewrite Entry. }
assert(G:runtime_tables_owning en bs tx msg fence first wide).
{ exact(proj1(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Hi;unfold gas_cell;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0 & os & fs & ws0 & _ & _ & _ & _ & Fit & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
change(creation_cold_rows(state_frame mid)tx fence);rewrite Exit;split.
- exact(creation_set_keeps_storage en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(creation_set_keeps_account en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(registered_message_frame fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(runtime_table_restriction fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End QcnK.

Module Qa2b.
Import QY Qhv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qayz QoJ Qacc Qavi Qxf QaL Qjn Qcv QcU Qyr QeC Qajv QcL QG9 QeY Qbt Qag Qac Qbp QQ QG Qab Qaa QJ Qaf Qan QbC Qyn Qa4 Qaq QbS Qad Qae Qbk QN QT QU Qao QaY Qbn Qnt QnC Qbh Qat QaS.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Lemma finish_message_entry {F}(s:state 64 F) p ls rt msg:
code s=guest_table ->has_word s(strlit "msg")msg ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses (M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:global_word entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,calls_here q(strlit "state_restore")args ->preserves_invocation root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,has_word entry(strlit "msg")msg ->has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->calls_here q(strlit "create_finish")args ->
reached root entry q s ->P s ->QaK.active_child s child ->frame_record child ->
QJ.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Hypothesis placed:forall s t fr,reached root entry process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr.
Local Opaque evaluate guest_table creation_child_tail deposit_catch_call.

Lemma create_restore_discard args:preserves_phrase root entry P(discard_call(strlit "state_restore")args).
Proof.
refine(mapped_invariant_check root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Theorem placed_creation_return msg tx fence (Q:state 64 F->Prop):has_word entry(strlit "msg")msg ->
storage_before entry tx fence ->
(forall s t,mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->
be s=be entry ->(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t /\Q t) ->
(forall s t,reached root entry (discard_call(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->
evaluate(discard_call(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->
evaluate(process_body,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->
P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qhv.path_seq_r root entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute (move entry z M Data Dom Byte Initial))as(Pm & Key).
destruct(Qhv.path_seq_r root entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(QajZ.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & U & Close);rewrite Run in U;injection U as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry deposit_catch_call x ->
P x /\QaK.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\QaK.active_child out fr).
{ apply placed_deposit_catch;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> & Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ Visit) Bound Enter0) Here Visit Previous Active (placed _ _ _ Inside Child) Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail root entry P fr msg M same ev_write Catch (create_restore_discard [Var Local(strlit "snapshot")])
en _ last_ InTail (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End Qa2b.

Module QbXa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QdB QaQ Qbk Qad Qby Qab QQ QG.
Open Scope N_scope.

 
Theorem registered_ev_update {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap (set_global(strlit "ev")v s) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(registered_table_heap_frame s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End QbXa.

Module Qbkt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qacc QU QoJ Qa2b QdB Qhi QaQ QbS Qav Qai Qv5 QQ QG Qcv Qad QJ Qbt Qag Qac Qab Qaa QaY Qaf Qan QdO QbXa Qbk Qa4 QT QN Qaq Qae.
Import QxQ QaGj Qam QY.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition nonce_site_effect f:=forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_getter_effect:=forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->creation_cold_rows z tx fence /\ reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_commit_post (Q:state 64 F->Prop):=let f:=function_body guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->Q z /\reg z /\forall a,watch a ->memory z a=memory en a.
Theorem registered_nonce_return_post (Q:state 64 F->Prop):
(forall s t,state_frame t=state_frame s -> Q s -> Q t) ->
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
nonce_getter_effect ->nonce_commit_post Q ->
Q last /\reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) (fun s=>Q s /\P s) M
(conj Cold(conj Init(fun _ _=>eq_refl))) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E (Q0 & Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg (C & R & W) Ev;destruct(Read en z v At Arg R C Ev)as(C0 & Final & Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg (C & R & W) Ev;destruct(Commit en z v At Arg R C Ev)as(Qend & Final & Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.



End Nonce.
End Qbkt.

Module QaS8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QL6 QdB QaQ Qhu Qhi Qaw Qam QaR QaJ Qar Qb8 Qbe Qau Qdp QaA QaD Qat Q7C QT QN QG QQ Qab Qac Qaf QU Qas Qbl QY QZ Qad.
Import QxQ Qayz QIM QlQ Qacc QcnK QbP QpZ QJ Qag.
Import extra.
Import Qbkt QaGj Qaa QJ QcQ.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Definition marked_creation_target {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,has_word s(strlit "target")key /\gas_cell s msg 32=Word key) /\
creation_key_at_route s bs tx msg fence first owns /\creation_cold_rows s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition creation_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qcv.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_site_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(function_body guestFn_modify_state_commit).


Definition creation_nonce_children_post (Q:state 64 F->Prop):=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qcv.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_commit_post en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem marked_nonce_call_post (s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qcv.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children_post Q ->evaluate(call,s)=(None,t) ->
Q t /\reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qcv.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read & Commit).
destruct(registered_nonce_return_post en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold (or_introl Owned) Room Before Read Commit)as(Qend & Final & Keep).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(FrameQ fin (set_locals(locals s)fin) eq_refl Qend)|split];[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.

Theorem marked_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qcv.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(marked_nonce_call_post s t (fun _=>True) (fun _ _ _ _=>Logic.I) M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End QaS8.

Module QaAr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QbC QIC Qakv QbQi Qaic QaS8 Qacc QY QU QoJ Qa2b QdB Qhi QaQ QbS Qav Qai Qv5 QQ QG Qcv Qad QJ Qbt Qag Qac Qab Qaa QaY Qaf Qan QdO QbXa Qbk Qa4 QT QN Qaq Qae.
Open Scope N_scope.

Import Qaio.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaL QcU QaS.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_process_site:=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_restore_sites:=forall q args s child ls rt r z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_plain_sites:=creation_process_site /\creation_restore_sites.
Definition creation_deposit_origin (call:state 64 F) ptr:=
exists finish install last val,
reached creation_body entry(function_body guestFn_create_finish)finish /\
reached(function_body guestFn_create_finish)finish creation_install_tail install /\
evaluate(creation_install_tail,install)=(Some(panSem.Return val),last) /\
reached creation_install_tail install(function_body guestFn_set_code)call /\
heap_ptr_at install ptr /\deposit_address install call ptr /\has_word install(strlit "msg")msg /\
w2n msg+176<=w2n ptr /\forall a,watch a ->memory install a=memory entry a.
Definition creation_call_sites:=creation_plain_sites /\
(forall site fin hp len value,reached creation_body entry (function_body guestFn_set_code)site ->
creation_deposit_origin site hp ->has_word site(strlit "code")hp ->has_word site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg site ->reg fin /\forall a,watch a ->memory fin a=memory site a).

Theorem placed_registered_return last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
global_word entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaS.process_body s ->
evaluate(QaS.process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr) ->
has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
marked_creation_target t bs tx msg fence first owns /\reg t /\forall a,watch a ->memory t a=memory s a) ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->creation_call_sites ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce ((Process & Restore) & Install) Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I (R & W);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(placed_creation_return entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence (fun s=>marked_creation_target s bs tx msg fence first owns) Msg Storage _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s v Ms (R & W);split;[exact(registered_ev_update s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At (R & W) Enter E Flow.
pose proof(entry_reached creation_body entry q s (strlit "state_restore") args child ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt & Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold has_word in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Ms) Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(returning_deposit_prefix P child Fr Move Heap Transfer call z ret Ms Active (Same s call eq_refl Ps) E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(registered_code_install site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _ (path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I (proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(reached_return_time _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia) Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _ (conj _ (proj2 ExecInit))))))))).
- unfold has_word;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child Fr Move Heap Transfer call z err Ms (conj(Same s call eq_refl Ps)Active) E).
- intros s t Ms Data Dom Byte Named Eval (Rs & Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key & Rt & Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key (Rs & Old) Eval;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(marked_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At) At ltac:(lia) Key Rs Owned Room Before Nonce Eval)as(Rt & Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name (R & W) Ev.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R) W)as(Rt & Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QaAr.

Module QaVN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaAr QaY Qv5 QbS Qav Q7C QQW QNc QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxQ Q2k QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN Q4d QG9 QeY Qbt.
Theorem creation_read_cold_return (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>creation_cold_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
refine(creation_cold_older s z bs tx msg fence first owns (proj1 Reg) Protect Q (table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) _).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(creation_cold_setter body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
refine(creation_cold_older x z bs tx msg fence first owns (proj1 Reg) Protect Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=function_body guestFn_account_deployable in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_updates en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return (function_body guestFn_account_deployable) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val (or_introl eq_refl) deployable_body_checked).
Qed.
End QaVN.

Module Q0S.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Example nonce_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) _ Init Cold).
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Q0S.

Module Qao3.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import QeY QG9 QQW.
Local Example pre_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror reader) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem returning_registered_account_read body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W)) body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True) mid val
ltac:(intros;exact I) ltac:(intros;exact I) ltac:(intros;exact I) Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.

Theorem returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof. apply(returning_registered_account_read getter (or_introl eq_refl)). Qed.
End Qao3.

Module QbXb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QIC QdB Qhi QaQ QQ QG Qad QJ Qac QU Qbk Qa4 QT QN Qae.
Open Scope N_scope.


Import QaxV QadL Qbl Qby.
Import alignment.
Theorem reserve_hashed_buffer {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:
let reg:=fun st extra=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->heap_ptr_at t top ->
aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
reg t (add_interval owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark & old & fresh & warm & Ptr & A & Max & _).
unfold heap_ptr_at in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as <-.
 
set(u:=set_memory(fun a=>if w2n a <? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(registered_interval_by_mode false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A
(conj(N.le_refl _)Max) L F0 Ix (fun _ _=>eq_refl) eq_refl eq_refl _).
intros a Above End;change((if w2n a <? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(reserved_tables_across_fresh_region u t bs tx msg fence first hp top owns _ _ (proj1 Iu) H T Al ltac:(lia)
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_introl eq_refl))) Dom Byte _).
+ intros b len [B|[-> ->]];[now left|right;lia].
+ intros a End;change(memory t a=(if w2n a <? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(registered_interval_by_mode false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia) L F0 Ix Names Dom Byte Mem)).
Qed.
End QbXb.

Module Qa59.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QbC QIC Qakv QbQi Qaic QaS8 Qacc QY QU QoJ Qa2b QdB Qhi QaQ QbS Qav Qai Qv5 QQ QG Qcv Qad QJ Qbt Qag Qac Qab Qaa QaY Qaf Qan QdO QbXa Qbk Qa4 QT QN Qaq Qae.
Open Scope N_scope.

Import Qhv QaAr QbXb QYC QDH QU4 Qap Qhu Qbl.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition creation_hashed_sites:=creation_plain_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch /\
forall call site fin hp ptr len value,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->reg fin(add_interval owns hp top) /\forall a,watch a ->memory fin a=memory site a.

Theorem registered_hash_publication start:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n packet) ->
creation_hashed_sites ->creation_call_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches (Other & Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group)as((Gr & Cat) & Keep).
split.
- refine(registered_message_frame last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last (conj _ Cat)).
exact(runtime_table_restriction last bs tx msg fence first _ owns (fun b n R=>or_introl R) Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End Qa59.

Module Qdus.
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
Import QdH QbJ Qas Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import QgX Q1c QdB Q4Z.
Import QxQ QKN Qab Qac QOs Q2k QL6 Qhi Q4e QAf Qzt Qhq QoJ QcQ Qbl QZ Qae.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qckk Qd8.
End Qdus.

Module QS8.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QcOc QdK Qbp Qag QaD Qaa QT Qaf Qab QQ QN QJ Qac.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).
Local Abbreviation make_key := (function_body guestFn_sk_make).
Local Abbreviation del := (function_body guestFn_jdel).

Local Opaque evaluate guest_table guestAst arithmetic_reader function_body.
Theorem observed_destroy_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/ b=make_key \/ b=del) ->reached destroy en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control & Mark & Make & Delete).
assert(Calls:returning_frame_calls destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
pose proof(Lift (state_frame u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
exact(Same u v (path_mapped _ _ _ _ M Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ (path_code _ _ (proj1 M)_ _ Visit) Eval) D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step mark u v value (or_introl eq_refl) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step make_key u v value (or_intror(or_introl eq_refl)) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step del u v value (or_intror(or_intror eq_refl)) Visit Eval Iu). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control destroy en P (proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No) destroy Control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.
End QS8.

Module Qcc0.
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
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qrd.
Import Qaw Qbl.
Import Qcm.
Import QkD Qjd QaH Qbi Qef Qb5 QgW Qn2 ProtectedGlobal Qah.
Import Qas QHj QrN QaQ QbdE QcwM QcwN Quo Qh4 QiX Qlw QiP QdH Qpw QiM Qby.
Local Opaque guest_table evaluate.
Import QgX QjX.
Theorem registered_mutable_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & Gap).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(row_binding_member s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:has_word s(strlit "t")(table_address r))by(congruence).
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp) ret M Dir (catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _)) (Sep r I) I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(linked_member_delete s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s). }
assert(GroupT:reusable_instance_group t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(runtime_mutated_member s t hp reg (old++pre) r post Group Unique Dom Byte (runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact GroupT|split].
* exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
* exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End Qcc0.

Module Qdut.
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
Import QdH QbJ Qas Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import QgX Q1c Q4Z.
Import QxQ QKN Qab Qac QOs Q2k QL6 Qhi Q4e QAf Qzt Qhq QoJ QcQ Qbl QZ Qae.

Import Qckk Qd8.
Import Q1h Qavb QaDS.
Import Qcc0 Qlw QaCd QkL Qbi QdB Qbk Qhu.
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_mutable_jdel {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(runtime_table_restriction s bs tx msg fence first owns _ Cover (proj1 R))).
destruct(runtime_jdel_prepares_table_delete_frame_named del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia) J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:journal_older_frame s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log journal_bytes)by(apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm [<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) H Next (proj1 Span) Own Spec Slot Linked Dom Byte Older)as Link.
destruct(registered_mutable_delete en last bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns spec dst v Cover (proj1 Ren)(proj2 Ren)
Spec Mut Field (path_mapped _ _ _ _ M At) Arg Del)as(G & C & Words).
+ intros _ h0 row H0 ((_ & Sel) & _) Ready;exact(Link _ row H0 ltac:(congruence) Ready).
+ split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End Qdut.

Module QXM.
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
Import QdH QbJ Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdi QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtc.
Import QdI Qn9 QHL Qdi Qjd.
Import QdB.
Theorem registered_key_scratch_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX) Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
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
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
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
Qed.
End QXM.

Module QS2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qani QbdL QbX QT QU QQ QN QJ Qaa Qaf Qbl Qam Qab QL6 QfB Qaz Qaw QaQ QdB QgX Qas QaJ QaR QY QaD QZ QbG QaX QaG Qik Qae.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qani.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0074.Qani.set_entry (fun _=>false) ProofBatch0074.Qani.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(clear_storage_mark_entry_key en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem registered_storage_mark {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=block_key_address bs in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply QfB.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(clear_storage_set_operands en s tx (proj1 M) At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key (proj1 M) Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(registered_transaction_owned_set_mode false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key (n2w 1) ret owns Cover (path_mapped _ _ _ _ M At) Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24 [8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QS2.

Module QcCl.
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
Import QdH QbJ Qas Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import QgX Q1c QdB Q4Z.
Import QxQ QKN Qab Qac QOs Q2k QL6 Qhi Q4e QAf Qzt Qhq QoJ QcQ Qbl QZ Qae.
Import panLang.
Import QO4 Qbp QdK Qw8 QMR Qag Qbk QZ.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import QaN4 Qavb QEN Qd8 QaY.
Open Scope N_scope.

Import QS8 Qdut QXM QS2 QfB Qik QMw QcP Qa8.
Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_destroy_storage {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->gas_cell u tx 32=Word tab ->
reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->linked_transaction_target u tab) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch (J & Cap) Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QfB.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a [W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold contained_word;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes))by(intros a [W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s /\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte (R & W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval (R & W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End))) Low ltac:(lia) OwnKey G D B Cells).
* intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(unfold gas_cell;rewrite(W _ (or_intror eq_refl));exact Slot).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(registered_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
(Links u v value tab At Field R Eval ltac:(lia)) Tab Arg R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C (Outside a Wa))(W a Wa))].
Qed.
End QcCl.

Module QcWL.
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
Import QdH QbJ Qas Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import QgX Q1c QdB Q4Z.
Import QxQ QKN Qab Qac QOs Q2k QL6 Qhi Q4e QAf Qzt Qhq QoJ QcQ Qbl QZ Qae.
Import panLang.
Import QO4 Qbp QdK Qw8 QMR Qag Qbk QZ.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import QaN4 Qavb QEN Qd8 QaY.
Open Scope N_scope.

Import Qcc0 QaDS Qhu Qcwd Qb05 Qdg QeT Qhv.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).
Local Example undo_control:checked_frame_control journal_leaf restore_table_writer undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table guestAst function_body.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition restore_transaction_operand (body:prog 64)(u:state 64 F):=
exists spec tab,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\
gas_cell u tx(record_offset spec)=Word tab /\has_word u(strlit "t")tab /\linked_transaction_target u tab /\
(body=insert ->exists key value (wide:word64->N->Prop),has_word u(strlit "key")key /\has_word u(strlit "value")value /\
(forall b len,owns b len ->wide b len) /\runtime_tables_owning u bs tx msg fence first wide /\owned_query(record_key_size spec)wide key).
Definition restore_writer_sites:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->
reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->
restore_transaction_operand body u \/ (reg v /\forall a,watch a ->memory v a=memory u a).
Theorem registered_state_restore t ret:
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
restore_writer_sites ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:returning_frame_calls undo en P restore_table_writer).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold restore_table_writer in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L (function_body guestFn_htab_set);auto.
- lookup_merge_table_body L (function_body guestFn_htab_del);auto. }
destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
apply(Lift v (state_frame v)eq_refl).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv & Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec & tab & S & Mut & Slot & Tab & Links & Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key & value & wide & K & V & Inc & Group & Fit & Words).
destruct(registered_transaction_linked_set false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide
(fun b len B=>Inc _ _ (Base _ _ B)) Mu (conj Group(proj2 R)) S Mut Links Slot Fit Words Tab K V Ev)
as(_ & (Gw & C) & Cells).
split;[exact(conj(runtime_table_restriction v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(registered_mutable_delete u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val
(fun b len B=>Base _ _ (or_introl B)) (proj1 R)(proj2 R) S Mut Slot Mu Tab Ev)as(G & C & Cells).
+ intros _ h row H ((_ & Field) & _) Ready;exact(Links _ row H ltac:(congruence) Ready).
+ split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,journal_leaf p=true ->normal_frame undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as <- <-;try exact Iu.
apply(Lift _ (state_frame _)eq_refl);split;[|exact W].
eapply registered_table_heap_frame with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control undo en P (proj1 M)journal_leaf restore_table_writer Calls Assign undo undo_control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End QcWL.

Module QaCU.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QbC QIC Qakv QbQi Qaic QaS8 Qacc QY QU QoJ Qa2b QdB Qhi QaQ QbS Qav Qai Qv5 QQ QG Qcv Qad QJ Qbt Qag Qac Qab Qaa QaY Qaf Qan QdO QbXa Qbk Qa4 QT QN Qaq Qae.
Open Scope N_scope.

Import Qhv QaAr QbXb QYC QDH QU4 Qap Qhu Qbl.
Import alignment.
Import QSK QaJ Qa59 Qdus QaHX QaR Qavb QaN4 QL6 Qas Qd8 QaE QcQ QbG Qaw Qam Qab.
Import QcCl Qaz Qcd QcWL Qad6 QeM QBt Qao.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition code_row_spec:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition creation_replay_sites:=forall q args s ls rt rv z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
restore_writer_sites call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem creation_restore_step:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
creation_replay_sites ->
forall q args s body ls rt r z,reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns ->reg z owns /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(registered_message_frame call (empty_locals call) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(registered_state_restore call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered (Replay q args s ls rt rv z At Here Enter Ev Time R Ne) R Ev Time).
Qed.

Definition creation_publication_with (process:Prop):=
(process /\creation_replay_sites) /\
forall call site hash ptr len,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hash ->has_word site(strlit "h")hash ->aligned 3 hash ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hash(n2w 32)in let wide:=add_interval owns hash top in
w2n hash+32<=w2n top ->heap_ptr_at site top ->
(forall x fin v tab desc,reached set_code_updates site(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->reg x wide ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->linked_transaction_target x tab) /\
(forall x fin v key,reached set_code_updates site(function_body guestFn_modify_state_commit)x ->
has_word x(strlit "addr")key ->owned_query 20 wide key ->
reg x wide ->evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_jset)u ->
gas_cell u tx 16=Word tab ->reg u wide ->evaluate(function_body guestFn_jset,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->linked_transaction_target u tab) /\
(forall u z value,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_destroy_storage)u ->
reg u wide ->evaluate(function_body guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->
forall d last rv tab,reached(function_body guestFn_destroy_storage)u(function_body guestFn_jdel)d ->
gas_cell d tx 32=Word tab ->reg d wide ->evaluate(function_body guestFn_jdel,d)=(Some(panSem.Return rv),last) ->
lower<=clock last ->linked_transaction_target d tab)).

Definition creation_publication_sites:=creation_publication_with
(creation_process_site entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Theorem registered_code_writers:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
creation_journal_names entry log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall (extra:word 64->N->Prop) x fin key v,(forall b n,owns b n ->extra b n) ->
reached creation_body entry(function_body guestFn_get_account)x ->has_word x(strlit "addr")key ->
owned_query 20 extra key ->reg x extra ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->reg fin extra /\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(function_body guestFn_destroy_storage)u ->installed_key_address u) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
watch(msg+n2w 32)%w ->(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
creation_publication_sites ->creation_hashed_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg (key & AtEntry & OwnedKey) ((Process & Replay) & Writers);split.
{ split;[exact Process|].
exact(creation_restore_step M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=add_interval owns hash top).
set(P:=fun x:state 64 F=>reg x wide /\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong & Account).
assert(Address:has_word call(strlit "addr")key).
{ destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold has_word in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt ptr);lia);lia)).
unfold gas_cell in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address. }
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj Init(fun _ _=>eq_refl))).
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys (R & W);split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot (R & Prev) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:linked_transaction_target x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
destruct(registered_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) S Q Tab Key Val R Run)as(Rt & Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b & n & O & Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K (R & Prev) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:has_word x(strlit "addr")key)by(apply K;unfold has_word;rewrite Addr;exact Address).
assert(Keep:reg out wide /\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v (fun b n O=>or_introl O)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln & Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
refine(registered_mutable_commit x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v
(path_mapped _ _ _ _ M To) Name Query (fun b n B=>or_introl(Base b n B)) Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+ intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW).
+ intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) AtU J)as Ju.
refine(registered_destroy_storage u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B)) Room _ Away Scratch Ju Geo Buf0 KeyEnd
(Clear u z rv ClearAt Ru ClearRun ClearTime) Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Writers.
End QaCU.

Module Qa3n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaS8 QdB QaQ QY QoJ QQ QG Qcv QcU QaL QJ Qag Qac Qab Qaa Qaf Qbk QU Qad Qacc QN QT Qae Qayz Qhv QajZ.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem creation_route_nonce_post (s:state 64 F)(Q:state 64 F->Prop):
mapped entry ->has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,state_frame y=state_frame x ->Q x ->Q y) ->
(forall (u z:state 64 F),mapped u ->memory_globals u=memory_globals entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word u(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->
reg u ->marked_creation_target z bs tx msg fence first owns /\reg z) ->
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ _ z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl) ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ) Data Dom Byte Named Execute Rz)as(Key & Reg).
destruct(Qhv.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(QajZ.path_at _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(marked_nonce_call_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame (path_mapped _ _ _ _ M AtMark) AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma forget_nonce_post (Q:state 64 F->Prop):
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End Qa3n.

Module Qa2c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QoJ QxQ Qbvl QKN QL6 QdB QaQ Qhu Qhi Qaw Qam QaR QaJ Qar Qb8 Qbe Qau Qdp QaA QaD Qat Q7C QT QN QG QQ Qab Qac Qaf QU Qas Qbl QY QZ Qad.
Import Qayz QIM QlQ Qacc QcnK QbP QpZ QJ Qag.
Import extra.
Open Scope N_scope.
Theorem mark_creation_target_keeps_query {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(creation_cold_rows en tx fence ->creation_cold_rows t tx fence) /\
(exists key,has_word t(strlit "target")key /\gas_cell t msg 32=Word key) /\creation_key_at_route t bs tx msg fence first owns /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(creation_key_data en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:has_word s(strlit "target")key).
{ apply Named;unfold gas_cell in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:runtime_tables_owning call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(reserved_tables_across_older_frame s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:deployable_key_region call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(runtime_table_restriction call bs tx msg fence first wide (fun b len=>wide b len \/False) ltac:(intros b len [B|[]];exact B) Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(created_mark_registered call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute)as(Account & Final & Keep).
set(out:=set_locals(locals s)fin).
pose proof(registered_message_frame fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
pose proof Group as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Mf & _).
assert(FinalCell:gas_cell out msg 32=Word key).
{ unfold gas_cell;change(memory fin (msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(creation_cold_rows fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(creation_cold_rows s tx fence);destruct Old as(Storage & Row);split.
- apply(carried_storage_before en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(creation_account_row_frame en s tx fence Row Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(runtime_table_restriction out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End Qa2c.

Module Qduu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QW4 QbdC QcwF Qtz QcjY Qfs Qe6 QaB QcwG.
Import Q5o Qb9V Qa8s Qlj Qfd.
Theorem registered_empty_root {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->matched_empty_root s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
k<=99+empty_byte_max /\registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory x a=memory s a).
change(k<=99+empty_byte_max /\P t).
apply(matched_empty_root_driver s t rv k P M Ready Run Work).
- intros x y E (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root (Rx & W).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry & Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body (Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
destruct(registered_catalog_data_words en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys (fun p B=>Words p ltac:(lia)) Re)as(Rz & Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End Qduu.

Module Qbco.
Import QN Qao QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import QeY QG9.
Import Qd3 Qao3 Q7C QQW Qay Qh8 Qa4 Qam QaD QSz Qup QaJ Qar Qbe Qa2 QaH QaR Qa3 Qbd Qe8 Qcr Qp8 QdO QPl QaaA Q3S Qd6 Q5d Qj8 QbL.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member pre_getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma account_read_setter_high {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:
creation_read_root root ->mapped en ->reached root en site x ->calls_here site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
runtime_tables_owning call bs tx msg fence first owns ->scratchStart<=w2n a ->
evaluate(body,call)=(r,z) ->finish_or_error r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call (hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & Bs & Ts & Bl & Tx & W & Group & _) High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Choice & Fields).
refine(reusable_field_setter_high call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & _).
- rewrite Ts in G;injection G as <-.
destruct(row_binding_member call tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call tx 8=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as <-.
destruct(row_binding_member call bs _ old account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call bs 72=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.

Local Example pre_read_plan:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start depth_prepare depth ->
reached depth_prepare depth pre_getter en ->scratch_order cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->
evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z pre_getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_intror eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(depth_witness_order depth x cap (path_code _ _ (proj1 M) _ _ Depth) Order Rw)as(fp & sp & Fp & Sp & Lim).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & _).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site) High Ptr Max Sp ltac:(lia) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;pose proof(proj1 Init)as(top & _ & _ & _ & _ & _ & HMax & Bst & Txf & Fenc & Msf & E & _);lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.
End Qbco.

Module QbRz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaaA QjU QiC Qd6 Qiy QhL QiJ QJN QJ QN QT Qay Qb6 QcM Qcx Qah Qh8.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Example getter_scratch_checker:excludes_site sp_unsafe neutral getter=true /\check_live false getter=true /\directly_safe getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem getter_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->reached getter en after_block_read st ->scratch_order cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order getter en st cap after_block_read account_witness_site witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.

Theorem getter_returns_order {F}(en st:state 64 F) cap rv:
code en=guest_table ->scratch_order cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->scratch_order cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_run getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition getter_names:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))getter_names.
Definition getter_frame_keys:=map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&
keeps_key key getter_member getter)getter_frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem getter_keeps_frame_key {F}(en st:state 64 F)r key:
code en=guest_table ->List.In key getter_frame_keys ->evaluate(getter,en)=(r,st) ->
FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _) getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed & Base).
exact(run_keeps_key key getter_member Closed (getter,en) C Base _ _ Run).
Qed.
End QbRz.

Module Qbku.
Import QN Qao QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import QeY QG9.
Import Qd3 Qao3 Q7C QQW Qay Qh8 Qa4 Qam QaD QSz Qup QaJ Qar Qbe Qa2 QaH QaR Qa3 Qbd Qe8 Qcr Qp8 QdO QPl QaaA Q3S Qd6 Q5d Qj8 QbL.
Import Parameters.
Import Qbco QQX Qev.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qcjn.
Theorem returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->scratch_order(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_introl eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site)
High Ptr Max Sp (proj2 Range) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.

Theorem creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->
reached prologue parent getter en ->scratch_order(w2n a)(globals parent) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin (reached_trans _ _ _ _ _ _ Depth Read)
(fun x At=>prologue_witness_scratch_cap parent x (w2n a)(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth)
Order (reached_trans _ _ _ _ _ _ Read At)) High Run Time Room Sub Addr Operand Init).
Qed.
End Qbku.

Module QXv.
Import QN Qao QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import QeY QG9.
Import Qd3 Qao3 Q7C QQW Qay Qh8 Qa4 Qam QaD QSz Qup QaJ Qar Qbe Qa2 QaH QaR Qa3 Qbd Qe8 Qcr Qp8 QdO QPl QaaA Q3S Qd6 Q5d Qj8 QbL.
Import Parameters.
Import Qbco QQX Qev.
Import QbRz Qbku QGm QqV Qcu QdN QaK Qac Qaq.
Theorem registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
frame_record ev ->w2n rec+104<=w2n ev ->startup_stack en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
startup_stack mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:scratch_order(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>getter_keeps_frame_key en mid _ key Ce I Run).
split;[unfold active_child in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(placed_stack_from_fields en mid ev Stack).
+ intros a Field;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap Field))as Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) _ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _ (proj1 Fr) Above).
+ destruct(getter_returns_order en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End QXv.

Module Qduv.
Import QN Qao QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import QeY QG9.
Import Qd3 Qao3 Q7C QQW Qay Qh8 Qa4 Qam QaD QSz Qup QaJ Qar Qbe Qa2 QaH QaR Qa3 Qbd Qe8 Qcr Qp8 QdO QPl QaaA Q3S Qd6 Q5d Qj8 QbL.
Import Parameters.
Import Qbco QQX Qev.
Import QbRz Qbku QGm QqV Qcu QdN QaK Qac Qaq.
Import QXv RegisteredStackPhrase.
Theorem initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) root site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
forall en mid val key ev rec origin,reached root site getter en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed (R & St & W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1 & W1).
pose proof(registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End Qduv.

Module Qap4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QGS QKw QI7 QbS QU QJ QQ QaF Qbf QaS QZ Qaq Qcu Qaa Qbt QaP Qdy QY QeQ QPJ QaU.
Import QaK Qac QN QT Qab Qak Qck Qao.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_preparation_height input ctxt s0 k s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->active_child s child ->
gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k _ _ op(strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
destruct(frame_open_stack_and_output op z parent (n2w 0) msg ret (path_mapped _ _ _ _ M Open) Em Ev Cur K Arg Run)
as(fp & sp & fr & rec & base & _ & _ & _ & Named & _ & _ & _ & _ & _ & _ & Height & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Named in Active.
injection Active as <-;change(gas_cell(state_frame s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End Qap4.

Module RegisteredDispatchFrame.
Import Qa4.
Import QbO Qpo QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeI QdB QW4 QaU Qbf Qaq QQ Qcu Qlj Q2l Q2m QG7 Qql Q2z Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZe Qaln QG QJ Qab QaQ Qhi QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qea Qel QdV QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvw Qee QXE Qej QaU Qe6 Qp8.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_dispatch_frame s t op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->observe z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply registered_stack_frame with (s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz) & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys (fun p B=>Wu p ltac:(lia)) R)as(R1 & W1).
eapply registered_stack_frame with (s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.

Module Qduw.
Import panLang.
Import QU QN.
Import QT QmR Qao Qa4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeI QdB QW4 QaU Qbf Qaq QQ Qcu Qlj Q2l Q2m QG7 Qql Q2z Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZe Qaln QG QJ Qab QaQ Qhi QaH Qby.
Open Scope N_scope.
Import Qa8s Qw3 Qea Qel QdV QZ QbC Qag.
Import RegisteredStackPhrase QaF QaO Qvw Qee QXE Qej QaU Qe6 Qp8.
Import RegisteredDispatchFrame QaXX QEx Qalb QbPb QbO QJ Qaf.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_balance_dispatch s t current target:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->gas_cell s ev 112=Word current ->gas_cell s current 32=Word target ->
(forall x u v,reached frame_dispatch_call s (function_body guestFn_get_account)x ->
has_word x(strlit "addr")target ->observe x ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t (n2w 71) (proj1 M) (reached_root _ _) Fetch Call)as At.
set(en:=dispatch_entry s(n2w 71))in *.
eapply registered_dispatch_frame;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct balance_route as(cost & Route).
pose proof(selected_opcode_reached frame_dispatch_call s en (n2w 71) eq_refl dispatcher cost _ Route At)as Leaf.
eapply(nullary_dispatch_frame en fin (n2w 71) selfbalance_name (function_body guestFn_op_selfbalance) r observe
(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route) balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached frame_dispatch_call s(function_body guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists [];auto. }
eapply(selfbalance_body_preserves _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x (_ & St & _);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros; eapply registered_stack_phrase;eassumption.
- eapply registered_stack_frame with (s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End Qduw.

Module Qdux.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QeI QdB QW4 QaU Qbf Qaq QQ Qcu Qlj Q2l Q2m QG7 Qql Q2z Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import QaZe Qaln QG QJ Qab QaQ Qhi QaH Qby.
Open Scope N_scope.
Theorem registered_blob_dispatch {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped initial ->reached QG.entry_call initial frame_dispatch_call a ->
blob_words_above initial (w2n pl) ->owns (n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x /\w2n x+8<=w2n packet) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 74)) ->driver_stack_placed a ->
evaluate(frame_dispatch_call,a)=(None,b) ->
registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall x,watch x ->memory b x=memory a x) /\driver_stack_placed b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch (ev & rec & Fr & Small & Gap & Stack) Call Reg.
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(blob_interval_dispatch initial a b ev rec (w2n pl) M Site Words ltac:(lia) Fetch Fr Small Gap Stack Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- refine(registered_heap_above a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n pl)
(path_mapped _ _ _ _ M Site) Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L & Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End Qdux.

Module Qduy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QjL QbVs QMN Q1U QW4 QQ QY Qac Qaq QIq.

Open Scope N_scope.

Theorem registered_finish_catch {F}(s t:state 64 F) exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->exception_packet_frame s ->
FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (ev & rec & Empty & Ev & Cur & Fr & Low & Gap) Err Call.
destruct(finish_catch_body s t exn (proj1 M) Err Call)as(err & ls & u & rv & _ & Arg & Body & End).
destruct(exception_scratch_frame (set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys & Words).
refine(scratch_registered_step child_catch s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal (@globals 64 F) End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Words a Bound).
Qed.
End Qduy.

Module QcCm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QbS Q21 QZe QRL QJm Qb5 QbH Qf2 Qkx QkK QdO QGD QW4 Q1U QIq Qqo Qab Qan Qbt QbC QqV Qbg.

Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import extra.
Import Q26 QZY.
Local Definition other_names f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||
bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match classify_finish f with finish_other=>other_names f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma all_other_names f:finish_allow f=true ->classify_finish f=finish_other ->other_names f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change (match classify_finish f with finish_other=>other_names f|_=>true end=true) in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Definition restore_steps(root:prog 64)(start:state 64 F) lower :=
forall q args s body ls rt r z,reached root start q s ->calls_here q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.

Definition live_merge_layout(x call:state 64 F)parent:=
exists child hp,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\heap_ptr_at call hp /\
live_merge_input x call bs tx msg dir hp parent owns watch.
Definition other_finish_site(x call z:state 64 F) f (args:list(exp 64)) lower (r:option(result 64)) :=
if bool_decide(f=strlit "set_retdata") then
reg call ->exists ev,active_child x ev /\frame_record ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "state_restore") then True
else if bool_decide(f=strlit "create_finish") then reg call ->
(exists child,active_child call child /\frame_record child) /\
(forall ret,r=Some(panSem.Return ret) ->child_deposit_publications call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->
reg call ->access_rollback_layout call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success") then reg call ->
exists parent,active_child call parent /\frame_record parent /\
(~empty_merge_input call parent ->~live_merge_layout x call parent ->collection_layouts bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)
else True.

Definition child_finish_sites(en:state 64 F) lower :=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qc2.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->classify_finish f<>finish_free ->
match classify_finish f with finish_other=>other_finish_site x call z f args lower r |_=>reg call ->finish_layout x f args end) /\
(forall de dv x r z,return_store(panLang.Store de dv)=true ->reached Qc2.finish_body en(panLang.Store de dv)x ->
evaluate(panLang.Store de dv,x)=(r,z) ->launch_flow r ->lower<=clock z ->reg x ->
exists ev,active_child x ev /\frame_record ev).

Theorem registered_child_finish(initial en z:state 64 F) r lower:
mapped initial ->reached QG.entry_call initial Qc2.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->restore_steps Qc2.finish_body en lower ->child_finish_sites en lower ->
evaluate(Qc2.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore (Calls & Stores) Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x /\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx & W);destruct(S Rx)as(Ry & Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qc2.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:preserves_phrase Qc2.finish_body en P Qc2.finish_body).
{ refine(finish_child_effects Qc2.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out (Time _ _ _ _ At E)(proj1(Get x Px)))as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- right;specialize(Site ltac:(discriminate));unfold other_finish_site in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End (Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+ apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child & Active & Placed) & Publish).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(registered_child_deposit (set_locals ls(dec_clock x)) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End (Time _ _ _ _ Inside Body) AtCall).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(all_other_names f Pick Kind)as Name;unfold other_names in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent & Active & Placed & Writes).
destruct(classic(empty_merge_input (set_locals ls(dec_clock x)) parent))as[Empty|Nonempty].
- destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(proj1(empty_registered_merge (set_locals ls(dec_clock x)) y parent rv Mx Active Placed Empty Body)) Body).
- assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(live_merge_layout x (set_locals ls(dec_clock x)) parent))as[Live|Remaining].
+ destruct Live as(child & hp & Name & Gap & Ptr & Geometry).
destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
pose proof(reached_success_body initial x site args body ls rt M0 (reached_trans _ _ _ _ _ _ Root At) Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(registered_live_merge x (set_locals ls(dec_clock x)) bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post & Words & Capacity);exact(conj Post Words).
+ exact(registered_success_merge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter
(collection_sites_from_layout bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach (Writes Nonempty Remaining)) Body End (Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x y (strlit "rollback_child_access") args body ls rt o (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(matched_access_frame (set_locals ls(dec_clock x)) y child rv Mx Ch Ac St Body) Body).
* intros AtCall;exact(registered_access_rollback (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx (Site Different AtCall) Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(QbKM.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(scratch_registered_step body (set_locals ls(dec_clock x)) y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl))) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcCm.

Module QcWM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbVs Q1U QW4 Qhi QaQ QdB Qaa QaU Qbf QbO QaF QaO Qhp Qee QJ Qac Qag Qa4 Qaq QQ QG QU.
Open Scope N_scope.

Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition registered_opcode_leaf(s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
forall steps leaf,dispatch_route(w2w byte)dispatcher=Some(steps,Some leaf) ->
forall res z,evaluate(leaf,entry)=(res,z) ->finish_or_error res ->lower<=clock z ->reg entry ->
reg z /\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->exception_packet_frame z).

Theorem selected_registered_dispatch(s t:state 64 F)(byte:word 8) lower:
eval s frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_opcode_leaf s byte lower ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=dispatch_entry s(w2w byte))in *.
assert(In:List.In(N.to_nat(w2n byte))opcode_bytes)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold route_ceiling in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(dispatch_route (w2w byte) dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(dispatch_route_sound _ _ _ R en (eq_refl:has_word en(strlit "op")(w2w byte)))as(_ & Route & _).
assert(Re:reg en)by exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w byte) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End & Words & _).
split;[exact(registered_message_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz & Words & Layout).
destruct(Layout exn eq_refl)as(ev & rec & Empty & Ev & Cur & Fr & Low & Gap).
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(e:=set_locals ls(dec_clock caught))in *.
pose proof(exception_scratch_frame e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(registered_message_frame z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(scratch_registered_step _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru & Older).
split;[exact(registered_message_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End QcWM.

Module QcWN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjL QpT Qg1 Qmt Qu4 Qa0 Qbf QU QaS Qc5 QQ QDI QT QN Qec QF8 QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qg1.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Tail);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Tail)as(ep & Epi & Choose);exists ep;split;[exact Epi|].
unfold choose_child in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End QcWN.

Module QqS.
Import RegisteredStackPhrase Qduw QcQ Qcu.
Import Qdux Qaln.
Import QCx QbD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca QbA Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qea Qaq QZ Qab Qmk Qc5 Qbf QiO QaB QDJ Qag QbO QdV.
Import Parameters.
Import QC8 Qg1 Qrk Qmt Qaa QjL Qu4 Qa0 QpT Qec QF8 QDI QsI Qaj.
Import QZV Qok Qah.
Import Qem QaT Qc2 Qa4 QAS QKb.
Import QdB Qhi QaQ Qbk Qad Qae QaY.
Import QW4 Q1U Qduy QcCm QbVs QcWM QeI Qa8s QSg QbdC.
Import QaHW QRL QbS.
Lemma done_epilogue_site {F}(s:state 64 F):
has_word s(strlit "done")(n2w 1) ->reached frame_finish_select s Qg1.epilogue_call s.
Proof.
intros Done.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import QcWN.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qg1.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof. apply QcWN.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition driver_finish_writers(s:state 64 F) lower :=
(forall en res z,reached frame_finish_select s Qc2.finish_body en ->finish_or_error res ->
evaluate(Qc2.finish_body,en)=(res,z) ->lower<=clock z ->
child_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->reg h ->finish_exception_layout h).

Definition balance_target_owned(a:state 64 F):=forall ev,active_child a ev ->
exists current target,w2n current+40<=scratchStart /\gas_cell a ev 112=Word current /\
gas_cell a current 32=Word target /\owned_query 20 owns target.
Definition driver_getter_observation(s:state 64 F) lower:=forall en mid val key ev rec origin,
reached driver s (function_body guestFn_get_account) en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.

Definition registered_driver_sites(s:state 64 F) lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->
forall ep,evaluate(Qg1.epilogue_call,a)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->reg a ->driver_stack_placed a ->driver_finish_writers a lower /\
(has_word b(strlit "go")(n2w 0) \/driver_stack_placed b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
~priced_stack_at a op ->w2n op<>74 ->(w2n op=71 ->~balance_target_owned a) ->memory_globals a<>memory_globals s ->(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\
(cell_nat a ev 16=0 ->w2n op=71)) ->reg a ->driver_stack_placed a ->
registered_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower /\driver_stack_placed b).

Theorem registered_driver_from_sites(initial s t:state 64 F) rv lower:
mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
blob_words_above initial (w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->driver_getter_observation s lower ->balance_target_owned s ->(forall ev,active_child s ev ->cell_nat s ev 16=0) ->driver_stack_placed s ->restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->registered_driver_sites s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore (Finish & Dispatch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(placed_catalog_driver_return s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & warm & H & Al & Max & _) & _) & _);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(registered_catalog_dispatch_words x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ M At) H Owned Room Before Ex Keys Words).
- intros a b At Done E Time (Ga & Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qg1.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y /\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(epilogue_restore_frame a ep Q lower (proj1 Ma) _ _ Epi TimeEp (conj Ra(fun _ _=>eq_refl))).
+ intros x y Same (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+ intros q args x body ls rt v z Visit Here Enter call Eval Tz (Rc & W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ (done_epilogue_site a Done)Visit))as Hit.
destruct(Restore q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz Rc)as(Rz & Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep & Epi & [Exit|(Kind & Arm)]).
{ split;[|left;exact(root_finish_clears_go ep b Exit)].
apply(Pass ep b(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b (mapped_preserved _ _ _ _ Epi Ma) Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm (proj1 Ga) Sa)as((Child & Handler) & Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev & rec & Fr & Low & Gap & Ev & Cur & Empty & _);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(registered_finish_select _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time (conj (fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(registered_child_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0 (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (reached_global_word _ _ _ _ _ Here EmptyA) Owned Room Before (fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ) Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(registered_finish_catch h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ Ma Here) Owned Room Before (finish_exception_packet h (reached_global_word _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh)) Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time (Ga & Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(registered_blob_dispatch initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0 (reached_trans _ _ _ _ _ _ Root At) Blob Prefix Owned PlLow Floor Arr (fun x X=>conj(WatchLow x X)(Before x X))
Fetch Sa E (proj1 Ga))as(Rb & W & Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71 /\balance_target_owned a))as[(Byte & Identified)|Missing].
{ destruct Sa as(ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(registered_balance_dispatch a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target (path_mapped _ _ _ _ M At) Fr Small Gap Owned Room Before Fetch Fit Link Field
(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a (reached_trans _ _ _ _ _ _ At Here) Fr Gap Body
ltac:(pose proof(reached_return_time _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T)) Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl))) E)as(Rb & Sb & W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:memory_globals a<>memory_globals s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,active_child a ev ->active_child s ev)by(unfold active_child;now rewrite Gl).
destruct Sa as(ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto) Changed Operands (proj1 Ga) Sa)as(Leaf & Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(selected_registered_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch (path_mapped _ _ _ _ M At) Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End QqS.

Module Qb4g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpZ QX9 QaQ QgX QrN Qby QQ QN QT Qjy Qyu QJq QfC Qaq QZ QbL Qam.
Open Scope N_scope.

Import QdB Qag.
Import QaVz Qac QaY Qbt Qan QdO QJ Qaf Qaa QeK QeM Qao Qab Qad Qae QU.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem registered_transfer_with_invariant {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word 64->Prop) (Q:state 64 F->Prop) lower ret:
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->
mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->
lower<=clock v ->reg u ->Q u ->reg v /\Q v /\forall a,watch a ->memory v a=memory u a) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\Q t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x /\Q x /\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y /\P y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & ((Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu (Ru & Qu & Words) Frame High Names Ix;split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0 & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg & Q0 & W).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia) Reg Q0)as(End & Qend & Move).
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(returning_transfer_observed en t R ret M (Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl)))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Qb4g.

Module QbHZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab Qev QWb Qag Qaf Qan QJ QN.

Import QOv QjT.
Local Opaque evaluate guest_table.
Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.


Local Lemma successful_load_domain {F}(s:state 64 F)msg off value:
has_word s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->
memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.

Theorem returning_transfer_fields {F}(p x:state 64 F)q args body ls rt ev msg from dst:
mapped p ->reached prologue p q x ->calls_here q(strlit "move_ether")args ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->gas_cell p ev 112=Word msg ->
gas_cell p msg 16=Word from ->gas_cell p msg 32=Word dst ->
entry_call x(strlit "move_ether")args body ls rt ->
body=function_body guestFn_move_ether /\has_word(set_locals ls(dec_clock x))(strlit "sender")from /\
has_word(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(prologue_move_message p x q _ msg (proj1 M) At Here (prologue_loads_message _ _ _ Ev Dom Link))as Named.
pose proof(prologue_move_operands p x q args (proj1 M) At Here)as Eq;subst args.
destruct prologue_move_decl as(amount & Decl).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w & _ & S & _).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w' & _ & T & _).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(prologue_transfer_addresses p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(successful_load_domain x msg 16 w Named S)) Src
ltac:(rewrite D;exact(successful_load_domain x msg 32 w' Named T)) Dst Enter)as(B & _ & H).
exact(conj B H).
Qed.
End QbHZ.

Module QZM.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaAr QaY Qv5 QbS Qav Q7C QQW QNc QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxQ Q2k QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN Q4d QG9 QeY Qbt.
Import Qafe QO4 QKN Qar QaX.
Local Opaque evaluate guest_table guestAst.
Lemma regular_rows_older {F}(s t:state 64 F)bs tx msg fence first owns h:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s h ->
commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
storage_before t tx fence /\creation_account_row t tx h.
Proof.
intros R Low Ptr (Storage & bound & Hb & Acct) Dom Byte Ts Keep.
pose proof R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
- refine(carried_storage_before s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(carried_account_at s t bs tx msg fence first owns h R Low ltac:(lia) Acct Dom Byte Keep).
Qed.

Lemma raise_account_row {F}(s:state 64 F)tx h top:
creation_account_row s tx h ->w2n h<=w2n top ->creation_account_row s tx top.
Proof.
intros(r & Slot & L & Wd & Wide & Live) Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(table_contents_frame s s h top _ _ _ (table_lanes r) _ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma commit_rows_heap_frame {F}(s z:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(regular_rows_older s z bs tx msg fence first owns h R Protect (table_heap_before _ _ _ _ Frame) Q
(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0 & Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(raise_account_row z tx h top Acct (proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.

Theorem regular_account_read (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>commit_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R (S & h & Ptr & A).
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End QZM.

Module QbRA.
Import Qbd.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Import QZM QEN QO4 Qao3 Qb4g QSK QcCl QUI Qw8 QaGT Qd8 QaE Qaz QY Qavb QfB QN.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.
Theorem initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) (high:word64->Prop) en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->
has_word u(strlit "addr")key ->owned_query 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
forall a,high a ->memory v a=memory u a) ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\(commit_rows t tx fence /\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch (fun s=>commit_rows s tx fence /\forall a,high a ->memory s a=memory en a) lower ret
ltac:(intros s z h top _ R Frame Upper (C & W);split;[exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 R) Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])
Me (conj InitialRows(fun _ _=>eq_refl)) Init (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) _ Run Cut).
intros b u v value [->| ->] At Body Time Reg (Rows & Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root At) Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O (reached_trans _ _ _ _ _ _ Root At) Body Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & Bt & Tf & Fm & Mf & End & _).
change(w2n h<=scratchStart)in Max;lia. }
destruct(registered_regular_commit_cells u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value
(path_mapped _ _ _ _ Me At) Addr Operand Sub Room
(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)
ltac:(intros a [W|A];[exact(Away a W)|pose proof(High a A);lia]) BL ltac:(lia) ltac:(lia) ltac:(lia) Ju Cap Reg Rows Body)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QbRA.

Module QbpM.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QiC Qhb QT Qay QaV QbX Qkr Qbc QcH QQ QaS QgY Qai Qdy Qac Qag Qaf Qan QJ Qck Qco QbN QN QG Qit Qax.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition startup_name (f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark (p:prog 64) :=
match p with Dec k _ _ (Dec d _ _ (Seq(Call _ f _) _)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := discard_named(strlit "frame_start")p.
Definition child_start_tail_mark (p:prog 64) :=
match p with
| Seq a (panLang.Return(Const w))=>discard_named(strlit "frame_start")a && bool_decide(w=n2w 0)
| _=>false end.
Local Definition startup_tail_mark p := at_start_tail p || child_start_tail_mark p.

Local Example startup_origins_checked:
origins_checked startup_body_mark no_origin startup_name /\
origins_checked startup_call_mark startup_tail_mark no_origin /\
excludes_site(disallowed_parent startup_body_mark no_origin)(fun _=>true)QG.entry_call=true /\
excludes_site(disallowed_parent startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true /\
startup_body_mark QG.entry_call=false /\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition invokes_startup (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.

Local Example only_startup_call:
List.forallb startup_call_mark(guest_sites invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example startup_body_checked:startup_body_mark start_body=true.
Proof. reflexivity. Qed.

Local Lemma child_start_tail_exact p:
child_start_tail_mark p=true ->p=Qhb.start_frame_call.
Proof.
unfold child_start_tail_mark;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply discard_named_exact in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Opaque guest_table evaluate.

Theorem frame_start_caller_tail {F}(start entry:state 64 F):
code start=guest_table ->reached QG.entry_call start start_body entry ->
exists caller, state_frame entry=state_frame caller /\
(reached QG.entry_call start process_launch_tail caller \/
reached QG.entry_call start Qhb.start_frame_call caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply discard_named_exact in Exact.
change(p=start_call)in Exact;subst p.
destruct(reached_incoming _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply start_tail_exact in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call driver_tail)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qhb.start_frame_call in InTail.
inversion InTail;subst;exact Path.
Qed.

Local Example startup_arena_observed:
forallb(excluded_entry startup_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry startup_body_mark init_only)(functions guestAst)=true /\
excludes_site startup_body_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_frame_start_arenas {F}(start entry:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start start_body entry ->lower<=clock entry ->guest_arenas entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A & I & M).
exact(paired_source_arena startup_body_mark start entry start_body lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity) ltac:(intros;reflexivity)
Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End QbpM.

Module Qcc1.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qdb Qlv QcM Qaf Qan QJ Qaa QN Qa9 QG.

Open Scope N_scope.

Local Definition mentions mark p:=List.existsb mark(Qdb.callees p).






Local Opaque guest_table.






Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named (k f:funname):=bool_decide(f=k).
End Qcc1.

Module QbDh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbBy Qb7 QkI Qhb QT Qah Qd6 Qav Qaq QbpM Qbu Qak QaP Qlv Qdz QaZ QQ Qj8 QWK Qai Qmq Qcc1 Qaf QfE Qan QJ Qac Qag QmB Qaa Qck Qco QN QG QoS Qao Qau QbH Qax QjY Qnf QuU.

Open Scope N_scope.

Local Abbreviation child_body := (function_body guestFn_start_child).
Local Definition child_start_edges :=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.

Local Example child_start_route_checked:
unique_route child_start_edges child_start_tail_mark child_body Qhb.start_frame_call /\
spine_check child_start_edges child_start_tail_mark frame_start_mark child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition child_preparation := before_mark frame_start_mark after_open.
Local Definition child_prep_callee(f:funname):=bool_decide(f=strlit "state_snapshot").

Local Definition order_keys:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].

Local Example child_prep_keeps_order_keys:
List.forallb (fun k=>List.forallb(entry_ok k child_prep_callee)(functions guestAst) &&
keeps_key k child_prep_callee child_preparation) order_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma child_setup_globals {F}(en caller:state 64 F):
code en=guest_table ->resume_path caller after_open en ->
forall key,List.In key order_keys ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(before_mark_state _ _ _ _ _ Path)as(finish & Run & Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table & Kept).
rewrite <-(f_equal snd Same:globals finish=globals caller).
exact(run_keeps_key key child_prep_callee Table (child_preparation,en)Code Kept _ _ Run).
Qed.

Local Lemma reached_child_start_record_order {F}(start caller:state 64 F):
code start=guest_table ->
reached QG.entry_call start Qhb.start_frame_call caller ->
ordered_record_globals(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route & Stops).
destruct(recover_route _ _ _ _ _ _ Route Code At)as(en & Origin & Follow).
pose proof(path_code _ _ Code _ _ Origin)as Ce.
pose proof(lexical_prefix _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(resume_path caller (Dec(strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude))en)in Path.
pose proof(word_path_decl frame_start_mark frame_start_leaf caller en (strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(follow_sequence frame_start_mark frame_start_leaf caller _ child_prelude child_after_prelude
eq_refl Enter)as(checked & Prefix & Rest).
destruct(follow_sequence frame_start_mark frame_start_leaf caller checked child_depth_check _
eq_refl Rest)as(guarded & Guard & Tail).
pose proof(skip_resume_path caller guarded _ Tail)as Before.
destruct(follow_sequence frame_start_mark frame_start_leaf caller guarded open_child_call after_open
eq_refl Before)as(setup & Open & After).
assert(Cguard:code guarded=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(ordinary_call_exit _ _ guarded setup None Open Logic.I)
as(vs & body & ls & rt & value & out & Args & Lookup & Run & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cguard frame_open_lookup Lookup)as ->.
pose proof(frame_open_record_order (set_locals ls(dec_clock guarded))out value Cguard Run)as(_ & rec & Current & Order).
set(z:=set_locals(locals guarded)out)in *.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(child_setup_globals z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp & sp & Fp & Sp & Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+ rewrite K;[exact Sp|right;right;left;reflexivity].
+ exact Le.
Qed.







Local Transparent guest_table.
End QbDh.

Module Qduz.
Import QRF.
Import Qan Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaj2 Q3t Qo9 Qpm Qev QG Qaf QJ Qa9 QB0 QaV Qrw Qah Qaa QjT QQ QT QN Qaq.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import QbP0 QsH Qb11 QaGa Qbp Qgt Qag QkK Qat Qac Qau QaA Qpy QaF QaO QbjL QaK Qo9 QaWD Qay Qjr Qce Qcx QbR Qgg QaCH QgU QaN QbCe QbGI.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma emitter_return_append {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x /\
QJ.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root emitter en) Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls sh Look (set_locals ls(dec_clock en)) z _ (proj1 M) Reader)as Read.
destruct(seq_some _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[function_body guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact(f_equal(fun o=>fst o) Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(returned_tail_with_frame _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(returning_sequence log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply return_zero_state in End;subst fin.
destruct(source_work_total statement_steps log_site x)as(cost & Work).
destruct(discard_returned_grade _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.

Import QZ QY QU Qad Qae Qcn.
Local Example heap_checks:forallb(excluded_entry append_arena_observer writer_family)(functions guestAst)=true /\
check_marks [] emitter=true /\writes_other_heap emitter=true /\excludes_site mem_init_mark after_memory_init emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_transfer_log_vector input ctxt s0 k en t parent cursor hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->frame_record parent ->active_child en parent ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->fresh_logs_above en parent cursor ->scratchStart<=w2n cursor ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->scratch_log_vector_from t parent (w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- exact(scratch_vector_same en t parent _ Same (fresh_scratch_log_vector en parent cursor Lower Fresh)).
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(emitter_append_live input ctxt s0 k en x log_site log_args parent cursor D (proj1 M) Enter Fr Fresh Lower At (conj eq_refl eq_refl))
as(l & data & Lo & Bounds & End & Field & Data & Count & Cap).
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
destruct(append_spare_scratch_vector (set_locals ls(dec_clock x)) z parent l data 0 4 h entry v
(path_mapped _ _ _ _ Me At) Fr Ptr (proj2 Bound) Field (conj Data(conj Count Cap)) ltac:(lia) ltac:(lia) Bounds End Name Log Ex)
as(_ & Scratch).
apply(scratch_vector_same z t parent _ Same);exact(scratch_vector_weaken z parent (w2n data) (w2n cursor+1) ltac:(lia) Scratch).
Qed.
End Qduz.

Module QcCn.
Import Qah.
Import QdO Qaj Qac Qao Qco Qae Qaq QaA.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Q0S QQW.
Import Qao3 Qb4g QSK QcCl QUI Qw8 QaGT Qd8 QaE Qaz QY Qavb QfB QN.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qbd QWb Qbg QpZ QbHZ QbRA QZM QO4 QaWD Qo9 Qpm QbhF QbGK QOv QeK QaC Qa4 Qhi QOX Qaq Qev Qof QaS QZ QbL Qad QbA QW4 QeM QaK Q3t.
Import QQm QSB Qbku QbpM QbDh Qd6 QpK Qj8 QoS.
Import Parameters.
Import QbP0 Qduz.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Opaque guest_table evaluate guestAst.
Local Example emitter_decl: FLOOKUP guest_table(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:evm_quiet_fn(strlit "move_ether")=true /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QIx QE2 QUH.

Theorem creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst) ->
active_child s child ->frame_record child ->gas_cell s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s move en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->message_sender_region s bs tx msg fence first ->
creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns (fun w=>watch w \/w2n child<=w2n w) s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered (dst & Target & QD) Active Fr Link Away Geo Journal (rec & Cur & Low & Gap & FreshS) RowsStart (from & extra & FromS & FromQuery & GroupS)
p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Frame).
assert(LinkP:gas_cell p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p (Seq prologue_prefix prologue_dispatch)(prologue_entry p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p prologue_prefix(prologue_entry p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:runtime_tables_owning p bs tx msg fence first extra)by exact(runtime_tables_frame s p bs tx msg fence first extra Frame GroupS).
pose proof(combine_runtime_regions p bs tx msg fence first owns extra (proj1 RegP) Extra)as Group.
assert(QF:owned_query 20 wide from).
{ destruct FromQuery as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:gas_cell p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->scratch_order(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal (@globals _ _) Frame:globals p=globals s).
destruct(frame_start_caller_tail start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:ordered_record_globals(globals s)).
{ change(ordered_record_globals(globals(state_frame s)));rewrite Same;destruct Path as[R|Ch].
- exact(timed_prepared_scratch_cap start caller(proj1 M)R).
- exact(QbDh.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(state_frame p)tx fence);now rewrite Frame).
assert(Dst:gas_cell p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Target)).
destruct(returning_transfer_fields p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj1 transfer_quiet) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp (conj Group(proj2 RegP))
(or_introl(Sub _ _ (or_intror(conj eq_refl eq_refl)))) Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(commit_rows_heap_frame p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr & Cat);split;[exact(runtime_table_restriction st bs tx msg fence first wide owns (fun b len O=>or_introl O) Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence /\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)
by(destruct B as(Rz & (_ & Hi) & Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Range
(fun b len B=>or_introl(Sub b len B)) _ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia) _ RowsEn Full Run Cut).
+ intros a W;destruct(Covered a W)as(b & len & R & Fit);exists b,len;exact(conj(or_introl R)Fit).
+ destruct QD as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_introl R)Cell)].
+ intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(reached_trans _ _ _ _ _ _ At Read)(Order a Later) ltac:(unfold high in Later;lia) Body Time Room (fun b len B=>or_introl(Sub b len B)) Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(registered_message_frame x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold creation_transfer_call in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz & Above & W);split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|apply Above;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia]].
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
apply(fresh_scratch_log_vector z child (rec+n2w 103)%w Low).
apply(fresh_log_fields_memory_frame p z child (rec+n2w 103)%w Fr).
* change(fresh_logs_above(state_frame p)child(rec+n2w 103)%w);now rewrite Frame.
* intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(prologue_move_memory p x site args (proj1 Mp) Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj2 transfer_quiet) Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:fresh_logs_above p child floorA)by(change(fresh_logs_above(state_frame p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->calls_here q(strlit "emit_transfer_log")actual ->
fresh_logs_above u child floorA).
{ intros q u actual Path H;apply(fresh_log_fields_memory_frame p u child floorA Fr Fresh);intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(initialized_emitter_log input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr (AtEmitter site x args Caller Here) Low Re (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) Run)as(Rz & W).
split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|]].
exact(creation_emitter_record input ctxt s0 k p site x args _ ls rt child floorA w D (proj1 M) Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
destruct(proj1 Re)as(h & os & fs & warm & Ptr & _ & Max & _).
refine(initialized_transfer_log_vector input ctxt s0 k en z child floorA h value D M
(reached_trans _ _ _ _ _ _ Rp At) Fr _ Ptr Max (AtEmitter site x args Caller Here) Low Run).
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 Qrw.closed_active_frame) _ _ _ _ (proj1 Mp)
(proj1 Qrw.prologue_keeps_active) At)) Ap).
Qed.
End QcCn.

Module QaMN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbi QaQ QdI Qep QaAO Qar Qam Qbk Qad Qbj Qa2 Qn9 Qcw Qdu Qdf QhU QHL Qjd Qab QZ QQ QG QU QaH Qbe QaD Qae QaX QkL QiP Qby QY QbK Qaw Qb8 Qbd QaR Qcq Qa3 QaJ Qbw QaG QjX Qds.
Open Scope N_scope.

Theorem runtime_message_field_frame {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h & old & fresh & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold heap_ptr_at in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,segment_apart b k msg 176 ->contained_word b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S [L U] E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold segment_apart;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:reusable_instance_group t top owns((old++fresh)++ws0)).
{ apply(runtime_group_data_frame s t hp top _ _ Gr (proj1 Span) Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QaMN.

Module QduA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhE Qc7 QaK Qavy Qao Qaj QaI QaC QaG QaA Qau QoP QJ Qaf QeT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qazg Qazw Qcm Qae Qad Qab QGs QaW QfH.
Import Qazh QaFC Qqo QuV Qd3 Qajx Qad6 QaB9 ProtectedGlobal Qah QaMN QdB QgX Qai QG Qaa Qac Qbk.
Lemma cleanup_reservoir_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & Written & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.

Theorem matched_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
pose proof(f_equal (@memory _ _) Frame:memory u=memory h)as Mem.
intros a Low;rewrite <-Mem;apply(cleanup_reservoir_word u t child msg bank err rv a (mapped_preserved _ _ _ _ Call Mh) Fr).
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.

Import QaQ Qaw Qby.
Theorem registered_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(matched_reservoir_handler start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys & Words).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp (path_mapped _ _ _ _ M At) Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QduA.

Module Qbgb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qan Qaj Qab QT QN Qau QeK Qa4 QbC Qcz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qe8 QrY QOO QFp Qdp Qbm QbN QaNd QSR Qaa QU Qao Qah ProtectedGlobal QaW Qba.
Import Qbc QiQ Qbn QzO Qbh Qc0 QtL Qe2 QGr Q3o Qu1 Qrv Q2e Qay QKS QaM Qbq QZ QaI QY QoU QzI QaK.
Import Q6j.
Import QaD Qac QAB Qh0.
Local Example create_arm_exits: never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.

Theorem finished_creation_preparation {F} raised root(start en t:state 64 F) child msg ret:
reached root start dispatch_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
gas_cell en msg 24=Word(n2w 0) ->
evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists s last,reached root start create_arm s /\has_word s(strlit "msg")msg /\
state_frame s=state_frame en /\state_frame t=state_frame last /\
evaluate(create_arm,s)=(preparation_outcome raised ret,last).
Proof.
intros At Ev (Dom & Link) Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(v & last & Read & Tail & Exit).
rewrite(frame_slot_read en child 112 msg Ev Dom Link)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(R:reached root start dispatch_tail s).
{ eapply reached_child;[exact At|apply dec_run;[exact(frame_slot_read en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Zero in T;injection T as <-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try (destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run route_guard create_arm panLang.Skip s (n2w 1) G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+ now inversion Tail.
+ exact(False_rect _(never_normal_sound _ create_arm_exits _ _ E)).
Qed.

Import QpB QbP.
Import extra.
Definition after_creation_read:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre") One(strlit "get_pre_state_account")[recipient_load]after_creation_read.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP guest_table(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(function_body guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm after_creation_read function_body.
Theorem finished_creation_read {F} raised root(start s t:state 64 F) msg key ret:
reached root start create_arm s ->code s=guest_table ->has_word s(strlit "msg")msg ->
gas_cell s msg 32=Word key ->evaluate(create_arm,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start (function_body guestFn_get_pre_state_account) en /\
has_word en(strlit "addr")key /\state_frame en=state_frame s /\
evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start after_creation_read post /\state_frame post=state_frame fin /\
evaluate(after_creation_read,post)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "get_pre_state_account") eq_refl) At Run)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w & -> & Addr & ->).
change(match eval s recipient_load with Some a=>Some [a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s recipient_load)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(frame_operand_cell s _ 32 w E)as(m & L & Cell).
unfold has_word in M,L;rewrite M in L;injection L as <-;rewrite K in Cell;injection Cell as <-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End Qbgb.

Module Qbkv.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QZ Qaq Qae Qbk Qad QJ QQ QG QN QT Qbo Qvn Qnh QyX.
Import Qbaw Qacc QIC QG9 Qbt Qag Qbp Qa4 Qbb4 Qab Qaa Qb5 QbC QIP ProtectedGlobal QgC QaW QdO.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import Qaff QU QeY Qan.
Import extra.
Local Opaque evaluate guest_table.
Import Qbgb Qh0 QpB.
Import Qaic.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:frame_record child.
Hypothesis Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,outside_fee_words child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x /\active_child x child.

Definition creation_fee_tail:=match after_creation_read with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:after_creation_read=DecCall(strlit "e") One(strlit "acct_is_empty")[Var Local(strlit "pre")]creation_fee_tail.
Proof. reflexivity. Qed.

Local Example fee_tail_checked:invariant_check(arithmetic_read_only(arithmetic_reader 5)) fee_entry creation_fee_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_after_read raised (s t:state 64 F) ret:
mapped s ->live s ->evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M (Ps & Ev) E.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (proj1 M)
(no_dispatch_nonfee_error(strlit "acct_is_empty")eq_refl) (reached_root _ _) E)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite(proj1 M)in Lookup.
pose proof(arithmetic_reader_sound 5 (strlit "acct_is_empty") eq_refl _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ (proj1 M) Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D & _ & Bt & _).
assert(Flow:launch_flow(preparation_outcome raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in * end.
assert(U:mapped u)by exact(mapped_preserved _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold active_child;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(placed_fee_phrase_cells P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl & _).
assert(Ml:mapped last)by exact(mapped_preserved _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal (@memory_globals F)Exit)|exact(f_equal (@memaddrs 64 F)Exit)|exact(f_equal (@be 64 F)Exit)|exact Pl].
Qed.

Import QaD Qac Qe2 QY Qd3.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_dispatch_frame raised(s t:state 64 F) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->state_frame v=state_frame u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu (f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)). }
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound F _) _ pre_read_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(creation_after_read raised post last ret Mp (conj Ppost Active)Tail)).
Qed.
End Caught.
End Qbkv.

Module QduB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaK QbC QIC Qakv QbQi Qaic QaS8 Qacc QY QU QoJ Qa2b QdB Qhi QaQ QbS Qav Qai Qv5 QQ QG Qcv Qad QJ Qbt Qag Qac Qab Qaa QaY Qaf Qan QdO QbXa Qbk Qa4 QT QN Qaq Qae.
Open Scope N_scope.

Import QaY Qv5 QbS Qav Q7C QQW QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import Qadd Qak Qhu.
Import finite_map.
Import string.
Import mlstring.
Import QxQ QaVN QcQ QoJ Qcv Qbk.
Import panLang.
Import Qjx QJN QeY Q4d QG9 Qag QaD Qbt.

Import Q0S QQW.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).

Import Qbco Qd6 QZ Qao3 Qbkv QaD Qh0 Qe2 QrP Qd3.
Import QZM QO4 Qbd QpK Qo9 Qaic.
Import QqV Qa6.
Local Opaque evaluate guest_table guestAst function_body.
Theorem registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key raised fr te cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower depth_prepare en msg packet ->reached QG.entry_call start depth_prepare en ->
evaluate(depth_prepare,en)=(preparation_outcome raised val,mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
frame_record fr ->scratchStart<=w2n cursor<w2n fr ->fresh_logs_above en fr cursor ->scratch_order(w2n cursor)(globals en) ->active_child en fr ->leaf_table_slot en fr 112 msg ->gas_cell en msg 8=Word te ->gas_cell en te 152=Word(n2w 0) ->gas_cell en msg 24=Word(n2w 0) ->gas_cell en msg 32=Word key ->owned_query 20 owns key ->reg en ->commit_rows en tx fence ->
reg mid /\(forall a,watch a ->memory mid a=memory en a) /\gas_cell mid fr 112=Word msg /\commit_rows mid tx fence /\fresh_logs_above mid fr cursor /\forall a,operand_stack_field fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _ (or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a /\fresh_log_field_region fr a) \/operand_stack_field fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a [->|[[A _]|(i & In & ->)]];[rewrite frame_slot_offset by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by lia;lia. }
assert(Apart:forall a,high a ->outside_fee_words fr a).
{ intros a [->|[[_ Loc]|(j & J & ->)]];[exact(message_outside_fee_words fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia. }
set(P:=fun s=>reg s /\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W & L & Rows0);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(state_frame t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,outside_fee_words fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell (R & W & L & Rows0);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(commit_rows_heap_frame s t bs tx msg fence first owns h h (proj1 R) _ Fr Rows0).
apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet (w2n stop-w2n packet) Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }

destruct(empty_depth_finished_dispatch raised en mid fr msg te val (proj1 M) Ev (proj1 Link)(proj2 Link) Env NoAuth Run)
as(site & last & v & To & Frame & Body & Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(mapped_preserved _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R & W & H & C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _ (or_introl eq_refl))(proj2 Link)).
- apply(fresh_log_fields_memory_frame_bounded en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(creation_dispatch_frame P fr Record Move Heap Transfer raised site last msg key v Ms
(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev) _
(eq_trans(f_equal(fun z=>gas_cell z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Key)
Body (Same en site Frame(conj Init(conj (fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows)))) _).
- destruct Link as(Dom & L);split;[rewrite(proj2 Ms);now rewrite <-(proj2 M)|exact(eq_trans(f_equal(fun z=>gas_cell z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read (Rx & W & Cellx & RowsX).
pose proof(reached_trans _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o & ls & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0
(or_intror(or_intror eq_refl)) Qao3.pre_getter_checked D U Pa Nib Sponge Bl O
(reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Before Sub (ex_intro _ key(conj Addr Query)) Updates Rx RowsX)as(RowsF & Rf & Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a (w2n cursor) D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia) Read ltac:(lia) Room Sub Addr Query Rx).
Qed.
End QduB.

Module QbDi.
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
Import Qck QgN Qaj Qaf QU.
Import QgH QaV QeQ Qbn Qcy QaL Qag.
Import SourceSemantics Parameters.
Import Qeq QFD QeC Qo9 Qaq QbS QG QQ Qab Qa5 Qak Qbm QZ Qyr.
Import extra.
Theorem opened_creation_logs input ctxt s0 k after child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start process_child_tail after ->opened_child_layout after child ->
FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
fresh_logs_above after child(rec+n2w 103)%w.
Proof.
intros D start At (Record & Active & other & Current & Gap) Cur.
rewrite Cur in Current;injection Current as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_sole_parent _ _ _ _ _ (proj2(proj2 preparation_origins)) (proj1 M) At eq_refl)as(x & Open & Call).
pose proof(path_code _ _ (proj1 M) _ _ Open)as Cx.
change(child_run root_open x root_open_cont after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl Lookup)as ->.
assert(Visit:reached QG.entry_call start frame_open_body entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(installed_frame_words input ctxt s0 k _ _ entry(strlit "ev") D Visit ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "cur_cont") D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one msg(eq_sym Shape))as[m ->].
assert(Kind:has_word entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:has_word entry(strlit "msg")m)by(reflexivity).
destruct(frame_open_places_fresh_log_buffer entry _ parent(n2w 0)m _ (path_mapped _ _ _ _ M Visit) Parent Cont Kind Msg Body)
as(c & r & Ret & Ac & Cr & Bound & Cells & Fresh & Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as <-;rewrite Cur in Cr;injection Cr as <-.
apply fresh_logs_separate_cell;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
Qed.
End QbDi.

Module Qa7l.
Import QaO QaF.
Import Q5o Qduu.
Import Qduv QbD.
Import Qkd Q0N Qni.
Import Qap4.
Import QqV.
Import Q3S Qd6.
Import Qd8 QaE Qaz QqS QbhF QcCn.
Import QduA QFW.
Import QaY Qav QgC ProtectedGlobal Qah QaW.
Import QOX Qk3 Qpj Qca Qavy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ QeC Qc7 Qeq Qa5 QaS QawK QgL Qhi QaQ QgX QrN Qaw Qbl Qas QfS Qad QpZ QX9 QY Qab QZ Qbk Qfl Qae Qai QdE Qak QT QN QU.
Import QaJ Qar Qbe QaH Qbi QiI QdB.
Open Scope N_scope.


Import panLang.
Import Q8E QCb QaAr Qhu QaL Qcv QcU Qa4 QaK Qco Qhv QcQ Qcq QdO Qag Qam Qd3 QuV Qh0 QcL.
Import QduB QdJ Qan Qfp Qcb Qap QaQ Qas QbA.
Local Opaque evaluate guest_table guestAst.
Import QO4 QZM Qbd QbDi QpK Qo9.
Import QGS Q8Z QGm Qcu QdN.
Import QRF QbP0 Q5n.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_opened_sites:=forall s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->
forall after last hp,table_heap_frame call after hp hp ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")fr ->has_word after(strlit "msg")msg ->
opened_child_layout after fr ->captured_frame_packet after fr ->gas_cell after fr 112=panSem.Word msg ->
message_warm_handle after fr msg ->reg after ->commit_rows after tx fence ->
gas_cell after msg 24=Word(n2w 0) ->(exists key,gas_cell after msg 32=Word key /\owned_query 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,preparation_or_driver_writer after p u fr r ->reached process_child_tail after p u ->
evaluate(p,u)=(r,z) ->lower<=clock z ->p<>depth_prepare ->gas_cell u msg 104=Word(n2w 0) ->
p=driver ->~settled_root_entry u ->~matched_empty_root u ->continuation_log_vector u fr ->gas_cell u fr 16=Word(n2w 0) ->balance_target_owned owns u ->registered_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.

Import QaCU QcCm.
Theorem placed_creation_process input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->gas_cell entry msg 24=Word(n2w 0) ->
(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
watch(msg+n2w 16)%w ->(exists sender,gas_cell entry msg 16=Word sender /\owned_query 20 owns sender) ->
watch(msg+n2w 48)%w ->empty_creation entry msg fence ->(forall a,environment_word msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
creation_journal_names entry log ->
(forall s,caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->commit_rows s tx fence) ->
creation_replay_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_opened_sites entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_process_site entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero (key & K & Query) W16 (sender & SCell & SQ) W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(entry_reached creation_body entry create_route s _ _ process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower process_body call msg packet).
{ destruct Origin as(site & ls0 & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls0,ret;
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=add_interval owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len [B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G & Cat);split;try exact Cat.
- exact(runtime_table_restriction x bs tx msg fence first owns wide Down G).
- exact(runtime_table_restriction x bs tx msg fence first wide owns (fun b len O=>or_introl O) G). }
assert(Below:forall h,heap_ptr_at call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(registered_process_return_reached input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall
(reached_trans _ _ _ _ _ _ Root Inside) Ev Time Name Room Span Below (proj1(Lift call)R) _).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h (table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(commit_rows_heap_frame call after bs tx msg fence first owns h h (proj1 R) _ Frame AtCall).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle (proj2(Lift after)Init) AfterRows ltac:(unfold gas_cell;rewrite(Wa _ W24);exact Zero) ltac:(exists key;split;[unfold gas_cell;rewrite(Wa _ W32);exact K|exact Query]) Wa)as Writers.
pose proof Cur as(rootRec & RootCur & RootLow & _).
pose proof Layout as(RootRecord & _ & sameRec & RootKey & RootGap).
rewrite RootCur in RootKey;injection RootKey as <-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite frame_slot_offset by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence /\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\fresh_logs_above st fr cursor /\placed_stack st fr /\gas_cell st fr 16=Word(n2w 0)).
assert(InitialStack:placed_stack after fr /\gas_cell after fr 16=Word(n2w 0)).
{ destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(initialized_preparation_stack input ctxt s0 k lower after D U1 P1
(reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other & rec0 & _ & _ & _ & Named0 & _ & _ & Stack0).
unfold active_child in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as <-;split;[exact Stack0|].
exact(initialized_preparation_height input ctxt s0 k after fr D (reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(opened_creation_logs input ctxt s0 k after fr rootRec D Ra Layout RootCur) InitialStack)))).
refine(registered_child_return_with_link True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(state_frame y));now rewrite E.
- intros x y hp Reg Frame0 (Gl & Cells0) (Qx & NameX & LogsX & StackX & HeightX);split.
+ refine(commit_rows_heap_frame x y bs tx msg fence first owns hp hp (proj1(proj2(Lift x)Reg)) _ Frame0 Qx).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ split;[now rewrite Gl|split;[|split;[exact(snapshot_placed_fields x y fr rootRec RootRecord RootGap StackX Gl (Cells0 rootRec NameX))|]]].
2:{ rewrite <-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(operand_stack_field_offset fr rootRec _ RootRecord RootGap (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))))as Above.
intro Same;rewrite Same,frame_slot_offset in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(fresh_log_fields_memory_frame x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite frame_slot_offset in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st (_ & _ & _ & S) _;exact S.
- intros st ptr (_ & NamedRec & Fresh & _) _ H;rewrite NamedRec in H;injection H as <-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector st fr cursor ltac:(lia) Fresh).
- intros a A;destruct(Cover a A)as(b & len & O & Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=depth_prepare))as[->|Remaining].
+ destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_ & _ & Env & Empty).
destruct Kind as[(_ & Eq & raised & v & ->)|([Bad|(Bad & _)] & _)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached QG.entry_call start depth_prepare u)by(exact(reached_trans _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower depth_prepare u msg packet).
{ destruct Oa as(site & ls0 & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Ru)as Mu.
destruct Layout as(Record & Active & rec & NameRec & GapRec).
destruct(reached_depth_record_order start u (evaluate_decls_functions _ guestAst s0 D) Ru)as(_ & current & NameCur & fp & sp & Fp & Sp & Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as <-.
rewrite RootCur in NameRec;injection NameRec as <-.
destruct(StartRows(or_introl eq_refl))as(RowsU & NameU & FreshU & StackU & HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) u z _ (proj1 Mu) Ex);exact NameU. }
assert(Order:scratch_order(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\gas_cell z fr 112=Word msg /\commit_rows z tx fence /\fresh_logs_above z fr cursor /\forall a,operand_stack_field fr a ->memory z a=memory u a).
{ destruct B as(Rz & W & L & Qz & LogsZ & Fields).
pose proof(depth_stack_from_fields u z fr raised v (proj1 Mu) StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ (conj StackZ (eq_trans (Fields _ (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))) HeightU))))) _)));intros _ Bad;discriminate Bad. }
refine(registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover Record ltac:(lia) FreshU Order _ _ _ _ _ _ Query (proj2(Lift u)G) RowsU).
* unfold active_child;now rewrite Gl.
* split;[exact(scalar_frame_access u fr 112 Mu Record ltac:(lia) eq_refl)|unfold gas_cell in *;now rewrite Mem].
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell;rewrite Mem,(Wa _ W24);exact Zero.
* unfold gas_cell;rewrite Mem,(Wa _ W32);exact K.
+ assert(Code:gas_cell u msg 104=Word(n2w 0)).
{ unfold gas_cell;pose proof(WatchEnv _ (or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
* apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong & _)|(_ & v & ->)];[contradiction|].
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(creation_restore_step entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)
Includes Room Cover Replay q args x body ls0 rt0 out fin
(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead & LogsHead & Height & ActiveHead & HeadLink).
assert(TargetOwned:balance_target_owned owns u).
{ intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0 & os & fs & warm & Ptr0 & Al0 & Max0 & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Bounds _ _ Owned)as(_ & _ & Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(settled_root_entry u))as[Stopped|ActiveRoot].
- exact(finished_root_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex (proj2(Lift u)G)).
- destruct(classic(matched_empty_root u))as[Matched|Different].
+ destruct(source_work_total statement_steps driver u)as(cost & Work).
exact(proj2(registered_empty_root u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work (proj2(Lift u)G))).
+ exact(registered_driver_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch start u z v lower
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To) Mu Owned Room Before Ex Tmath
(fun en fin rv=>initialized_blob_words input ctxt s0 k en fin pl rv D Digit)
(Includes _ _ (or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)))
Bl Floor Arr Low
(fun en fin val target ev0 rec0 origin Hit=>initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch process_child_tail after
D U P Nib Sponge Bl Arr Floor Oa Ra Room (fun x X=>conj(Low x X)(Before x X)) Includes Cover
en fin val target ev0 rec0 origin (reached_trans _ _ _ _ _ _ To Hit))
TargetOwned ltac:(intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-;unfold cell_nat;rewrite Height;reflexivity)
StackHead Restore (SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr & W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
* destruct Kind as[(Wrong & _)|([Wrong|(-> & NQ & Active & Fr & Empty & rec & Cur0 & Low0 & Gap)] & v & ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower (function_body guestFn_frame_start) u msg packet).
{ destruct Oa as(site & ls0 & rt0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached (function_body guestFn_frame_start) u (function_body guestFn_move_ether) x ->creation_journal_names x log).
{ intros x Visit;refine(creation_journal_reached creation_body entry _ x log (proj1(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)) ltac:(split;reflexivity) _ Journal).
exact(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Visit))). }
assert(Target:gas_cell u msg 32=Word key)by(unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:QIx.message_sender_region u bs tx msg fence first).
{ exists sender,owns;split;[unfold gas_cell;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU & CurU & LogsU & _).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w /\w2n ptr+104<=w2n fr /\fresh_logs_above u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou (reached_trans _ _ _ _ _ _ Ra To) Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover (ex_intro _ key(conj Target Query)) Active Fr (StartLink I eq_refl) Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/startup_observed_field fr a).
assert(ActionsFields:creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Logs).
split;[|exact Logs];split;[exact Rt|intros a [Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(startup_field_offset fr rec a Fr Gap Field))]]. }
assert(SeedStart:scratch_log_vector_from u fr (w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector u fr cursor ltac:(lia) LogsU). }
destruct(registered_start_with_vector bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a [Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)]) Active Fr Empty Cur0 Low0 Gap
(or_intror(conj(or_introl(WatchEnv _ (or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl) ActionsFields)))) Ex Tmath (proj2(Lift u)G) (fun _=>SeedStart))as(Gr & W & Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as <-;exact(Vec I)]]]].

- intros depth finish v handler done Dp E Rv Reach Same L Snap (bank & Bank & SavedCell) Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)(reached_trans _ _ _ _ _ _ Ra Dp))).
destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap & _ & Env & Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:handler_frame_cells fr)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:snapshot_matches handler).
{ apply Snap;rewrite <-Gl;refine(empty_depth_keeps_journal depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
assert(Active:active_child handler fr).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:gas_cell handler msg 48=Word bank).
{ unfold gas_cell in *;rewrite(Kept _ W48);exact SavedCell. }
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(registered_reservoir_handler start handler done lower fr msg bank (ValWord fr)
bs pl rows n bo arr tx log buf ws dir floor fence first owns packet (w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))
(declaration_base _ _ _ D) U1 P1 (reached_trans _ _ _ _ _ _ Ra Reach)
ltac:(pose proof(reached_return_time _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)
Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final & Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End Qa7l.

Module Qa85.
Import Base.
Import words.
Import panSem.
Import QY QcQ QaQ.

Import QIx.
Import QQm Qhu.
Lemma sender_and_operand {F}(s:state 64 F)bs tx msg fence first (owns extra:word 64->N->Prop)key:
let current:=fun b len=>owns b len \/extra b len in
runtime_tables_owning s bs tx msg fence first current ->owned_query 20 current key ->
message_sender_region s bs tx msg fence first ->
exists (both:word 64->N->Prop) sender,let wide:=fun b len=>owns b len \/both b len in
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key /\
gas_cell s msg 16=Word sender /\owned_query 20 wide sender.
Proof.
intros current Tables (Fit & Cover) (sender & region & Cell & (SFit & SCover) & SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(runtime_table_restriction s bs tx msg fence first _ _ _
(combine_runtime_regions s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+ intros a W;destruct(Cover a W)as(b & len & R & C);exists b,len;unfold current in R;tauto.
+ intros a W;destruct(SCover a W)as(b & len & R & C);exists b,len;tauto.
Qed.
End Qa85.

Module QyD.
Import QKn.
Import Qkd Q0N Qni.
Import QOX Qk3.
Import QaQ QcQ.
Import Qao3 QaCU Qa59 Qac Qd8 QEN QaE QaS8 Q0S Qbkt.
Import Qa3n QO4 Qafe QKN Qacc Qag.
Import panLang.
Import Qa2c Qa7l.
Import QIM QZ QY.
Import string.
Import mlstring.
Import QU.
Import QoJ QaVN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaAr QaY Qv5 QbS Qav Q7C QQW QNc QgL QdB QT QG QQ QJ Qaf Qab Qad QfS Qam Qas Qaw Qbl.
Open Scope N_scope.

Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition creation_updates_for msg tx log buf dir floor fence first base (watch:word 64->Prop):=
forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->
evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->
has_word en(strlit "msg")msg ->gas_cell en msg 24=Word(n2w 0) ->empty_creation en msg fence ->creation_process_seed en bs tx msg fence first owns ->registered en ->
forall key (extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
gas_cell en msg 32=Word key ->runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected key ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
creation_publication_with en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(creation_opened_sites en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).




End Updates.
Import SourceSemantics.
Import Q1T QabV Qb6 Qai QdJ Qap QaQ Qfp Qcb Qe3 Qff Qaa Qan QbC QU Qae QbJ.
Import panProps.

Import QxQ Qadd Qak Qhu.
Import QIx QPE Qa85.
Definition creation_journal_seed {F}(s:state 64 F)bs tx log msg fence first owns:=
creation_process_seed s bs tx msg fence first owns /\creation_journal_names s log /\empty_creation s msg fence /\gas_cell s msg 24=Word(n2w 0) /\creation_placement s msg /\message_sender_region s bs tx msg fence first.
Lemma creation_journal_seed_frame {F}(s t:state 64 F)bs tx log msg fence first owns:
state_frame t=state_frame s ->creation_journal_seed s bs tx log msg fence first owns ->creation_journal_seed t bs tx log msg fence first owns.
Proof.
intros E (Rows & J & Env & Z & Loc & Sender);split;[exact(creation_process_seed_frame s t bs tx msg fence first owns E Rows)|].
split;[change(creation_journal_names(state_frame t)log);now rewrite E|].
split;[apply(empty_creation_frame s t msg fence Env);intros;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|].
split;[unfold gas_cell in *;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|split;[|exact(message_sender_same_frame s t bs tx msg fence first E Sender)]].
apply(creation_placement_keep s t msg);[unfold gas_cell;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|exact Loc].
Qed.
Import QwU Qaz.
Theorem creation_updates_sound input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
creation_journal_bounds bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
creation_updates_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun en packet stop=>creation_deploy_operand en bs tx msg fence first(add_interval base packet stop) /\creation_cold_rows en tx fence /\creation_journal_names en log /\empty_creation en msg fence /\gas_cell en msg 24=Word(n2w 0) /\creation_placement en msg /\message_sender_region en bs tx msg fence first)
(fun st packet stop=>creation_journal_seed st bs tx log msg fence first(add_interval base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered [[-> ((KeyRegion & Target) & InitialStorage & InitialNames & Env & Zero & Loc & SenderSeed)]|(-> & Named & Seed & Names & Env & Zero & Loc & SenderSeed)] Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a (or_introl W))].
exact(runtime_table_restriction mid bs tx msg fence first wide owns (fun b len R=>or_introl R) Final).
- destruct(proj2 Seed)as(target & previous & TargetCell & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/key_region b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target key_region TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr & Cat) & W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(runtime_table_restriction mid bs tx msg fence first protected owns (fun b len O=>or_introl O) Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Path) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->marked_creation_target t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(Hashed:creation_hashed_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_code_writers en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root) _ Names Bounds Room BeforeSeen _ AwaySeen _ (fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V) KeyEnd _ (or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery)) _).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Visit) Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a [W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(placed_creation_process input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect (or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl)) Zero (ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))) Env (fun a W=>or_intror(or_intror(or_intror(or_introl W)))) AwaySeen Bounds Names (fun s Path Cut=>creation_route_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen s (fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root) Named (proj1(proj1 Seed)) Path Cut (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(state_frame y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce (conj TargetTables(proj2 Init))) Replay Opened). }
assert(Calls:creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_hash_publication en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M (declaration_base _ _ _ D) Root _ (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) _ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(placed_registered_return en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen mid val (path_mapped _ _ _ _ M Root) Run Time
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen _ _ Named (proj1(proj1 Seed)) Mark (forget_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen (fun st=>commit_rows st tx fence) Nonce) Calls (conj TargetTables(proj2 Init))).
+ exact(QbS.installed_frame_words input ctxt s0 k QG.entry_call _ en _ D Root (or_introl eq_refl)).
+ intros s t fr Visit Exec;pose proof(reached_return_time _ _ _ _ Visit)as T;change(clock(snd(evaluate(function_body guestFn_process_create_message,en)))<=clock(snd(evaluate(QaS.process_body,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(Qv5.wrapper_frame_record start s t _ fr lower M (Qav.declaration_base _ _ _ D)
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit) Exec ltac:(lia)).
* intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia) Arena).
* intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia) S A).

Qed.
End QyD.

Module QaBL.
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
Import Qay QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt QeY Qan QbC Qbo QbH.
Import Qab Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import QJK QhT Qbh Qao.
Import Qf9 Qaj QgZ Qah Qc8 QcL.
Import Qcp.
Import Qa6 QFl QWQ Quk.
Import QaGp Qyt QbY QfE QZI.
Import QaZ Qbq QaB QZR Qtr.
Example settled_output_route:unique_route[binding_tail](decl_name "used_before_refund")invoke_message message_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_settlement_floor {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->reached QG.entry_call start message_continuation s ->
lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists out,has_word s(strlit "out")out /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64 /\pointer_property(above_floor(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(recover_route _ _ _ _ _ _ settled_output_route (proj1 M) Site)as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in *.
assert(W:reached QG.entry_call start message_wrapper en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(message_buffer_allocated en z val C Returned)as(out & -> & Heap & Room).
destruct(returned_message_after_block_record start en z lower out M B Prior Saved W Time Returned)as(b & Hb & Gap & Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as <-.
pose proof(message_wrapper_consumes_clock _ _ _ Returned)as Earlier.
destruct(block_record_before_message start en (lower+1) M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b & h & _ & Hp & _ & Top).
rewrite Heap in Hp;injection Hp as <-.
exists out;split;[apply bind_same|split;[exact Gap|split;[exact Fit|exact(returned_message_heap_floor en z out C Heap Top Returned)]]].
Qed.
End QaBL.

Module QcWO.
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
Import QbX Qck.
Import QJK Qi4.
Import QOk QLi Qf9 Qbr QaV Qbc QbQ Qbq QaP.
Import QKq QaBL QFl QalA Qa5I.
Theorem reached_stable_destination {F}(s u:state 64 F) (out:word 64):
mapped s ->pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_element_store u ->
exists dst,eval u(log_index_address(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & Root & Bad & Shapes & Ex).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(stable_buffer_read s x out _ val M Floor Seen V)as(data & -> & Older & Hi) end.
destruct(reach_first _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index (set_var(strlit "stable_lp")(ValWord data)x) _ _ ltac:(exact(path_code _ _ (proj1 M) _ _ Seen)) eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached stable_copy_loop ?st _ _=>assert(Init:stable_cursor st data)end.
{ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with stable_cursor ?st _=>destruct(reachable_stable_cursor st _ data _ (path_mapped _ _ _ _ M Seen) Init R1)as(i & D & I & Fit) end.
exists(data+n2w(i*8))%w;split;[exact(log_index_value u _ data i D I)|rewrite frame_slot_offset by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store u
ltac:(eapply child_code;[|exact E1];exact(path_code _ _ (proj1 M) _ _ Seen)) Off R1)as X;discriminate X end.
Qed.
End QcWO.

Module QcnL.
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
Import Qay QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt QeY Qan QbC Qbo QbH.
Import Qab Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import QhT Qbh Qao.
Import Qf9 Qaj QgZ Qah Qc8 QcL.
Import Qcp.
Import Qa6 QFl QWQ Quk.
Import QcWO QLi QJK QKq Qa5I QaBL.
Lemma receipt_list_before_output {F}(s:state 64 F) (out:word 64) frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->
mapped s -> pointer_property(above_floor(w2n out+96))s ->
calls_here p (strlit "lst_new") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st)) p (strlit "lst_new") args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re eq_refl)as(hp & Heap & Old & Limit).
apply(holds_local frame (memory en)(memory v));[|exact Live].
intros a Owned;exact(fresh_list_keeps_cell en v hp r a (path_mapped _ _ _ _ M Re) Heap Limit
ltac:(pose proof(Low a Owned);lia) E).
Qed.

Theorem settlement_existing_writers {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->noncounter_receipt_sites s frame ->
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->receipt_block_store p=false ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_mutator f=true ->calls_here p f args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older (Writes & Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=stable_length_write))as[->|Other].
+ intros u r v At Live Run Flow;destruct(stable_binding_pointer s u out M Floor At)as(hp & Ptr & Bound & Cap).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(mapped_store_effect_before u v _ _ _ a r (path_mapped _ _ _ _ M At)
(increment_eval _ _ _ (n2w 8) Ptr) _ Run))).
rewrite frame_slot_offset by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(classical_dec(p=stable_element_store))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(reached_stable_destination s u out M Floor At)as(dst & Addr & Bound).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(mapped_store_effect_before u v _ _ dst a r (path_mapped _ _ _ _ M At) Addr ltac:(lia) Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(receipt_list_before_output s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End QcnL.

Module QTJ.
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
Import Qaj QY Qci QZ.
Local Opaque gas_load.
Lemma receipt_field_value {F} high (s:state 64 F) j dst:
has_word s(strlit "index")(n2w j) ->eval s(receipt_field_address high)=Some(ValWord dst) ->
exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\gas_cell s bo 32=panSem.Word arr /\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn [receipt_field_address List.app eval extra.OPT_MMAP] in V;rewrite Id in V;
destruct(eval s(gas_load(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(output_read_pointer _ _ _ A)as(bo & Bo & Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as <-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w in V;injection V as <-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End QTJ.

Module QaW1.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qay Qbb Qbz QaV.
Import words.
Import Qch Qdx Qce.
Import Qbh QbF Qbr QaV.
Import Qf9 Qdy Qai QiQ Qih Qal6 Qax Qae QQ QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc QiC QgY Qtj Qfu Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QL9 QkF QwV Qcp QaC QY Qaj QaM QaB Qah Qba.
Import QCC QJ8 QTJ QLX Qwx Qi3 QcL Qc8 Qaa.
Local Opaque guestAst guest_table message_wrapper message_continuation.


Import Qaj QFl QwV.
Example receipt_keeps_block_name:keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End QaW1.

Module QazC.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qay Qbb Qbz QaV.
Import words.
Import Qch Qdx Qce.
Import Qbh QbF Qbr QaV.
Import Qf9 Qdy Qai QiQ Qih Qal6 Qax Qae QQ QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc QiC QgY Qtj Qfu Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QL9 QkF QwV Qcp QaC QY Qaj QaM QaB Qah Qba.
Import QCC QJ8 QTJ QLX Qwx Qi3 QcL Qc8 Qaa.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import QaW1 Qah0 QJ8 QzQ QoC Qaqe QFl QtB QwB Qoo Qf9 QZ Qbt Qcl.
Local Opaque guestAst guest_table message_wrapper message_continuation.
 
Example field_store_sites:guest_sites field_store_mark receipt_prefix=
[panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true);
panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true)].
Proof. vm_compute;reflexivity. Qed.
Lemma field_site_shape {F}(s w:state 64 F) a e:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) w ->
field_store_mark(panLang.Store a e)=true ->exists high,a=receipt_field_address high /\e=receipt_field_source high.
Proof.
intros C At Mark;pose proof(reached_selected field_store_mark receipt_prefix s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
 
Lemma field_destinations_from_room {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):
code caller=guest_table ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->has_word caller(strlit "index")(n2w j) ->j<n ->
w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->field_destinations caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(field_site_shape caller w a e C At Mark)as(high & -> & ->).
assert(Iw:has_word w(strlit "index")(n2w j))by(unfold has_word;rewrite(reached_receipt_index high caller w C At);exact Id).
destruct(receipt_field_value high w j dst Iw D)as(b & p & B & Cell & ->).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as <-;unfold gas_cell in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as <-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !frame_slot_offset in E by lia;lia.
Qed.






 
End QazC.

Module Qcc2.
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
Import Qay QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt QeY Qan QbC Qbo QbH.
Import Qab Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import QhT Qbh Qao.
Import Qf9 Qaj QgZ Qah Qc8 QcL.
Import Qcp.
Import Qa6 QFl QWQ Quk.
Import QcWO QLi QJK QKq Qa5I QaBL.
Import QaW1 QOk QTJ Qwx QLX QJW QazC QwB QaBF Qah0.
Definition receipt_fields_separate {F}(s:state 64 F) frame:=forall high u dst,
reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
eval u (receipt_field_address high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem receipt_log_and_array_stores {F}(s:state 64 F) frame:
code s=guest_table ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->p<>stable_length_write ->
p<>stable_element_store ->receipt_block_store p=false ->preserves_phrase receipt_prefix s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:stable_write_mark p=false)by(destruct(stable_write_mark p)eqn:Test;[apply stable_store_syntax in Test;contradiction|reflexivity]).
assert(El:stable_element_mark p=false).
{ destruct(stable_element_mark p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter direct_receipt_store(invariant_sites receipt_leaf receipt_prefix))).
{ apply filter_In;split;[exact In|unfold direct_receipt_store;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- & Member).
intros u r v At Live Run Flow;cbn [fst snd]in *.
apply(holds_local frame (memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _ <-;reflexivity].
destruct(remaining_receipt_store_shape s u a e value C At Member V)as[w ->].
cbn [ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec (pred_set.IN dst (memaddrs u)));injection Run as _ <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as <- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(pushed_destination_separate false s u frame dst C Slots At A addr Own).
- exact(pushed_destination_separate true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End Qcc2.

Module QcWP.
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
Import QvT Qa5 QeW QaL Qb7 Qbu Qag Qan QbC Qbo QbH.
Import Qi3 Qbh Qao Qd9 QhT.
Import Qtr QcL Qc8 Qab.
Import QFl Qpe.
Import Qf9 Qbr Qbb QdU QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qnd Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgg QalA.
Import QzQ QNW QI2 Qie Qah QbU Qap QLX Qke QaG.
Import QaBF QawF Qcp Qbp Qqs Q4c Qb8N Qbt QeY Quk QaC Qaj QgZ Qwx.
 
Import QwB QboF Qcc2 QJW.
Lemma receipt_encoder_window {F}(s:state 64 F) (out:word 64) frame p args:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->calls_here p (strlit "encode_receipt") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p (strlit "encode_receipt") args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- destruct(encoder_entry_heap s out M Floor _ Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M _ Re (proj2 Sponge))as Actual.
apply(holds_local frame (memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom & Top).
exact(encoded_receipt_frame _ v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Theorem receipt_mutations_and_fields {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args) ->
noncounter_receipt_sites s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(receipt_log_and_array_stores s frame (proj1 M) Fields Slots)|].
intros p f args In Writer Other Here;unfold receipt_mutator,receipt_writers in Writer.
apply existsb_exists in Writer as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k [strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In (or_introl eq_refl) Here).
- contradiction.
- exact(receipt_encoder_window s out frame p args M Floor Sponge Window Here).
- exact(receipt_push_invocation s frame p args (proj1 M) Slots In Here).
- exact(Mutators _ _ _ In (or_intror eq_refl) Here).
Qed.
End QcWP.

Module QaP8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QQ QaG QJ Qaf QN QFl QcnL Qa5I QWQ Qat QZ Qah Qf9 Qi3 Quk Qbt QcK Qgg Qan Qaj Qab Qcl Qcp Qch Qac QcWP QzQ QboF QJW Qap Qcc2 QLX QawF.
Open Scope N_scope.
Local Opaque evaluate.




Definition older_receipt_field_accounts {F}(s:state 64 F) frame :=
receipt_fields_separate s frame /\
forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args.
End QaP8.

Module QDt.
Import QaG.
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

Import QtY QI5 Qfu QH8 Qor ProtectedGlobal QaW Qah QaI QaC.
Local Abbreviation body:=(function_body guestFn_lst_push).
Import Qbvi.
Definition receipt_read_set {F}(s:state 64 F)(hp:word 64) bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w /\
forall(t:state 64 F)top,heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.




Definition separated_receipt_vector {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->exists read,
receipt_read_set s hp bs pl rows n bo arr c read /\
(forall off,List.In off [0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End QDt.

Module QVd.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX Qay QbF Qoo QaC Qaj QY Qap QbN Qbc Qf9 QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe QH8 Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 Qci QbQ.
Import QJR QFP.
Import QDt QbZ QTn ProtectedGlobal QaW Qah QaI QaG.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)raw_log_row)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma receipt_read_set_transport {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:
receipt_read_set s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
receipt_read_set t top bs pl rows n bo arr cell read.
Proof.
intros(Below & Count & Frame) Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.

Definition raw_catalog_storage {F}(s:state 64 F)bo arr pl rows n bs cell l (read:footprint):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot s bo 40 l /\
read(bo+n2w 40)%w /\vector_storage_frame s l read /\
exists hp,heap_ptr_at s hp /\receipt_read_set s hp bs pl rows n bo arr cell read.

Lemma raw_row_heap_growth {F}(s t:state 64 F)bo l read hp:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 40 l ->
vector_storage_frame s l read ->heap_ptr_at s hp ->evaluate(raw_log_row,s)=(None,t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros M Bo (Dom & Ptr) (old & data & count & cap & H & Words & Pos & Size & Head & (End & Limit) & _) Hp Run.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base & Len & K).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier (log_push_entry s l) z l hp count cap 8 rv M Hp Limit ltac:(lia) Size ltac:(lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->).
set(stop:=if count<?cap then hp else heap_next hp(n2w(8*cap*2)))in *.
exists stop;split;[unfold heap_ptr_at;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(store_keeps_bindings _ _ _ _ Store));exact Frontier|lia].
Qed.

Theorem raw_row_catalog_storage {F}(s t:state 64 F)bo arr pl rows n bs cell l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs cell l read ->
evaluate(raw_log_row,s)=(None,t) ->raw_catalog_storage t bo arr pl rows n bs cell l read.
Proof.
intros M (Bo & Slot & R & Live & hp & H & Reads) Run.
destruct(raw_row_heap_growth s t bo l read hp M Bo Slot Live H Run)as(top & T & Grow).
destruct(raw_log_row_separated s t bo l read M Bo Slot Live Run)as(New & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (preserves_key_sound k 5) raw_log_row (All k In)s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom & V);split;[now rewrite D|unfold gas_cell;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(receipt_read_set_transport s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End QVd.

Module QAj.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX Qay QbF Qoo QaC Qaj QY Qap QbN Qbc Qf9 QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe QH8 Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 Qci QbQ.
Import QJR QFP.
Import QDt QbZ QTn ProtectedGlobal QaW Qah QaI QaG.
Import QVd QUR QVy QcR.
Definition receipt_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=
raw_catalog_storage s bo arr pl rows n bs c raw read /\leaf_table_slot s bo 72 stable /\
vector_storage_frame s raw(receipt_vector_cells bo stable) /\vector_storage_frame s stable read.

Lemma raw_row_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_row,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M (Raw & Slot & Peer & Stable) Run.
pose proof(raw_row_catalog_storage s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo & RawSlot & _ & Vec & hp & H & _).
destruct(raw_row_heap_growth s t bo raw read hp M Bo RawSlot Vec H Run)as(top & Top & Grow).
destruct(raw_log_row_separated s t bo raw _ M Bo RawSlot Peer Run)as(Next & Keep).
assert(Credit:allocated_through(w2n hp)(globals t)).
{ destruct Next as(last & data & count & cap & L & _ & _ & _ & _ & (_ & Limit) & _).
unfold heap_ptr_at in L,Top;rewrite Top in L;injection L as <-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(transport_vector_frame s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.

Theorem raw_loop_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_loop,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u /\receipt_catalog_pair u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t (conj M Live) Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Pair) E;exact(conj(mapped_preserved _ _ _ _ E Mu)(raw_row_catalog_pair u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End QAj.

Module QRN.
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
Import QRD QBd Qky Qbu QaBF QTd QKq.
Import QbGs Q4c QLX Qb1f Qqs QI2 QJW.
Import Qfu Qbvh.
Import Qbvi Qhf Qaj QtY Qwx.

Import QeY.
Definition push_unit stable tail:=DecCall(list_slot_name stable) One(strlit "lst_push")(receipt_list_args stable)(Seq(pushed_store stable)tail).
Definition vector_tail stable:=match filter push_command(invariant_sites receipt_leaf(receipt_part stable))with
|[DecCall _ _ _ _ (Seq _ q)]=>q|_=>Skip end.






Definition residual_field_stores:=List.firstn 2 QRD.residual_stores.
End QRN.

Module QcWQ.
Import QDt.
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
Import QRD QBd Qky Qbu QaBF QTd QKq.
Import QbGs Q4c QLX Qb1f Qqs QI2 QJW.
Import Qfu Qbvh.
Import Qbvi Qhf Qaj QtY Qwx.
Import QRN Qtg QYz QVi QQ QeY Qbt.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(receipt_part stable).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached receipt_prefix caller stable_push x else x=caller.
Hypothesis Pl:w2n sponge_frontier<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Fields:forall q,List.In q residual_field_stores ->preserves_phrase root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/ f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->
QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x (push_unit stable(vector_tail stable))s ->inv s ->
eval s(gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->separated_receipt_vector s l bs pl rows n bo arr cells.




End Walk.
End QcWQ.

Module QaQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDt.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.
Import Qtg QUm QFU Qa5 QzQ Qc8 Qbh Qez Qbz QaA.
Import QRD.
Import QbGs.
Import QcWQ QRN Qbvi QaL9 QST QdE QBd QLX Qwx QTd Qaj QaBF QJW QMd.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).










End Settlement.
End QaQ6.

Module QQp.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaL Qbq Qbm Qay QN QT QSG Qbc.

Local Opaque evaluate guest_table guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=
if owner p then Some p else if mark p then None else match p with
|Dec _ _ _ b=>enclosing_on_spine b
|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None
|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Theorem enclosing_on_spine_sound {F} p outer:enclosing_on_spine p=Some outer ->
forall(s u:state 64 F)q,code s=guest_table ->reached p s q u ->mark q=true ->
exists v,caller_path owner outer v p s /\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;
destruct(owner _)eqn:Own in Check;try solve[injection Check as <-;exists st;split;[now apply at_mark|exact Path]];
destruct(mark _)eqn:Miss in Check;try discriminate Check;
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & t & Edge & Within)];try solve[rewrite Miss in Hit;discriminate];
pose proof(child_code _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+ destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+ destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End QQp.

Module QVK.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe QH8 Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem reached_raw_catalog_storage {F}(s u:state 64 F)q bo arr pl rows n bs c l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs c l read ->
reached raw_log_loop s q u ->raw_push_mark q=true ->raw_catalog_storage u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
exact(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)
(raw_row_catalog_storage(dec_clock s) z bo arr pl rows n bs c l read M Live Run) Next eq_refl)end.
+ exfalso;match goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Local Opaque raw_log_tail.
End QVK.

Module QIs.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe QH8 Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Definition raw_loop_parent(p:prog 64):=match p with Seq(While _ row) _=>raw_push_mark row|_=>false end.
Definition enclosing_raw_site:=enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction(receipt_part false).
Definition after_raw_loop:=match enclosing_raw_site with Some(Seq _ tail)=>tail|_=>Skip end.
End QIs.

Module QT1.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaL Qbq Qbm Qay QN QT QSG Qbc.

Local Opaque evaluate guest_table guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition rebuild_unmarked(build:prog 64->prog 64)(rest:option(prog 64)):=
match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=
if mark p then Some replacement else match p with
|Dec k sh e b=>rebuild_unmarked(Dec k sh e)(replace_spine b)
|Seq a b=>rebuild_unmarked(Seq a)(replace_spine b)
|DecCall k sh f args b=>rebuild_unmarked(DecCall k sh f args)(replace_spine b)
|_=>None end.

Theorem replaced_caller_path {F} target(u s:state 64 F)p:
caller_path mark target u p s ->mark replacement=true ->
forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as <-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End QT1.

Module QRp.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY Qap QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp QbU Qkm.
Import QdK QKy Qqs Qch Que QLV QN9 Qce Qcl QaN QLi QJK QeT.
Import QKr QgZ QNx QNq QaL Qac.
Import QgQ QOt QPc QOu Qma Qo1 QNf QLG QM9 Qd5.
Import Qub QB0 QsU Qxp QcD Qba.

Import QR4 QPD QJW Qpe QH8 Qfu QKq Qor QOk.

Import QQ7 QL9 Qtj.
Import QRG QRX QI5 QaD Qe6.
Import QSJ QaB Qmf QsB.
Import Qa0 QbQ.
Import QJR QcR Qci Qay.
Import Qbq.
Import QTf QVd QDt QFP QaG.
Import QRN QRD QQp QVK QlR.
Import QIs QRn QT1 QAj QTd Qi3 Qbu ProtectedGlobal QaW Qbh QU3 QVy Qbg QbZ.
Definition stable_loop_owner:=enclosing_on_spine raw_loop_parent stable_push_mark outside_transaction receipt_prefix.
Definition after_receipt_rows:=match stable_loop_owner with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:
stable_loop_owner=Some(Seq raw_log_loop after_receipt_rows) /\
replace_spine raw_loop_parent(Seq raw_log_loop after_raw_loop)receipt_prefix=Some(receipt_part false) /\
enclosing_on_spine stable_push_mark stable_push_mark outside_transaction after_receipt_rows=Some stable_push /\
replace_spine stable_push_mark stable_site after_receipt_rows=Some raw_log_tail /\
excludes_site stable_push_mark outside_transaction raw_log_loop=true /\
excludes_site stable_push_mark outside_transaction(Seq(pushed_store true)(vector_tail true))=true /\
stable_push=push_unit true(vector_tail true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Example stable_copy_keys:
forallb(fun k=>globals_check k(preserves_key k 5)(before_mark stable_push_mark after_receipt_rows))decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stable_root_only {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_push s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
destruct stable_loop_routes as(_ & _ & _ & _ & _ & Safe & Shape).
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 ProofBatch0082.QRn.exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
rewrite Shape in E;unfold push_unit in E;inversion E;subst;
[eapply excluded_body;[exact(proj1 ProofBatch0082.QRn.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End QRp.

Module QaR3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDt.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import QWQ Qpc Qez Qah ProtectedGlobal Qbo Qs7 QhZ QdA Qat.
Import extra.
Import Qi3 QG3 QVi Qag QQ Qan Qbp Qcc QG QFl Quk Qbt QbC.

Import Qsw Qqs Qcx QbR Qgg QgU QaN Qa4 QZ.
Import QbrP QNW QbU Qap QwB QawF QI2.
Import Qtg QUm QFU Qa5 QzQ Qc8 Qbh Qez Qbz QaA.
Import QRD.
Import QbGs.
Import QcWQ QRN Qbvi QaL9 QST QdE QBd QLX Qwx QTd Qaj QaBF QJW QMd.
Import QRp QAj QRn QaQ6 QIs QVd QTf QJR QaL.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).




End Sites.
End QaR3.

Module Qakx.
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
Import QeH Qaz.
Import Qbyc Q2g.
Import Qkv QabE QcV Qc4 Qac.
Import Qco.
Definition system_launch_operand {F}(sys:state 64 F):=forall target,has_word sys(strlit "target")target ->forall launch,
reached(function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
memory launch target=memory sys target ->installed_index_miss launch target.
Definition prior_system_operand {F}(start sys:state 64 F):=forall b first target,
reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->after_system_return beacon_args b after_beacon first sys ->
has_word sys(strlit "target")target ->memory sys target=memory first target.
Theorem initialized_system_launch_operand input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock sys ->prior_system_operand start sys ->system_launch_operand sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(system_beacon_operand input ctxt s0 k sys lower target D Sys Name T U P)as(b & B & From & Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys (path_mapped _ _ _ _ M B) From)as(first & First & Frame & Cases).
apply(Miss process_launch_tail launch (reached_trans _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End Qakx.

Module QcnM.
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
Import Qay QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt QeY Qan QbC Qbo QbH.
Import Qab Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import QJK QhT Qbh Qao.
Import Qf9 Qaj QgZ Qah Qc8 QcL.
Import Qcp.
Import Qa6 QFl QWQ Quk.
Lemma receipt_counter_other_word {F}(s t:state 64 F) bo off n name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->
evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add [gas_load(strlit "bo")n;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo") bo n Bo) as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word s _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(offset_equal bo off n Fit Bound) Eq).
Qed.
End QcnM.

Module QduC.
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
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qjn Qb7 Qbu.
Import Qtg Qkt.
Import Qaye.
Import QaLv QdE QcnM QcnL QaBL QaG QbY Qh2 Qf9 Qah QZ QcL Qc8.



Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).






End Pointer.
End QduC.

Module QVL.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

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
Lemma stable_storage_after_rows {F}(s u:state 64 F) bo arr pl rows n bs c raw stable read ptr:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
caller_path stable_push_mark stable_push u after_receipt_rows s ->
eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord ptr) ->
vector_storage_frame u ptr read.
Proof.
intros M ((Bo & _ & _ & _ & hp & H & Foot) & Slot & Peer & Stable) Path Operand.
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
pose proof(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old & data & count & cap & Ho & Words & Pos & Size & Head & (End & Limit) & Sep).
unfold heap_ptr_at in Ho;rewrite H in Ho;injection Ho as <-.
destruct(stable_push_after_copy s u stable_site hp M H Limit At eq_refl)as(Credit & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(prefix_global_binding k _ (preserves_key_sound k 5) _ _ _ _ _ Path (proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top & T & Gain & TopLimit).
pose proof Peer as(h & pdata & pn & pc & Hpeer & _ & _ & _ & _ & _ & Psep).
unfold heap_ptr_at in Hpeer;rewrite H in Hpeer;injection Hpeer as <-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo).
assert(SU:gas_cell u bo 72=Word stable).
{ unfold gas_cell;rewrite Keep by(apply(proj1(Psep _ (or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(read_stored_scalar u _ _ _ (gas_address_eval u _ _ _ CU) ltac:(rewrite D;exact(proj1 Slot)) SU)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as <-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W & X & Y);unfold vector_words,gas_cell;split;[|split];rewrite Keep;
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old & Hdr & Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.

Lemma separated_storage_slot {F}(s:state 64 F)l P:
mapped s ->vector_storage_frame s l P ->returning_log_slot s l P.
Proof.
intros M (hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Example raw_loop_receipt_path:
enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) /\
excludes_site raw_push_mark outside_transaction after_receipt_rows=true.
Proof. vm_compute;split;reflexivity. Qed.
End QVL.

Module QcWR.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM8 QKk Qcj QL5 QFi QJd Qdv QdR QkF QwV QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM7 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCC Qbm QbX QbF Qoo QaI QaC Qaj QY QbN Qbc Qf9 Qah QZ.
Import QLD Qb3 Qao QwV.
Import QNa QNQ QiQ Qab QNp Qkm.
Import QdK QKy Qqs Que QLV QN9 Qce Qcl QaN QeT.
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
Import QVL QcnM Qwx QaBF QawF QwB QNW QI2 Qke QFl QLi QJK QLX Qdx QbU Qap Qgg QcK Qch QalA Quk Qbt.



Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(word_points_to word(memory s word)).










End Receipt.
End QcWR.

Module QaR4.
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
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qjn Qb7 Qbu.
Import Qtg Qkt.
Import Qaye.
Import QaLv QdE QcnM QcnL QaBL QaG QbY Qh2 Qf9 Qah QZ QcL Qc8.
Import QduC QcWR QzQ Qap Qak Qpc QZI.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).










End Pointer.
End QaR4.

Module QaS9.
Import Base.
Import words.
Import panLang.
Import panSem.
Import QaQ6 QaR4 QcWR QaR3 QIs QRD QaL QAj QJR QVL QJW QaG QQ.
Open Scope N_scope.

Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).













End SharedLoop.
End QaS9.

Module QLr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QgL Qaw Qcm Qpw QoG Qbh Qez QcL Qh1 Qf9 QbF Qn5 Qk9 QaV Qbr QG QJ QQ Qav Qaa Qak QaP Qai QU Qax Qae Qac QY QhZ Qkt Qe0 Qas QZ Qab Qa7 QaE Qa5 Qaz Qd4 QN QT Qaf QbZ QfS Qho Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition ordinary_wrapper_fields {F}(site:state 64 F) bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=
has_word site(strlit "m")msg /\gas_cell site msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)builder_key=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
message_tables_owning site bs tx msg fence first(fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo /\len=receipt_region_size bo arr)) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Theorem initialized_wrapper_entry_fields input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start invoke_message site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
let s:=set_locals ls(dec_clock site)in evaluate(message_wrapper,s)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
ordinary_wrapper_fields site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv (Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Here:reached QG.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed & Root & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Here)as(q & out & Mark & Out & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & MsgEnd & FirstEnd & Bs & _).
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Path)as(owner & Owner & Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_ & _ & Ix & hp0 & d & parts & records & zones & keybuf & fl & _ & _ & _ & _ & _ & KeyEnd & _).
destruct Ix as(hi & journal & kb & items & row & _ & _ & Buf0 & Align & Order & _).
change(FLOOKUP(globals site)builder_key=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as <-.
destruct(message_entry_arenas start s lower M (declaration_base _ _ _ D) U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(h & fp & sp & A & O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:has_word s(strlit "msg")msg).
{ destruct Enter as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal (fun v=>option_map (fun data=>fst(snd data)) v) Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite <-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O (ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+ constructor;try assumption;[split;lia].
+ split;[exact Key|split;[exact Journal|split]].
* exact Tables.
* exact(withdrawal_catalog_before_same_frame site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) eq_refl Cat).
Qed.
End QLr.

Module QMW.
Import QKn.
Import Qkd Q0N Qni.
Import Qbk QIx QPE.
Import QOX Qk3.
Import Qtg Qbl QoJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QgL Qaw Qcm Qpw QoG Qbh Qez QcL Qh1 Qf9 QbF Qn5 Qk9 QaV Qbr QG QJ QQ Qav Qaa Qak QaP Qai QU Qax Qae Qac QY QhZ Qkt Qe0 Qas QZ Qab Qa7 QaE Qa5 Qaz Qd4 QN QT Qaf QbZ QfS Qho Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QLr QNu QMb QaLv QHB QaFS QAr QaQ Qhu Qc8 QaY QoA QKF QbHY QEi Qah.

Import Qbb Qar Qam QfL.

Lemma message_interval_shrink {F}(s:state 64 F)bs tx msg fence first regular lo base arr:
w2n lo<=w2n base ->w2n base<=w2n arr ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular lo arr) ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular base arr).
Proof.
intros Low Hi (hp & old & fresh & warm & Ptr & A & Cap & Bs & Tx & Fence & Msg & End & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R & Apart);split;[exact R|].
intros b len d size [Reg|(-> & ->)] Seg;[exact(Apart b len d size (or_introl Reg) Seg)|].
pose proof(Apart lo (receipt_region_size lo arr)d size (or_intror(conj eq_refl eq_refl)) Seg).
unfold segment_apart,receipt_region_size in *;lia.
- intros b len [Reg|(-> & ->)];[exact(Bounds b len (or_introl Reg))|].
pose proof(Bounds lo (receipt_region_size lo arr)(or_intror(conj eq_refl eq_refl))).
unfold receipt_region_size in *;lia.
Qed.

Definition beneficiary_watch {F}(s:state 64 F)(a:word 64):=
exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.

Import Qd8 QxQ QIM Qhv Qap QdJ Qbd QyD Qrl QJr QNc QtL QbS.
End QMW.

Module QaR5.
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
Import panLang.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg QbG QT.
Import QaP QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qme Qax Qby Qn6 Qat ProtectedGlobal QaW Qao Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QhZ QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG Qbu.
Import QXp Qamr Q9A Qn1 Qkt QcC QJZ Qb3 QkO QGq QbZ QMd.
Import Q2r QLg Qf9 Qah QfL Qbb Qi6 Q7M Q71.
Import QdE.
Import Q9Y.
Import words.
Import Qn1 QkO Qaf3 Qm8 QJM QbZ Qme Qab Qaa Qai Qao QGq Qb3 QQj QhZ.
Import QFV Qc4 Qet Qb1 Qkt QeH QfS Qa5 Q0l.
Import QuE QoC Qso QMd Qi6 QcC QEK QlX Qs7 Qdz QaZ Qkv Qcz Qtg Qbu QaP Qau Qbx QdW.
Import QaFB QdH Qpw Qaw Qcm Qar Qdp QjZ Qbe QbT Qbd Qa2 QaJ Qa3 Qaz QY QU Qac QaD QN QT QJ Qaf QQ QG Qad QbG Qam.
Import QayY Qb6 Qhw QaA Qb8 Qnj Qdl Qrd QbW QeL Qfk Qhj QaR QaG Qxy Qws QbJ Qcq QaX Qbj Qae QZ.
Import Qas.
Import panSem.
Import QbJ Qbd QbT Qbe Qar QaH QaR Qa2 Qa3 Qad Qef QaX Qam Qcq Qe8 Qcr Qe0 Qb2 Qko QQ QY QaJ Qak Qab Qa5 Qaj Qae.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import QeH.
Import Qet Qcd Qd2 QdC Qe0 QaE.
Import QzE.
Import Qbd Qa2 Qar Qaz QaH Qei Qgx Qam QbG Qae.
Import alignment.
Import Qx3 QaDl Qcr QaH QbJ.
Import Q6m QL7 QaP7 Qaf3 Qkt Qm8.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QbF.
Import Q4x Qy4.
Import Q17 Qpx.
Import Q4M Qf9 Qbr QaV Qky QST.
Import Q7L QahK Q2r QLg Qah QfL Qbb QHw Q57.
Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import QU Qav Qak Qbc Qcj QaP QcV Qb3 Qqn QlX QtK QEK QmD QY Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import QhZ QMd QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh Qbz.
Import QH3 QdH QbJ Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qagq QFU.
Import Qao Qme QbZ QcC QaA Qau Qcz Qai.
Import Q6m QdE.
Import QaOi Qame Qad1 Qafj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

 
Theorem guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->

evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
block_environment_rows en bs bo ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start QcC.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (layout_add_gap m bs pl rows n bo arr ts log buf _
(include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))
(fresh_tables_avoid_gap start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) EnvRows ltac:(lia) BoArr ts log buf G)
KeyLo KeyBo)) Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo (eq_trans Old Word) Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold has_word in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold has_word in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(fresh_call_block_frame start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold heap_ptr_at in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Ob|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QaR5.

Module QaR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn1 QaPf QaOi Qao2 QaML QEi QaMC QL7 QnZ Qa5 QaKI QJY Q6m Q7M QalW QUz Qaf3 QcC Q7L QJ Qaf QG QU QN QT QdE QQ Qab Qaa Qak Qav Qy4 QHw QaL QlR Qf9 Qaz QfB Qam Qk9 QTD Qoo QaPY Qan Qae Qad Qme Qao Qai Qap QaK Qb3 QaHo QaMa Qcd QaE QbJ.
Import QaP QJZ QaPZ Qck Qbr QbF QaV QXp.
Import QaFS QfS Qar Qx3 QbW Qm8.
Import List.
Import words alignment.
Import lemmas.
Import Qx3 QnO QnU Qds Qcw Qd7 Qlp Qff Qe3 Qcb Qap Qak.
Import QB9 QUy QW3 Qp3 QKz QUP QcT Qav QU0 QVt Qfy Qbg.
Import QJY Qag.
Import QVg Qma QXo QWo QHw QaL Qkm Qax Qby Qn6 Qat ProtectedGlobal QaW Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QFU QnZ Qdr QmD.
Import QZX QQQ QX2 QUz QLP Qb7 QZG.
Import QXp Qamr Q9A QJZ.
Import Q2r QLg Qf9 Qah QfL Qbb Q7M Q71.
Import QdE.
Import Q9Y.
Import Qn1 QkO Qaf3 Qm8 QJM QbZ Qme Qab Qaa Qai Qao QGq Qb3 QQj QhZ.
Import QFV Qc4 Qet Qb1 Qkt QeH QfS Qa5 Q0l.
Import QuE QoC Qso QMd Qi6 QcC QEK QlX Qs7 Qdz QaZ Qkv Qcz Qtg Qbu QaP Qau Qbx QdW.
Import QaFB QdH Qpw Qaw Qcm Qar Qdp QjZ Qbe QbT Qbd Qa2 QaJ Qa3 Qaz QY QU Qac QaD QN QT QJ Qaf QQ QG Qad QbG Qam.
Import QayY Qb6 Qhw QaA Qb8 Qnj Qdl Qrd QbW QeL Qfk Qhj QaR QaG Qxy Qws QbJ Qcq QaX Qbj Qae QZ.
Import Qas.
Import panSem.
Import QbJ Qbd QbT Qbe Qar QaH QaR Qa2 Qa3 Qad Qef QaX Qam Qcq Qe8 Qcr Qe0 Qb2 Qko QQ QY QaJ Qak Qab Qa5 Qaj Qae.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import QeH.
Import Qet Qcd Qd2 QdC Qe0 QaE.
Import QzE.
Import Qbd Qa2 Qar Qaz QaH Qei Qgx Qam QbG Qae.
Import alignment.
Import Qx3 QaDl Qcr QaH QbJ.
Import Q6m QL7 QaP7 Qaf3 Qkt Qm8.
Import QXp QNZ Qeu Q0m QGw QbP Qjn QaY.
Import extra.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QbF.
Import Q4x Qy4.
Import Q17 Qpx.
Import Q4M Qf9 Qbr QaV Qky QST.
Import Q7L QahK Q2r QLg Qah QfL Qbb QHw Q57.
Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import QU Qav Qak Qbc Qcj QaP QcV Qb3 Qqn QlX QtK QEK QmD QY Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import QhZ QMd QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh Qbz.
Import QH3 QdH QbJ Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qagq QFU.
Import Qao Qme QbZ QcC QaA Qau Qcz Qai.
Import Q6m QdE.
Import QaOi Qad1 Qafj.
Import QMb Qame QaR5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

 
Theorem guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached QG.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->block_environment_rows e bs bo /\environment_table_interval e bs arr /\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a /\
w2n sponge_frontier<=w2n a /\w2n a+8<=w2n he /\heap_ptr_at e he /\w2n he<=w2n heap_limit /\
forall q t,reached tx_body en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\beneficiary_position t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path price_before_environment)as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia) Mf Seed Low Sponge ltac:(lia) ltac:(lia) Rows ltac:(lia) ltac:(lia) Arr)
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(reached_trans _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.Q7L.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(entry_beneficiary_geometry input ctxt s0 k lower en D U P At Te)
as(be & actual & ben & Word0 & BenLo & BenHi & BeEnd & Loc).
set(a:=(be+n2w 32)%w)in *.
destruct(Loc _ _ ToP)as(BeP & Bo0 & Lbs & Lsk & Lj).
rewrite BoP in Bo0;injection Bo0 as <-.
pose proof (proj1 L)as(h & old & fresh & Ptr & Align & Cap & BsTop & TxTop & BsName & TsName & _).
destruct(output_storage_key_binding input ctxt s0 k out admission_binding p D Ro Site)as(owner & Owner & Sk).
rewrite BsName in Owner;injection Owner as <-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len [[[[[_ H]|[-> _]]|[-> _]]|[-> _]]|[-> _]];lia. }
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;left;split;[apply QfB.active_key_region|exact H]. }
destruct(price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia) BoP J Sponge ltac:(lia) Arr ltac:(lia) Fl ltac:(lia) Low Size Fit Sender High Own Q L Qs Ls C Above Empty)
as(Le & Frame).
assert(Covers:reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)))by(left;right;split;reflexivity).
assert(Inside:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))a)by(unfold contained_word;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA) ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput) ltac:(lia))as Kp.
pose proof(proj1 Le)as(he & _ & _ & He & _ & HeCap & _ & TsEnd & _).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(mark_block_rows e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size (or_introl(or_intror Owned)) Seg).
- split.
{ refine(layout_environment_interval e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia) Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first [split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X & Y & _ & _ & Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as <-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End QaR6.

Module QbzH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0l QbZ Qb2 QdY QG Qc4 Qb1 Qa5 QcV Q4K Qns QmX QC0 Qcd Qoj Qbb Qah QQ Qak Qaf QJ QN QT Qab Qaa QU Qav Qai Qap Qaz QaE QY.
Import Qkv Qakh Qaal QqA.
Import Qac.
Import Qbu.
Import QaL.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QbI QuE QbyT QaXO Qdz Qah Qnw QoC Qb3 QaZ QG QQ QN QT QJ QaP Qai Qab Qf9 Qaa Qag Qa5.
Import alignment.
Import Qc4 QcV QdM QNK Qcc.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QaA Qfr QaZ Q1G.
Import Qfz Qb1 QdW.
Import words alignment.
Import Qx3 Qxy QnO QnU Qds Qcw Qd7 Qlp Qff Qe3 Qcb Qap Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz QaD Qb6 QaG.
Import QB9 QUy QW3 Qp3 QKz QUP QcT QU0 QVt Qfy Qbg QbG.

Import QVg Qma QXo QWo Qkm Qby Qn6 ProtectedGlobal QaW Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QnZ Qdr.
Import QZX QQQ QX2 QUz QZG.
Import QXp QNZ Qeu Q0m QGw QbP.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn.
Import Q4x Qy4.
Import Q17 Qpx.
Import Q4M Qky.
Import Q7L QahK Q2r QLg QfL Qbb QHw Q57.
Import Qagq QaJu Qk9 Qcd.
Import QaJ7 Qtg QBu QCO Qet Qb1 Qkt.
Import QM2 Qhv Qazk QaDQ QaBG.
Import QaGe Qat5 QJY QLP QaIQ.
Import Qafv.
Import QalW Qn1 Q7M Qamd QJZ Qag6 Qalq.
Import QFw QaNt QaL9 QaMM QST.
Import QdE Qaye QaLv.
Import QNu QuE Qkv QoC.
Import QHB.
Import QaDv QaMa.
Import QEP QaO QaF Qag Qf9 Qax Qdy Qce QbF QZ Qbr.
Import Qah9 Qnw QTW QV7 QbB Qah.
Import QGq QSd QaZ Qbm.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qan.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP QcV Qb3 Qqn QlX QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import QhZ QMd QbJ Qas QdH Qez Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qme QcC Qa5 QaL QcI Qao.

Import Qnw QuE.
Import QJh QQ2 Qc4 Q7K.


Open Scope N_scope.

 
Theorem timed_beacon_system_at_invoke2 input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached QG.entry_call start beacon_call_site b /\lower<=clock b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\lower<=clock sys /\
globals sys=globals b /\memory sys=memory b /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(reached_transaction_history_path start en M Ren)as(init & head & ordinal & ls0 & val & last & Seen & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Ti.
destruct(before_loop_system_returns input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia) ltac:(lia))
as(b & bret & h & hret & Rb & _ & Beacon & _ & _ & Ch & Hist & Ci & _).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S & A).
pose proof Beacon as Run;rewrite A in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid0 & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(function_body guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as Eq;subst pc.
assert(Rsys:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Rsys)as Tsb.
destruct(timed_beacon_witness_catalog input ctxt s0 k b _ lower D Rb Rsys ltac:(lia) U P)as(bo & arr & pl & rows & n & bs & cell & Ws & Pl & Sp & Lo & Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QbzH.

Module QY6.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import QaA QaMC Q8o Qf9 Qah QbI Qav QGG QEi QaEv Qap Qak QaP Qbb QaE QaBf QQ Qab Qai QJ QoC Qaa QG Qbv Qad Qao.
Import QN.
Import Qnw QFw.
Import QaPf Qb3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition kloop_word {F}(start:state 64 F)lower:=forall b initial be,
reached QG.entry_call start first_system_site b ->reached QG.entry_call start(Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.

Theorem entry_beneficiary_geometry_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->kloop_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)
by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.

Theorem entry_beneficiary_word_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
returning_environment_word start lower ->kloop_word start lower ->
reached QG.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,memory en(be+n2w 32)%w=Word key /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(entry_beneficiary_geometry_k input ctxt s0 k lower en D U P At Cut)as(be & bo & key & W & H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End QY6.

Module Qaid.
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
Import Qmz Qwb QdL QbS Qav QeX QaS QbM Qbf.
Import QnN Qpk QbB Qb4 QE6.
Import Qqi QGS QqV QGm Qnx Qcu Qdy Qax Qwy Qj8 QeE Qu0 QgC QgN QdN QbA QKw Qbm QaI.
Import QFA QaF QaO Qlu Qjy QpP Qag QfC Qau QEs.
Import QrK QeY QbC Qbp Qcc QaP Qbt QmR.
Import Q4P.
Import QU.
Import QHT Qhb QnL QaC QZ Qa4 QbL QaK Qa9 QcZ Qaa QFD QpQ QcY.
Import QGU QKu QEy Qjx Qah Qcn QbH Qdb.
Import QsT QgH Qao QUH QOv.
Import QfH.
Import QI8.
Import QY QT Qfg Qaq Qaj Qyc Qai Qev QHz QjI Qaf QJ Qac Qco Qof QN QG QoS QQ0 QoU Q3x.
Import Q3Z QPM QYB QeS QkX Qd3 Qca Qo9 QpK QhD QhK QSz Qe2 QQ Qak Qab Qan QBz.
Import Qrw QqP QCk.
Import Qpm Qd6.
Import Base.
Import SourceSemantics.
Import QH1 QT Qym QU Qap Qak Q1i Q29 Qrg QaE QQ QcZ Qa7 QeK Qab Qai QeM Q0k Qaf Qan QJ Qbt Qaa QN Qhr QG Qaz Qbv Qao QUI.
Import Qp6 Q3h QY Qaq QbA QaK Qev QOv Qpm Qe6 QdO Qd6 QQX Qb6 Qag.
Import Parameters.
Import extra.
Import QKV QWb Qbg.
Import QjI QhK QBz.
Import QQR QUp QPj QGk QF4 QdO QbH Qn4 QmH Qvn QCH Qa6 Qav.

Import QxC.
Import Qjz QQ0 QLN.
Import QeM Q6x Q3t Q5O Qr5 Qfg QoU QqF QeK Qkj QcM Qay QoS Q5y Qai Qfb Qco Qof Qd6 QeS.
Import Qac QcZ.
Import Qo9 Qa9.
Import QXq QUH QSB QrK QpK QZ Qpm QaK QQ.
Import QsT QfH QbL Qcj QaC QaY QaF.
Import QeY Qbt Qag Qev QN3 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjx QKu Qyc Qaq Qah Qcn.
Import Qaj QqP QY Q1D.
Import QGZ Q6A.
Import QEy.
Import list.
Import Q0M Qjx QiV QtV Qq3 QTS Q0C Q3u Q3v Q3w Q3g Q4g Qr5 QqF Qlv Qg9 Qdb Qkj SiteEm.
Import QKu QGZ Q5B Q5S Q6a Q6l Q6z.
Import Qyc.
Import QHz QHT QMm QMa Qpm QxC QoS QpK.
Import QFA.
Import QsG QXq QgK Qmz QLe.

Import Qeq QoP Qco QhT QBb QaA Qau.

Import Qmk QiO QaB QDJ.
Import QDQ Qmt Qeg QgV QDo Qrk QpI QaH.
Import Qks.
Import Qya Qna QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.

Import QRW QcZ Qpk.
Import Q8C QOR.
Import QyC.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QaK QhP QaS Qbf QJ Qac.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qaj QeB Qim Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5.
Import QdV Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdN Qhp.
Import Qvw.
Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QaC QfH Qcn Qlu Qcu QwF Qca QbA.
Import Qnx QCV Qfs Qc5 Qa6.
Import QHN Qv7 QnN.
Import Qi0 Qnl Qdo QqU QbD QcW Qjy Qfg QEw QFz.
Import QhB Qqi Qij QeE Qb4 QG Qaf Qav QbB Qak QdL Qax.
Import QCW QJC.
Import QvL QWz Quz Qj4 QE6 QbM QeS QkG QBz QYx Qdy Qdm Qec QNT Q2I QPs Qxx Qv4 QRZ Qe6 QhV QiW Qdk Qfb QPz.
Import Q62 QjF QrS QxJ Qku.
Import QTp Q2p Qss QbS Q63 Q6y Q6T QLT Q6U Q64.
Import QH4 QE1 Qql QiE.
Import Q0P QJi Qct.
Import Qtw QaP.
Import Q9T QCx QIa QYb QMV.
Import QVU.
Import QOf.
Import Qy3 Q3y Q0p QkC Q7l.
Import QhK Qai QuN QNj Qxv.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QCc QzC QuQ QnN Qfb Qpk Qxx QxC QjI QUp QaaC Qaan QeS Qaao QAz Qqi QkG Q9U QlN Qoq Qow Qo0 QoD QyO QgQ Qb1 Qdk.
Import QaaD.
Import Qjz QEA Qxr.

Import QQR Qeq QPM QRW QPj QdO QhK QG QQ QT QN QJ QZ Qav Qak QU QY Qaa Qac Qev QkX Qe2 QCH Qvn Qp2 Qn4 Qpg QPN Q2O QBO QtR QBN Qan QIz QnT QuN QMV QBz QyC Qai Qd3 QbH Qaf QmH QF4 QGk Qah Qcn QNj Qxv.
Import QaK Qag Q2C QCx Qsx Qaj Qbf Qc5 Qec QaU Qfs QiE QhB Qdo QaS QaF QaO Qaq Qfg Qax QbO.
Import QAJ Qwi QkC.

Import Relations.
Import Ql1 QKv Qb4 Qwi Qai Qfb QaP QeE Qtw QbM Qbf QU QaK QZ QbE QiW Qec QbD Qaa Qab QYb QY QbB QdL QbS QAJ QMc Qqz QaS.
Import Qy3.
Import QxJ Quz QeS Qpk QuQ Qs5 QvL Qdm.
Import panSem.
Import QFr QbE QvL Qs5 QcW Qax Qj8 Qd6 QdN Qnx Qaq QZ QY QbD QaC Qac.
Import QEw Qcu.
Import lemmas.
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.
Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Import Qmy.

Import QhG.
Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.


Import QlY Qcn.
Import QwC QjA QlA QbH Qne.
Import Qc2.

Import QIf QI3 QdN Qt8 QjJ QaK QeP.
Import QED QNX Qvw Q3e QMN Qmt QjL QiW Qbf Qfs.
Import QqX Qg1 Qea Qcs Qel QdV QbC QaB Qba Qmd Qyn.
Import QLb.
Import QNF QtP QsD Qnz Q3V Ql7.
Import QIP Qbo Qnu QZm.
Import Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug Qm2.
Import QgK QRE.
Import QpV QPC Q5x Qf2 QZy.

Import QEv.
Import Qna Qai.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkf Qhf QaI QaC Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qau Qfn QrD.
Import Qlm Qr2 Qb7 Qcc QuK Qk1 QbA Qa5 Qbs Qat Qez Qcv Qem QlU Qao.
Import Qti.
Import Qu7 Qvv QvI Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjo QbL Qqe QG QbS QJ.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qad Qca.
Import QaW QcY Qqw Qkq Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1 Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgV Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qac Qag.
Import Qzr QmY Qjp.
Import Qur Qp7 QmM QaL Qbu Qqr.
Import Qxn Qb5 Qre Qxd Qan Qbt.
Import QwA QEC.
Import QJl QGY.
Import QIc Qic.
Import QXc.

Import QJp.
Import Quz Qct.
Import QgR QMV Qb4.
Import QiE.
Import QkG QxJ Qi0.
Import finite_map alist.
Import QN QT QJ Qaf QU.
Import QpL.
Import QaM.
Import QbR.
Import Ql7 QcX.
Import QDA QcB.
Import QDv QG.
Import QlS Qru QEr.
Import QjK Qan QlA.
Import QiQ Qbn QEj QaB QY.
Import Qda Qaq QEM Qao.
Import QrH Qhb Qag QbS.
Import QQ QyZ QGI QbL.
Import Qc2.
Import QlY QcY Qbo QbH Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA QwC.
Import QeX Qbc Qaa QbM Qbf QoB.
Import QmT Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qo0 QG Qax QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY Qb3 QEJ QtO QWx QJw.
Import QHX QrV Qr3 QHY.
Import QuY QAX.
Import QXD QRY QSn QzD Qpc.
Import QYH Qyj.
Import QZw Q0h QJA QPy Qao.
Import QgF QZC Q0I QOz QIO.
Import QbM Qbf QpO QrM QY QdG QbB QfG.
Import Qtz.
Import QiW QbD.
Import QeQ Qoc QMc QKR.
Import Qdm Qf4 Qxo QIj QtU.
Import Qx8 QmT Q0i.
Import QeS QhB.
Import QNj.
Import QFI.
Import Qan Qaf Qcx Qiy QnX Q8v Qh8 Qd3 QnS ProtectedGlobal Ql4 Qd6 QiJ Qsr QsG Qay.
Import Qbo Qaa QaP QOd QhL QiC QcM Q1A.
Import Qae Qat QN QU.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau Qez.
Import Qda Qgb Qj6.
Import alist.
Import panProps.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qig Qd0 QjD Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie Qit Qkr.
Import Qjl Qjs.

Import QlS Qtt QlA Qih.
Import Qsd Qsr QgY.
Import QbM.
Import Qs0 Qsl.
Import QtG Quh QuP.



Import Qhz QoE Qfn QhX.
Import Qvx QxS.
Import MessageFields QgP.
Import QF2 Qi4.
Import Qzo.


Import QOL.


Import QFL.
Import QGe.
Import QJL.
Import Qd3.
Import QOl Qck.
Import QGE QaB QaC QaI.
Import Qty QPR QPX QEI.
Import Qgy Qpy QgT.
Import Q8P QSe.
Import QHa.
Import Qe6.
Import Qc5 QLm.
Import QmT.



Import QFI QXL QiO.
Import QB7.
Import QkG QLn.
Import QLv QGa QEm QsJ QrG.
Import QMh QJi Qct.
Import QAb.
Import QKv QkY.
Import QIA QFF Qjw Qm2 QEx.
Import Q9b QE1 QH4 QMV QNj.

Import Q9V Qmk Qss.
Import Q2l Q2m.
Import QG7 Q2z.
Import QJ3 QNI Qt4 Q5M Q5v.

Import QeI Qhl QpZ.
Import Q9m QJS QiN QhB Qip Ql3 QcW Qq8 Qij Qdo QiZ.
Import Qk4.
Import QDW QD1 QDn QE7 Qm9 QET Qj7.
Import QPY QSc QSy.
Import Q87 QLd.
Import QwH Quq QpI QiE.
Import QOR Qxv Qdy QeE.
Import QPp QaaE Qql.
Import BBJump Qabi QxP.
Import BBSwap Qabz.
Import QP1 QabX Qwi Qsx.
Import QQc QacX.
Import QQd BBPc.
Import QNk Qacy Qro.
Import QIL QacY QacZ Qac0 QQb QuL QyC QCm QLp.
Import BBCopy QHc.
Import QgQ QdK Qqy.

Import QIS QZW QeY.
Import Qvk.
Import Qr1 QLS QKe QBt QPA Qlj QiL.
Import QJQ Q3J Q2N QG5 Qft QPI QXb Q2n Q3K Q3L.
Import Q3X Qdb.
Import QXs Q1f QXr Qui.



Import QC8 Qg1 Qrk Qmt QjL Qu4 Qa0 QpT QF8 QDI QsI.
Import QZV Qok.
Import Qem Qc2 QAS QKb.
Import QdB Qhi QaQ.
Import Q21 QZe QRL QdO QW4 Q1U QIq Qqo QqV.
Import QIw Q25 Q4i QZK QZq Qvg QeM.
Import Q26 QZY.
Import Q1I Qi0 QGD Qmg.
Import QK7 Qnl.

Import Q4j QKB QHC QJm Qru QHP.


Import QI6 QMC QxB QzM QlY QjA Qnz QsD Qnu QtP Qwf Qmy Qcu Ql7 Qci QgK.
Import Ql0 Qcc QbV.
Import QLq QTZ Qy8.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.
Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.

Import Quw QlQ.

Import QbU QlG.
Import QnM.
Import QxN QEd Qa3.
Import QBi QAe Qvo Qc6 Qbh QBJ Qa7 Qbv QaE.
Import QBR Qwj Qzx QDj Qzn Qvq Qph Qog Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qas QgW.
Import QFG QBc QFb QzJ QcR QCi QB8 QCq Qht QAN Qri.
Import QxI.
Import Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb QuG QFc QqG Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0 QyI.
Import QGC.
Import Qa2 Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QFN QiL.
Import Qr1 QLS QZo QKL QKe.
Import Qel QIS.
Import Qbk.
Import Qf2 QiD.
Import QWC.
Import Qiw QBt.



Import Qi4.
Import QgT Q2j Qo3 QG1.
Import QZ5 QEI Q54 Qpy.
Import Q4S.

Import Q27.
Import QNH Q5Q Q5e Qpz.
Import SiteEm QnW Qot QiC QoR PlacedSites Qm5 HandlerFam3 Qnf QoF QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qbq QoV Ql1 Qlc Qoe QhI QeB QhH Qbp QoK QoI Qf3 Qoh QnF QgS Qe5 QnV QoN Qjk QkJ Qls QjR Qpn Qoy QeF QdD Qmp Qo5 Qjv QhC QoX Qoz QoQ Qkj CoreSites3 QaA Qnc Qom QkK Qta Qtf Qcj QlP Qla Qg9 QsC QvC QmS QiV.
Import Qq3 Qyf QoW Qvs QwT Qx2 LinDom LinRel Qxi Qes Qtu Qyv.
Import Q5D Quv.
Import QJQ Q6V.


Import Q6C Q8m Q7G Q7H.
Import Q6B Q7X Q7I QHP.
Import Q5T Q7Y QAl.
Import QbP Q4A Q4B QKt.
Import Q8n Q5C.
Import QbX QaV.
Import Qtw.
Import QKj.
Import QKU Qu9.

Import QdK QeT Qdg.

Import Qob.



Import Q1X QLH Qbg QIC.
Import QDH QW5 QYp Q8l Q5d Q8W.
Import Q8X.
Import Q7J Q7Z QTZ.
Import QZ6 QHJ QIp.
Import QKR Q6e.


Import Q9O.
Import QbQ QiO Qfs Qmk Qug.

Import QGK Qu4 QC8.
Import QQA Qjg.
Import Qm2.
Import Qp8 Qjw QxK.
Import Q9t.
Import Qaaa QJt QRu Qng.
Import Qdb QuH QUJ Qq2 Qn8 Qa1.
Import QUT.
Import QaY.

Import Qiy QiJ QjU QcM Qap QE6.
Import QeY Q4c QbC QdO.
Import QacQ QpQ QjL.
Import QadG Q9k Qab7 Qqy.
Import QF8 Q9G.
Import Qq0.


Import QI7 QOi Qej.
Import Qg0 QNA QAv QAM Qwm Qqj QHs QBf.
Import QsF Qsv.

Import QI6 Qy8 QLq QKB Qa9 QxB QdR QzM Qdv QlY QjA QqX Qnz QsD Qnu QtP Qwf Qmy QdV Ql7 Qci QgK.
Import Qf8 Qvg Q2o QAd QMU QEQ Qb0 Qar Qh4.
Import Qqa Qrm.
Import QDD Qct.
Import QFM QcB QhL Qay Qit QgY QcH Qbc.
Import QAc QMC QRe Qaee.
Import QNC Qaef.
Import Qdk.
Import Qai QNw Qxx Qpk Qfb Qaa Qb4 Qqq QyL Qg1 QtJ Qrk Qmt QcU QbI QbN QjK QaZ QaP Qxm QaK QyZ.
Import Qabr Qih QR3 QSH QfE Qwy Qmz Qwb QiQ QG2 QoS Qlu.
Import QGy QkG.
Import QdN.
Import QP6 Qk1 QJj Qzo.
Import Qg8.

Import QSX Qj8.

Import QUn.
Import QSa QI0 QT4.
Import QHe QUQ QTj QbV QQh QP7.


Import QvA Qb5 QrM.
Import Qpo QsZ Qc5 QbO.
Import QB3 Qqz Qbf Qec QeQ.
Import QpO Qc0.
Import QvV.
Import QvW.
Import QzN QBl Qoc Qtz QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH.
Import Qdm QBM.
Import QDN Qvd QsO Qev Qee QaU Qag.
Import QpP QoB.
Import QaS Qco QeX Qbs Qaf QG.
Import Qak.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof Qck Qx8 QmT.
Import QoU QRQ QFs.
Import QhG Qca QbL QbS QTV.
Import QUA QLa Qkc.
Import QVj Qax.
Import QQu QU2 Qw9 QtT QRF QbE.
Import QVx QTl QQk QFD QLO Qwk QtM QFH QaG Qfu.
Import Qo6 QTm Qqb.

Import Qeg QIF QKi.
Import QmQ QgV.
Import Qr0 QMS QNb.
Import QKs QNg QKl QuQ Qv7.
Import QqU Qku QjF QrS Qfg.
Import QwF QbM.
Import Ql3 QhB Qnl.
Import QKG Qd6 QvL Qs5.
Import Q0w Qbn Qao.
Import Qc2.
Import QpT.
Import QC7 QIy Qvz Qsg QeE QdL QdT.
Import QnN QbA.
Import QgR QPd QQn Quz Qi0 QbD Qj4 QcW Qnx Qcu Qdo.
Import Q0q QNk Qav QHC.
Import QLk.
Import Qda Qdj Qat Qhx Qft QaM.
Import QgB Qcs.
Import QGc QoE Qhz.
Import QGF Qgu.


Import QH6.
Import QDu QcG QbB QaF QaO QfG.
Import QuX QJ QGX.

Import QcY.
Import QS3 QTB QhM.
Import Qad Q4t Qae Qgy Qi1 Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr Q1W QfX Qdw.
Import Qj2 Qji Q4I QjP Qa0 Q5i.
Import Q3m QFy Q39 Q2G QHO QSI QSY Q3r Qpu QqK Q4N Qrc Qba QD7 QcS QQ Qdt Q4s Q0Z QEX QBD QrC QGj Qac Q49 QIk QkD QpA Q4O.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QCa Qsz QCP.
Import SourceAllocation.
Import Q22.
Import Q23.
Import QU1 QPB QYQ.
Import Qg2.



Import QHs.
Import Qlj Qir.

Import QmQ.
Import Q9v QKl QuQ.
Import QKs Qiw Qwm Q00 QAM Qg0 QiD Qmu.
Import QeB Qim.


Import QLj.
Import Qdi.
Import QJS.

Import Q6w.
Import QiT.
Import Qadf Q9y Qw3 QbP Qhv Q5b QabI Q3f Qf3 QjT QAb Qjg.
Import QBY QPv.
Import Q6S QpZ.
Import Qae0 Qag2.

Import Qel QaaZ Qrr QWE.


Import Qy2 QmA QiG Qky QEH Qea QhC Qpz Qic.
Import QFg.
Import QabJ.


Import Qag3 Qh0 Qaf5.

Import QHy.
Import QaMA.
Import Q5z Qql QX8.

Import Qafo.
Import QLe QJ3.
Import Qya.
Import QAS Qc7.
Import QaNp.
Import QoT QazY QIL QLk.
Import QyS.
Import QeK.
Import QdR Q7w QaeM Qaha.

Import QBf Qhz QgS QAv QaI.
Import Qeg Q7f.
Import Qmd Qt8.
Import QQI QAl Q60 Qca QhD.
Import Qady Q7V.
Import Qt3 QgV.
Import QjJ Qaea QeP.
Import Q5P Qae1 Qi7.
Import Q9P.
Import Qp7 QadV.
Import Qadb.
Import Qwk Qw9 Qqo.

Import QGm QPd Qxm.

Import QFA QuN Qd6 QjU Qiy QiJ QFM Qco.
Import Qahk.
Import Qag1 QGI Qhb.

Import QsT.
Import Qqw Qjo Qg8 Qkq QrS QaG Qa6 QbL QwF Qii QdT.

Import QfC QPk Qr7 Qdj QkI QaT.

Import QI8.
Import QqR.

Import Qr2 QmZ QrH QyZ QEM MessageFields.


Import Q1J QGU QpK QnL Qo6 QTo Qo9.
Import QacV Qpm Qev QZr Qqa.
Import Qur Qlm Qk1.
Import QaK.

Import QsS QMx Qsz QtT QMl QHO.
Import Qqt Qaca QIA QCW QSU QzT QdN Qej.
Import QHS Qacv Q9w QxP Qee Qfd Qjy QfH.
Import Q2M QCV Qr0 Qnx.
Import QqU QnN QbE.

Import QGh.
Import QK3 Qij.
Import Qte Qip Qq8 Qqb QiZ QIg.
Import QcW.
Import Qafh Qahm.
Import QCk QEy QqP QqV.




Import QXH Qjw Qm2 Qp8 Q2w Q5Z QkK Qjn.
Import Q7E Qtl Q9a Qo3 Qa0.
Import Qnl Qb4.
Import Qhl QGx.
Import Qacb QMK QcZ Quc.

Import QamU Q28 QmR.
Import QmY Qbt Qs5.
Import QdL.
Import QUo QcY Qfs QpV Qc6 QDD QMP.
Import QkG QQn QED Qdo Ql3.
Import QwH Qi0 QxJ QiN QiE.
Import QlI QE1 QLn.
Import Quz Q4h QhB QacW.
Import QIJ QGa QrG QbM.
Import Q5q QVE QsJ QaQ QqI QEm.
Import QWR QMf.
Import Q9S QLv.
Import QzB QMh Qxv Qdy.
Import QBT QCm QyC.
Import Qrp Qro.
Import Qyx.
Import QLp.
Import QIW.
Import QamT QJe QQb.
Import Q5c QVk QUf Q0O Qa9.
Import QDk.

Import Qg1.
Import Qc5 QGK Qmk QiO QjL QaB.

Import Qa4.
Import Qbo Qne QbH Qj4.
Import Q2F QmT Qbf QbO QaU.
Import Q93 QE9.

Import QbC.
Import Qyn.
Import QaeC.
Import QaeD.
Import QaeR QOq.
Import Qjp Qafm.
Import QbD QiW.
Import QhV Qb5 Qmy Qc0 QjF Qfg QbA Qaq.
Import QEQ QhG.
Import QUX Qug QqX Qnu QwC.
Import QEv.
Import Qnz.
Import QMv Qcn QpP.
Import QaW QIP QTA QvW Q7R QZQ QvV Qdm QvA.


Import QabK QqJ QVF Qcs QbS Qbg.
Import Q51.
Import QgK Qcu.
Import QrD Qak4 QaaR Qaeq Qaaf QaF QaO QgT QgF QdG QrL QJA.
Import QmM Qbs.

Import QPT QIK.
Import Q82.

Import QaoX Qpf Qna QXf QVG.
Import QagK QS0 QZz.
Import QaoH Qnp Q18 Q98 QOW.
Import Q3Y.
Import Qvm Q2q.
Import Qdp Qeb.
Import Qe7 Qfq Qgh QhF Qt2.
Import QcS Qe8 QaC QmU QmF QcE QeN.
Import Qbx QeZ Qp5 Qi2.
Import QjZ Qei QbG Qqk.
Import Qfe Qhk Qs2 QcU.
Import Qe4.
Import Qba QOO QEk Qbp QcP QqB Qcv Qbn Qfx.
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT.
Import Qvy.
Import Qct QsG Q1Q.
Import Qg6 QI9 QgW Qcf.
Import Qup.

Import Qph Qb0.
Import QQC QWO.
Import Qsi.
Import Qh3 QbK Qko Qj3 QIG Qs3 Qd1.
Import Qgo.
Import QDC.
Import QapY.
Import Qas.
Import Qaw Qbi.
Import QcB QcX Qaqf Qe9 QFE Qhr Qfk Qil Qe3 Qff.

Import QJa Qb6 Qia Qcb QcM QhY QkS Qhe.
Import QNZ.
Import Qb8.
Import Qbd.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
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
Import Qaz QeH.
Import Qet Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzE QbT Qbe.
Import Qxc Qbl Qa2 QbJ.
Import Qcm.
Import Qam QaH Qef Qjd.
Import Qbk.
Import Ast HostMemory.
Import QanU QIo Qeu Qhr.
Import Qxn Qb5 Qre Qxd.
Import Qwo QIT QI9 Qd1 Qbl Qca.
Import QakH QbK QLC Qef.
Import QlK Qak7.
Import Qh3 QzF Qs3 Qah7 Qog QacP.
Import Qph.




Import Qp6.
Import QjZ.
Import Qey Qgx.
Import QbT Qbd QeL Qdp.
Import QbJ Qfk.
Import Qhj.
Import QgW Qbe.

Import Qaml.
Import Qao7.

Import Qko.
Import QGl.
Import Qil QcX Qb6 Qia.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 Qul Qa7 Qr4 QvU Qcd QsV QfB.

Import QI1 QUO QTb.
Import QNB Qf8 Qc6 QVp QWa QqE QOF QTF QVq Qqf.
Import Qaz QPa.
Import QGg.

Import QLE.
Import QWP QVr QW2.
Import QXd QXF QPb.
Import Qja Q48 Q6g.
Import Qvj.
Import Qjd QIq Qqo Qa2 Qaw QaR Qlr Qar QaX Qht.
Import Qajz Qak9 Qaik QakI Qb0.
Import QLu Qakg QQC Qaaw Q8g QaoD QqI Qapq QapL.
Import QIG.

Import Qcc QaM QaG QfZ QeZ Qdg QcD.
Import Qbs Qch Qjc Qbz Qf1 Qai QbN.
Import Qgd QfE QbY.
Import QjC Qj9 Qka QhF QcO Qcf QcE QcS.
Import QjE Qg4 Qib.
Import QcF Qfq.
Import Qg3 Qe7 QeN.
Import Qkb.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei Qe4.
Import QcQ Qdt QbG.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qll QmO QkP Qj1.
Import Qrb Qbx QjB Qqh Qi8.
Import Qbw QaD.
Import QaJ.
Import Qdl Qt7 QiS.
Import Qpq Qb8 Qww Qg2.
Import Qa3 Qod.
Import QwK QwL.
Import QwQ Qbu Qb7 Qwq Qem.
Import Qwl Qdc Qbb QcI.
Import QdZ QamN.
Import Qapo Qns Qnq QmV.
Import Qrv.
Import QrZ QhY Qcb QapX Qhe.


Import QJa QFE.
Import QapZ Qapr QNi Qye QSA QJn Qtp QH1 Qbi QKZ QML.

Import QES Qyy Qe3 Qff Q4b QhD Qe2 Qam.
Import QFu QaH Qgo Qzg Qsi Qg6.
Import QDC QhW QakJ Qanh.
Import Qaj1 Qajg Qacu Qj3.
Import QPl.
Import Qba Quy Qpi Qes.
Import Qq5 Qw0 Qcy QbQ QaA.
Import QAn QU9 QTX Qek.
Import Qqg.
Import QG Qarb.
Import QaL Qac.
Import Qamz Qap2 QIu Qfx Qmw QGw QcZ.

Import QaW Qd3 QaS Qag QaF QaO.
Import QbV Qsh Qard QdS Q8Q.
Import Qe9 QgY Qoi Qbh.
Import QbH.
Import QcB.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qad Qrs QGp QhO Qgg QuT Qn2.
Import QmK Qap Qie QcH.
Import QBm Qao QaN QbU Qjr Qcl.
Import QgU QdF.
Import Qfh Qc9 Qly.
Import Qce QcK QhL Qfo.
Import QJS QHS QiN QWE.
Import QpZ Qhl Ql3 Qw9 QaQ Qbk.
Import Qae QbP Qhv QIK.
Import QdR Qyx.
Import QPv Qic QEH Qrp Qaa Qjg.

Import Qah Q2M QCV QapI QB6 Quq Qfs.
Import Q3Y Q2q Qnp.
Import Qy2 Qij Qq8 QqJ.
Import QgC QahY Qcg QKO.

Import Qrm QahB.
Import QrQ Q0N Qav Qak QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import QFz Qea Qel Qais.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import Qagm Qpz QKV.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.




Import QMf.

Import QabH.
Import Qacw QacU Qic QJp Qaby.
Import Qadw Qro.
Import QadN Qadx.
Import Q6R Qakq.
Import Qj7 Qir Qhp QiR.
Import QhC.
Import Qabg Qafg Q7D QyS Qya Qna.
Import Qaf4 Qjv QhH Qe5 Qaiq Qajh Qt4 QOq QEx QV9 QYy QIc QkY.
Import QdR.
Import QBT Qan4 Qair QMg.
Import QEH QPv QAb Qjg Qai5.

Import Qi9.
Import Qni.
Import Qaip QzB QWR.
Import Qrp.
Import Qamb Qm9 QaoS QaoT QaoU QLp.

Import QwH QeI.


Import QadM QQk QtM.
Import Qhn.
Import QaoG QU1 QsS Qlr.
Import Qhz.
Import Qor QFP.
Import QI5.
Import Q9R Qi4 Qadv QTm.

Import Qfw Qhq.



Import QanV QJE QtT QMx.
Import QlY.
Import Qw9 Qwk.

Import QqI.


Import QnL Qqa.
Import Q97 QsT Qrw.
Import QpZ.
Import Qaj2 Qam7.
Import QYQ.
Import QHj.
Import Qgy Qm4.
Import QfZ Qfj Qkl Qha.
Import Qji Qj2 Qi1.

Import QjP Qpu.
Import Qdw.
Import QqK.
Import QlB Qsy.

Import QGo.
Import QCe QpA.

Import QsL Qagb.
Import Qdt QSY QHO.
Import QTu QSI QaiE.
Import Q3M Qsz.
Import QJo QIQ QJv QJB Qtm QFe.
Import QoY QHr.
Import QfX QJk Qrc.
Import QJG QJy.
Import QKc QiX QB4 QJ6.
Import QHu QBq QCz QiU QKE QKh QJ7 Qn0 QJP Qsk QuZ QAA Qh7.
Import QMH QMI QKT.
Import QM0.
Import QNe QM5.

Import QNV QM1 QNO.
Import Q4u QOr.
Import QQV.
Import Q7e.
Import Q7y Q6N.
Import Qg2 QdS.
Import Q3Y Q2q.
Import QanR Qaoh QanS QalQ.
Import QX8 Qan3.
Import QqU QhB QnN.
Import Qarm Qaqi Q0N Qno Qapn.

Import Q5q Qaqy.
Import QlI Qqt Q3W QMN QE9.
Import QsJ QcW QEm.
Import QpC QrQ QcJ Qkd.
Import QG7 Qw3 QNI QdV Qlj Qaqh Qii Qpz.
Import Qaln.
Import QIJ QHS Ql3 QGh QzT QiZ.
Import QLj QQm QarK.
Import Qamp.
Import QMB.




Import QUl Qaqc Qdy.

Import QFD QLO Qo9 QpK Qarf.

Import Qarp QZr Qip Qo6 Q1J QIg Qqb.
Import Qpm QK3.
Import Qq8 QiN Qdo.
Import Qpk Qqi QxJ.
Import QMK Qhl Quc.
Import QSQ.
Import Qfp QeA QfV QfN.





Import QdP QdA.

Import QfY QeW Qf0 QfK.
Import Qgc Qge Qf7 Qgf Qgn Qgl.
Import Qgm Qfr Qek.
Import Qga Qfz QbF QgG.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr.
Import Qet Qd2 QdC.
Import Qe0.
Import Qfk Qhj.
Import Qx6 Qou Qhw.

Import QWa QOF.
Import QVq QPa QPb Qzg.
Import QML QKZ QWP QVr QW2 QXd QXF.
Import Qqj QuC Qkf.
Import Qhf Qo3 Qrr Qfn.
Import QrD Qlm Qr2 QuK Qk1 QlU.
Import Qti Qu7 Qvv QvI.
Import Qu8 Qtn Qt1 Qw6 Qwd Qvr.
Import Qv6 Qv1 Qyo.
Import Qt3 Qy5 Qzy QmQ Qzq.
Import Qur Qzr.

Import QYw Qak8.
Import Qamm QalB QNG Qal8 QaeG.


Import QadX Q2i.


Import Q7g Q4U.
Import Q9u.


Import QRU.
Import Q20.
Import Q7h Qacq.
Import Qadr.
Import Qan1.
Import Qke QanT QamP.

Import Qaps QTP.

Import QPl.

Import Qok QaqA.
Import QaqC.
Import Q28 Qaqj.
Import QaqT QaqU.
Import Qarq Qarr QaqB Qp7.
Import QarM QarN.
Import Qars QahC Qan5.
Import QarO.
Import Q65 QjF.
Import QkG QarP.
Import Qaqk QB7.

Import Qast.
Import Qas1 Qmk QdL QiO.
Import Qas2.

Import QEz Qank Qanl.

Import QOL.

Import QDC Qgo.
Import Qai6 QH1 QsX.
Import QhS QBY.

Import QNX Qar4.

Import QapH.
Import Qalb Qmd Qanj QqJ Qnp.
Import QDQ QDo.
Import QarL QI3 QJX QjJ Qar2 Qmt Qrk.
Import QpV.
Import Qij QGJ.
Import QJn.
Import QI9.

Import QaqN QOE.
Import Q1H Qaqv Qal7.
Import Q3q.
Import QLE QLu.
Import Qja Q15 Qam4 Qsi QhW Qar1.
Import Qamn.
Import Qpy.
Import QIG Qaoi.
Import QKO QiE QgK Qct Qi0 Qnl.


Import QkD Quo Qh4.
Import QLC Qwo QIT.
Import QazS.
Import QaHT Qwp QoH Q4Y.
Import Qw7 Qv2 QzJ Qate.
Import QzY QaBc QayZ Qawj.




Import QRQ QaNb.
Import QeM.
Import QfE.
Import Qvm QaqV QDj Qalc Qk6 QB1 Qky.
Import Ql4 QaSx QnS.
Import QiC.

Import Qsd Qsl QaWg QaRA QaWh QaXC Qru QaWi QaM8.
Import QbV QiT Qsp Qmh.
Import Qlk Qp1 Qm1 Q2v.
Import Qiy.

Import QaSI.
Import Qyn.

Import QasV.
Import Qxn.
Import ReachReturning QWN.


Import QOV.
Import QaoI QxD Qqc.
Import Q8y.
Import Qf2.
Import Q2Z QIS Qel.

Import Qjn.
Import QiG Qqe QIF Qagd.

Import QYl.
Import QgZ QqX.
Import QrM.
Import ReachKey QGY QJl QEC Qxd Qb5.
Import QmK Qp2 QnQ Qq4 QeU.
Import QhL QgY.
Import QrF Qy9 Qnt.
Import Qu5 Q8u.
Import Qsh Qab6 Qal5 QAh.

Import Qa1w.
Import Qg0 QsD.
Import Qq2 QeB.
Import Qa1v Qez Qjp.
Import QRR.
Import QmY QmM.


Import QqM QdG.
Import Qave QVo Qty QwA.


Import Qvj Q1w.
Import Q4V QOj Qu9.


Import Qaxc Qaf8 QakQ QaJW QmR Qtl Qre.
Import Qb4 QbB Qvl QXE Qea Qq0.

Import Qa27 Qbfz QbfA QbdG Qg1 QtJ Qc2.

Import QVE Qwu.
Import QbjM Qts Qaso QSZ.



Import QWg QaKE QaJX QSV BBCall QaDV QaO5 QaoZ QbhE Qade QabG Qabx Q89 Q5a Qabf Qa4o Qwb.


























Import Qa83.




Import Qeo QcL Qc8 QbY.
Import Qbr Qfa QeG Qa1.
Import Qew Qfc QdX.
Import QcH QdF Qdl QcF Qcr.
Import QdZ.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm.
Import QdW QfR Qfo QfO QfD Qfh.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qdz.
Import Qgs Qb3.
Import QeH.



Import QY3 QYK.


Import Qaak.




Import QgT QmZ.

Import Q7A Q4w Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ.
Import QadJ.
Import QhE Q8z.
Import Qdn Qdb Qjy.





Import QZx QqO QLt.
Import Q86 Qr6 Qbz Qd9.

Import QtC QrP.






Import Q4K Qhe Qnq.
Import QNP QajU QuJ QapF.

Import Qg6 Qa39 QTF.



Import QvF.
Import Qat3.
Import Qbhj Qbfj QqE Qa6J.
Import Qbhk Qbhl Qbhm Qbhn.
Import QaVo QaCG.
Import QaVp QaSJ.
Import QaRF.
Import QxU.
Import Q1z.


Import Qil Qe9 Qcx Qe3 Qff Qcb Qia.

Import Qe7 Qfq Qgh QhF Qt2.
Import QcS QmF QeN.
Import QeZ Qp5.
Import Qqk.
Import Qs2.
Import QEk.
Import QVT.

Import Qyy.
Import QGl.
Import Q4b.

Import QUO QTb.
Import Q8f.

Import QgW QjZ.

Import QES Qa7 QGg QfB.
Import Qara QWB Qaqd QaxP QQ6.
Import QjK QSp Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qib QS4.
Import QhT QqL Qkk QuB QeT.
Import QT5 QoP.
Import Qp9.
Import QTY QV8 Qlu Qbf.
Import QW1.
Import QNo QJ2.
Import QNU.
Import QN6 QSW Qer.

Import QaT.
Import Qfx.
Import QOy.
Import QlC QcP.
Import Q4J QhI.
Import Qeb QmU Qi2.
Import Q3p.
Import QaMw.
Import Qa5w.
Import Qpo QsZ Qc5 QaU Qec QbO QaF.
Import QB3 QiW.
Import QcY QpO.
Import QbM QzN QBl Qoc Qtz.
Import QBe QAE QhV.
Import Qfd QfH Qku.
Import QBM.
Import QDN QsO.
Import Qof.

Import QeS QrK Qx8 QmT.
Import QEs.
Import QFs.




Import Qly.




Import Qpg.

Import QF4 QGk.






Import Qazw.



Import QcE.
Import Qgg QgU Qcg QaN.
Import Q55.
Import Qbfv.
Import QYv Qxk QER Q2K.
Import Qqf.



Import Qa4d QM6 Qaxs Qahi QI1 QVp QNB Qa6L QaNX QaTF Qa1C QaTE QaE2 Qbdt QadK Q06 Q9M Qaav Q7z Q6f.
Import Q5m.
Import QaWX Qbf3.



Import QoS Qdk.






















Import Q56 Q1C.



Import QbI.

Import Qdh.



Import Qb1.

Import Qcd.



Import QHn Ql6 QmV QmX QC0 Qbx.
Import QqB Qr4.
Import Qfy QsV.
Import QGs QJV QKY Qvy.
Import Q2h.
Import Q0A.


Import Qxc.




Import Q7x.

Import Qoj.
Import QWD.

Import QcC.

Import QvU.
Import QzE.





Import Qi6.


Import QFj Qho.
Import QFO QK0.


Import Qbb.

Import Qdc.
Import Qc4 QcV QdM.
Import Qhk.

Import Qahj Qay0.


Import QbX QeX.
Import Qck.
Import QgH QaV Qcy.
Import Qcv Qcp.
Import QkN.
Import QbR Qjl.
Import Qjs QcB.
Import Qaax QaJj QaP6.

Import Qarv Qs8.
Import Qi7 QeQ.
Import Q7j QmE QFk.
Import Qrj QHB Qcm.
Import QKF QacS QRK.


Import Qbav.

Import QaZo.
Import Qa1W Qjz Qbd6 Qag4 Qa4t QYB.
Import QrJ Qa65 Qa5P.
Import Q8x.
Import Q1o Qhu Qft.

Import Qxr Qks.
Import QAQ.


Import QaUJ.
Import Qbf4.
Import QYk Qfg.
Import QahZ QaMx Qej.
Import QRW QaTL QPM QaQN QhK QSz QCH Q6K QazR.
Import QOB Q1y Q3l Q8e QaC.
Import QhG Qh8.
Import QnT Q4H.
Import QPi.

Import QIz Qbv Qqv QsR QbS QhN.
Import QaaW.
Import QhP QavT.
Import Qayd QMp.
Import QPj QaFs Q4T Qanf QagD.
Import Q3S Qj8 QaHK.
Import QabQ.
Import Q9F QcX.
Import Qa8b QH7.
Import QRH Qv5 QKw QasT Qam3 Qb7.
Import Qul Qu0.
Import QRT Qyr QgN.
Import Qqw QdT Qjo Qkq.
Import Qnx.
Import QqV Qabu QN5 QOd Qd6 QnX QiJ.
Import QuN QFA QAJ QEA QGS QGm QaO.

Import Qf8 Qa4i Q8i QaUt Qzx Qcu QWK QdN Q6P QadI.
Import Qeg.
Import Qg8 Qkc.
Import Qhb QR0.
Import Qev Qe6 QpP Qdm.
Import QatI QN3 QOz Qee.
Import Qa0f.
Import QboD QaWm Qbmb QqP.
Import QaY5 Qbrt Qqr Qvd.
Import QbaP QrT QgV QmG.
Import Qbo Quk.



Import QZp Qrl QkX Qs6 QmH QGR Qcn QbH QCb QJr Qpj Qca QbA Qav Qqo QuV QdB Qhi QBp Q8E QgL QfS Qeq Qc7 QiI Qbk QPJ QAi QgC Qajx QfC Qco Qd3 QaS QeC Qak Qai QdE.
Import Q6j QakP.
Import Qxw.
Import QajH Qaks Q1T QdJ Qik Qb6 QwU Qaz QJN QapM Qalk QJI QyX QhD Qnh QtR QBN QBO.
Import Q58 QOI Qapt QaaA Qapb Qapc Qam9 Qaer QG6 QEu Qaf6 Qakt Qaj4 QD4 Qo8 Qaet.

Import QQ1 Qbt QeY.
Import QG9 Qjx Qcc QdO.


Import QuM QbT Qbd QaR Qb8 QaJ Qa3 Qrd QbJ Qnj.
Import QgA Qd7 QiM.

Import Qa0A Qa0B QajY QRm QP0 Qfl.
Import Q6u QaJR QiS.
Import Qa8H Qagi.
Import QahI Qp8 Qjw Qh0.
Import Qn4.
Import QLw QaiP Qm2.
Import Qaa1.
Import Qbs Qbp.
Import QbrY.
Import QYa QaY.
Import QFh QaDU QcZ Qaam.

Import QcU QaZ.
Import QbD Qa6 Qfe Qax QgO Qlq Qm3 Qnb.
Import Qk7 QcI Qgb Qem.
Import Qpd QcM Qx9.
Import QyG Qm7 QbL.
Import Qan Qaj QeK QbC Qcz.
Import Qe8 QrY QOO QFp Qdp Qbm QbN QaNd QSR ProtectedGlobal QaW.
Import Qbc Qbn Qbh Qc0 QtL Qe2 QGr Q3o Qu1 Qrv Q2e QKS QaM Qbq QaI QoU QzI QaK.
Import QuD QbV1 QaZF QyH Qqd QzO QiQ Qh1 Qk3.
Import QHG.
Import Qvn.
Import Qaed QabL Q8D QQw QaaB QxR.
Import QXI QaeN Qbg.
Import Qvk Qa9.
Import Q8k QaR0 Qaec Qa8 QUB QUS Qas.
Import QbpL QaR1 QadO QDZ.
Import QtS Qcq Qxj Qa4 QpB QNN.
Import Qag QGv QjT QaA Qf3 QtD.
Import Qh3.
Import QafJ.
Import QGO QvM.
Import Qr1 Q7B QG5 Qri Qtd QnM QiL QaE.
Import Qbe.
Import Qht Qc6 QbE Qaq.
Import Qbj QbP Qci Qdj QlR QtY QbZ Qba Qb9 Qay Qaay Q9Q Q61 QZ9 QP8 Qap QZ Qcj Qda Qcl QcK Qce QaP QcR QbU QaL Qat QR2 Qa2 Qdx QaB Qrs Qme Qa0 QbQ Qbw Qe4 Qa5 QcD Qch Qao QhZ Qn2 Qagj QAr QhX Q6h.
Import Qhv Qau Qg5 Qcf Qafq Qpb.
Import Q0n Q88 QMz QagL Qdi Qd1.
Import QxX Qup Qby.
Import QYM QqG QaQ Qaw QuW QQE Qbl QBB QdH.

Import QOs QdI QYP Qn9.
Import Qdu QX3 QF9 Qep Q8B Qadg QgX.
Import Qafx QafK QafL.
Import QacR QeL QhU Qdf QiP Qcw QnA QNR QfF Qk8 Qva Qxz Qah Qaf Qab.
Import QQl QNs.
Import Q0K Qtk.
Import QaeK.
Import Qar QaH Qjd QaX Qad8 Qgx QbW Qbi Qey Qam Qad QJ QY Qae QaD Qaa Qac QQ QG QN QT QU QaG.
Import QxA QlK Qko QAy QzL QCZ Qei QcO Qef Qj3.
Import QabU.
Import Qabw.

Import Qve QUx QbG QcQ.
Import QH0 QkL.
Import QafM Qad0 Qb0 Qjq Qlw.
Import Qaf7 Qacx.
Import QBK Qhy Qio.
Import QTw Q5A QQG QbK.
Import Qkw QXt.
Import pan_commonProps.
Import Qaz QbZ Qb2 QdY.
Import QbJ Qas Qd7 QgA QjV Qho QdC QbT Qlg QiM Qd2.
Import QrN.
Import Qh4 Quo QiX QEU.
Import QhU QaE Qfw QjX.
Import Qio.
Import QuW QF9.
Import Qjd.




Import QkL.
Import QacT Q0B Q4L Quj Qdt Qwh.
Import QV2 Qn9 QdH QiP Qdu Qbd QxR.
Import Qdl.


Import Q8D Qag5 QadO QUS QabL Q5r QFh Qqk QmU Qi2 QkT Qagk Qg4 QQV.
Import QNh.
Import QbK QJO.


Import Qef Qcm.
Import Q0n Qhy.

Import QTw Q4z QabW QiI.
Import Qf8.
Import Q59.
Import Qaur.
Import QavD Qadh QaDU Qaam.
Import Qasv QbHR Qay6 QB0 QPo QaR1.

Import QbzE QSC Qbic.


Import Qc6 QbE.
Import QZp QG9 Qkw QdI QgL Qfl Qe2 QtR QKS Qako QdO QeM Q5l Qby QgC QBN QBO.
Import Qo8 QasI.
Import QasY Q6j QaqS.
Import Qhu Qbl.
Import Qgb.
Import QaL Qaa0.
Import QkO ProtectedGlobal Qbh Qbu QsH Qjn.
Import QaW Qaux.
Import QyX.
Import Qor QDe Qa8 QlC QaB.
Import QHv QaA.
Import QLI.
Import QLW QaG Qfu.
Import Qo2 Qtj.
Import QKd Qpe Qf1.
Import QyP QaC Qaj.
Import Qqs Qbx.
Import Qgd Qfj.
Import QLf QcL.
Import QKJ QMk.

Import Q4X QqN.
Import QNJ.
Import QtW QJb QIU.
Import Qva QQD.
Import Qll QTk Q1p.
Import Qk8.
Import Qabc QTG.

Import Q8A QZn.
Import Qadt Q8R Qadu.
Import Qafr QaeU Qaes Qafs.
Import QafG QafZ Qaf0 Qaf1 Qtk Qd4.
Import Qaft Qads Qafc Qqa QabT.
Import QiB Qapp.
Import Qaqw Qaqg QcP.
Import Qrf Qcw QfF Qtc.
Import Qalo QBK Qep QaaY.
Import Qdf QaaB QbW.
Import QanK Qabh Qds.
Import Qaw Qa3 Qb8 Qa2 QaH Qbe QaR.
Import Qdi Qbi QaQ.
Import QMz QHL Qni Qpb QHH.
Import QdA QjZ Qe4 Qjq.
Import QcN.
Import QU8 QWn QAn QbG Qey.
Import QVB.
Import QRS QWA.
Import Q2Y Qi8.
Import QcS Qcf Qei QcE QaD.

Import Qgx.
Import Qi9 QaJ Qb9.

Import QY4 QanW QDZ.
Import Q99 QahI QLw Qaa1 QaiP Qn4 Qbw Qae2 QUB Qxj Qbp Qlr QP8 Qav.
Import Qagn QanI QtS QYa.
Import Qag4 QalT Qhv Qbj Qar Qam Qg5 QaX.
Import QaoV QamA Qaec QXI QaeN Qcc Qjx Qac Qbg.
Import Qanm QmH Qnh Qvn Qah Qcn QcO Qb5 QPi.
Import QanJ QxX Qb0 QGv Qcq.
Import QYo QalU Q8V QalG QahJ.
Import Qaxz Qawr QawO QawP Qgg.
Import Qaeu.
Import Qau QcX Qes QbP Qa1 Qbq Qatw.
Import QadW QaZ Qaoj.
Import Qark QKz Qx7 Qbm QbX QaV Qtu Qcp.
Import Qyg Qauk Qaqx.
Import QauE Qyk.
Import QavB QavZ Qjv.
Import Qav0 Qawl.
Import Qawk QavA.
Import QaxA QaxB QawM QyR Qyw Qaw7 QcT QhN Qdg QavY Qvb Qr9 QjT Qpz Qjw Qp8.
Import QFM QN QT QJ Qaf Qan Qaa Qae QbH Qab QpS Q7F Q8u Qa9 Qpl Qao Qaro QPN Qass Qad QZ Qdb QU QY.
Import QxB QzM Qf3 QdR Qj6 Quv QQ QlQ Qaq Qyd QaeY Qar3 Q9z QaM QaI QbR QiV Qdv Qat.
Import Qch Qcj QcK Qdx Qce Qcl QaN Q16 Qay Qbc QQw.
Import Qit QmK QG QcH Qap Qak Qie QbU Qjr QgU.
Import QeY Qmg Qvk Qag Qa4 QbC Q5R QavC QatR Qam8 QtB Qbo.
Import Qann Qaxa Qawp Qawq.

Import Qayg Qr9 QaxW Qawo Qawn QGn Qavd Qaw9 Qavc Qaxx Qat7 Qarn.
Import QGv Qf3 Qb0 QNN.
Import Qko Qg2 QtD Qjd Qef.
Import Qakp Qbe QaD Qai3 QpB.
Import Qbc Qmg.

Import QbF Qbb Qbv Qch.
Import Qaeu Q99 QLw QDZ Q4z QatS QtS Q8V Qn4 Q6k QfB QaE QfL Qav Qaz Qcd Qce Qa7 Qas.
Import Qaxb.
Import QsP QhN QdZ QdU Qbm.
Import QaU.
Import Qls Q16 Qcj QdR Qa9 Qdv.
Import QFh Qub Qaql Qvk.
Import Q8j QaB QOc Qmf Qn8.
Import QbN QYa QaqD QbX QaV QB0 Qath.
Import QjT.
Import Qaur Qar5 QxX QNh QJO.
Import QaH Qaw QaR QaJ QbT Qbd Qbl.
Import QaoW Qc1 QcN Qdc QcT Qbr Qzu.
Import Qaa2 Qaku Q5R QYo QJ4 Qdb QHH Qc6 QbE Qhy.
Import Qxj Qbw Qar Qcq QaX QcO.
Import QeL.
Import QY4 Qbi.
Import Qo8 Qhv Qby QP8 QcP QaL.
Import QsH QcR Qg7 QfG.
Import Qgb.
Import QaM QaTJ Qjn.
Import QaA QbP QhX QbG.
Import QaCk Qaa0 QQw.
Import Q59 Qacx.
Import QavD QaVL.
Import QaWY Q5r QHL.
Import QagD Qcr Qqk Qal5 Qa5 Qbs Qab6 QpH QaoQ QhD Qaou.
Import QaoB QazQ QaxQ Qaer QayG.
Import Qez Qmw Qbx Qfx.
Import QyX Qax Q9F QabQ Q4T Qjw Qp8 Qm2 Qat QQ QeY QaQ QgL Qfl Qam Qkw QdI Qep Qbj Qa2 QZ QbH Qab Qak QG6.
Import Qnh Q4d Qbp Qac QG9 Qbg Qabv Qq5 Q5l Qao.
Import Qb6 QbC Qe8 QrY.
Import Q7k.
Import QoU Qof QeS QrK Qbt Qa4 QJ Qaf Qan Qah Qcn QaG Qev QeK.
Import QN QU QgP.
Import Qag Qcc QT.
Import ProtectedGlobal.
Import Qa0 QcY Qaq QaT QaI QY.
Import Qao1 QJN Q1K QeM QaW.
Import Qcx Qsw QbR Qjr QgU Qgg Qcl QaN QcK.
Import QaP QG Qq4 QhL QgY QcX QcB Qay QdO QaY Qaa Qae Qad.
Import Qay6 QPo.
Import HostMemory.
Import QaFK QaII QaIH QbM QdL Qtw QmA QeK Qnc.
Import QaIJ QbC QdN QKy.
Import QnC.
Import QBk Qa0 QaM QaC QgZ QfG QaB QbQ QaT Qdj Qcs QaA.
Import QaK7 QyT Qg7 Qyi.
Import QaLQ QlC Qly Qci.
Import QJj Qawe QazK QaW QGE Qaj QaI.

Import QaPF.
Import Qoy Qvb Qyz Qux QGn QgO QcP.


Import QafI QJx Qes QcX QbP Qj7 Qoh Qy7 QdR QaGi.


Import Qf3.

Import QbV QkZ Qg0.
Import QdV QgK QPv QHy QyS Qyx QiE Qdo Qic Qct QEH Qea Qrp QBY QAb Qjg.
Import Qg6 Q48.
Import Qsi.
Import Q2w.
Import QpC.

Import QadL QgX.
Import Q5A.
Import Qadh QBK.

Import QL6 QarQ QgL Qfl Qep.
Import Qat9 QaqY Qan7 Qko Q4z QkL QH0 QiM Qhy QJO.
Import QtS QDZ Qhv.
Import QaQ.
Import QB4 Qef Qn0.
Import Qat2 Qabs QAA QaH Qlw Qb0 Qvj Qjd QOD Q1a.
Import Qauw Quo Qh4 Qbi.
Import Qai7 Qd1 Qc6 QbE Qpb QQm Qhu Qaq.

Import Qx3 QnO QnU Qcw QdH Qd7 Qlp Qbj Qa2 Qbe Qb8 Qbd QaJ QbT Qcq Qar Qam Qaz Qas QbJ QaD Qac.
Import QhU Qdf QalD QfF Qby QgA Qn6.
Import QIV QfS QjV QaX.
Import QB9 QZ7 Qk9 Qqx QaAj QOO QEk QqB Qxy.
Import QjZ QbG.
Import QTe QLg QaBH Qcf.
Import QaAN Qay1 QapJ QeL Qj3 QbW Qdl QaR.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8 Qeb Qb9.


Import Qnj Qbx.
Import Qabh QHH Qds QHA QbK.
Import QanW QanK.
Import Qaa2.
Import QY4.
Import QaqV.
Import QQC QawG.
Import Qi9.
Import QMz Qaxf QauS QWO QfB.
Import QagN QaH5 Qdp.
Import QPb.
Import QcT QYo QalU Q8V QalG QahJ.
Import Qay4 Qabv Qq5 Qpz Qr9 Qcx.
Import Qaws.
Import Qob Qa8.
Import Qwr QI2 QvT ProtectedGlobal Qd9.
Import QaE5 Qaeu QpB QNN Qau QeT.
Import Qam8 Qann Qaa1 QLw QQw Qa9 Qn4 QYa.


Import Qp9 Qw2 QbU Qf1.
Import Qwe QapG Qi3 Qie Qc8.
Import QkF QCC QzQ Qajy Qawi.


Import Q1K QyX.
Import QrZ Qrv QmX Qns Qnq Qew QkS.
Import QhY.
Import Qia Qay6 QJa.
Import QaGU.
Import Qq4 QrI.
Import QmK.
Import QadT QsM QdD QeF Qa1 Qm2 Qp8.


Import QhD Qh1 QasT Qe2 QZ.
Import QsR Qco Qnh Q4T Qjw.

Import Qbm QaV QbX Qbh Qoi Qat QU Qbr Qbz.
Import Qart QaqO Qwg Qwc QbS QdK QTO QKx Qa5 QafY.
Import Qsh QwW Qb7.


Import QaAn.
Import Qiy QOd Qd6 QnS Qd3 QhL QiC QiJ.
Import QN5 Qj8 Q3S Qeq.
Import QaaA QJN.
Import QaCg Qs1.
Import QvR QuB Qcl QcK.

Import Qch Qdx Qdy.
Import Qjx Qcc Qbp QbH QeY Qbt Qag Qbo Qh8.
Import QhN Qao5 QnX Qa3 QgH Qbn.
Import Qaw4.
Import QaAH QtR.
Import QY Qce Qbv QaS QaoB QMp QdU Qbb Qhe Qpg QIz Qqv QcU.
Import QdP Qs2.
Import QjM QI4 Qde Qdn Qlf Qcg QaP QaN QeJ QT Qbc Qab Qap QcJ Qatd QvF.
Import QaaW.
Import QbN QeW QaL QaBD Qay.
Import Qadd.
Import QrF Qb6 Qah Qab6 Qp2 Qav Qak QaG QQ QG6 Qcb Qai QaDO Qaf QfE Qan QJ Qaa QN Qad Qa4 QG Qao Qe3 QaBE QaE3 Qae Qff.
Import QaDT QPl Qaou QaoQ QpH Qax.
Import QaE6.

Import Qaq.
Import QaH6 QpH.
Import QaGk QaGV.
Import QQW QL6 QaiM QH0 QcQ Qaw Qbl Qas Qp9 Qa2 QaJ Qa3 QaR QZ Qam QaD.
Import Qaet QrY Qg4 QbX Qqv.
Import Qe6 Qev QWz Qhf.

Import QagN Q7C Qcr Qe8.
Import Q1T Qb6 QeY Qbt Qbp Qcc Qac QbC Qa4 Qjx QQ QG Qaf Qab Qbk Qad QdB QaQ Qby QU QN QT Qat QJN Qabv Qq5 QyX QeM QaW ProtectedGlobal Qp8 QdO.
Import QawT Qay7.
Import QaDu Q4d.
Import QG9.
Import QaGl.
Import Q1A Qae Quu Qaj Qbc QlF QaT QqD Qay Qu5 QtB.
Import QJ Qaa Qan QcM Qah QY QaM Qbo Qao QbP QbH.
Import QaR2 QaKO QPo QIK Qf3.
Import Qag QaB Qa0 Qmf Qhv QaY QjT.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qa3l QaWZ Qp8 Qadh QaWF QaR2 Qao QjT.


Import Qcr Qe8 QmF Qe7 QcO QeN Qi2 QcE QmU QwD Qay QNN Qh8 Qe6 Qag QbH Qa4.
Import QaqZ QagN Qj3 Qqk Qpb Qai7.
Import Qn4 QKV Qpz QaA9.
Import Qa9.
Import Qkw QdI Qep.
Import QaR1 QY4 QHL.
Import QXI QPo.
Import Qasv Q8j.
Import Qbm.
Import Qayy QaeN Qaec QG9 QaY.

Import QaCk.
Import QJt QxK QjA QLH Qbg Qbs.
Import Qb5 QIP Qbo ProtectedGlobal QaW Qaj.
Import QIC Qbx Qf8 QOF QlC Qa8 QAd QaD QaI.
Import Qa1 QeF QdD QadT QbU QsM Qoy QaG QauD Qar QaX Qbi Qb0 Qd1 QbE.
Import Ql0.
Import Qby.
Import QaBj QYC Qhv.
Import QG QT QN QJ Qaf Qaa QQ Qaq Qq0 Qayv QDH Qcj QbQ Qau QsH QdK.
Import Q1V.
Import QW5 QYp QaEt Qbk Qac QY Ql7 QU Qab Qae Qad QZ QaDn.
Import Parameters.

Import Qfy Qul.
Import QaS5 QaHX.
Import QfE.
Import QaDu QawT.
Import QgX Q1c QdB Q4Z.
Import QxQ QKN QOs Q2k QL6 Qhi Q4e QAf Qzt QoJ QcQ.
Import QO4 QdK Qw8 QMR Qbk.
Import QaN4.
Import Qabw Q4Y.
Import QaDS QaqY.
Import QCg QbW Qby QiM.
Import QgA Qvc.
Import QadL QdI QaQ Qaw QaH Qas Qbl QnO QnU Qn9.
Import Qbi Qbe QanH Qrn QPt Qab.
Import Qdi QkL Qep QHL.
Import QaAO Q8B Qjd.
Import QaaY QaO1 QH0 Qko.
Import Qai7 QaQ3 QarQ Qj3.
Import QagN.
Import Qaxf.
Import QaE1.
Import QaQ4 QaqZ.
Import QQ QaD Qcf QQB Qaf Qgt QT QN QCn Qba QU QY.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau.
Import Qaum Qbx Qcs QER QaL QaZ.
Import Qod QaE QZ QaI.
Import Qjg Quw.
Import Qos QaB.
Import Qeu Qfj QlC QaoC Qad Qha QcP QaDJ.

Import Qfw Q0z Qbn.
Import Qar0 Qcz.
Import Qd8 Qhu.
Import Qavb Qd1 Qb0 QAy.
Import Qhq Q1h.
Import QSK QEN.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo.
Import Q7C.
Import QeY.
Import Qjx.
Import Qay7 Q4d QG9 QaY.
Import list rich_list.
Import QsC Qg9 Qbn Qu5 QrI Qm9.
Import QawT QaDu Qay7.
Import QaKO.

Import QjT.
Import Qay4 Qart Qabv Qq5 QpB Qjw Qpz Qa4 Qr9 Qcx QaN.
Import QaGj QaL2 QaKC Qh8 QNN.
Import QaL3 QDH QYC.
Import Qan.
Import QPi.
Import Qn4 QYk Qpg QlW.
Import Q9z Qy7.
Import Qay Qap QG.
Import Qbc Qie QbU Qav Qjt QmK Qit.
Import QiC Qdy Qai Qax QbN Qce QgY.
Import QaQT Qazy QU4.
Import QaA QT QU QZ QaL Qajv QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qao Qau QbH Qae.
Import QN.
Import QasW.
Import QaW QbP QaM.
Import QaEy Qbk.
Import QaRN QaHr.

Import Qa0V QaYe QaJ6 QXI Qayy Qdv.
Import Qasv Q8j Qdb.
Import Qa4O QaS6 QaYd Qa3m QaWZ.
Import FunctionalExtensionality PropExtensionality.
Import QaYd.

Import Qa64 QaDH Qd3 Q56 QgL.
Import QbS QeQ Qu0 QUl Qrj Qih Qv5 Qc7 QeC QR0 Qjo QbL Qcv Qyr QaS QkN Qev.
Import Qaq Qg8.
Import Qxu QLs.
Import QjM QcJ.
Import Qa65 Qeq Qia.
Import Qafb Qc4 Qfz.
Import QdM.
Import Q2Y Qoj.

Import QboA.
Import Qaj.
Import Qa8 QLZ QL0 QQt Qes QwZ Qkc.
Import QDe Qa0l QaY0 QaB Qa0.
Import Qa37 QazP Qpt QRS QHm.
Import QaNg Qa38 QaSG QapE Qao6 QaXG Q6M Qa2Y.
Import QcU QAn QTX.
Import QEk QdP QadF.
Import Qhk QhT.
Import Qaij Qi9.
Import Qe0 QSQ.
Import Qa58 QDZ.

Import Qa4s Qzu QdU Qdc Qcl QcK Qa4p Qa4q.

Import QeG QaN QbN QbO7 QtI Qbv Qch Qcz Qau.
Import QaGl Qd8 QdB QaL3 QaKC Qbl QO4 Qhy QBK QgX Qavb QcQ QaH.
Import Q6k Qik Qay6.

Import Qxr.
Import Qbf4.

Import QbpL.
Import QMR Qcf Qdl Qbk.
Import Qbic QuD Qi7 QaZF.
Import QbzE QSC.
Import QbHS.

Import QbHT QbsE QaL8 QRo QaaI.
Import QccU QauW QRM.

Import Qx3 Qxy QnO QnU Qds Qcw Qd7 Qlp Qff Qe3 Qcb Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz QaD Qb6 QaG.
Import QB9 QUy QW3 Qp3 QKz QUP QcT QVt Qbg QbG.

Import QVg Qma QXo QWo Qkm Qn6 ProtectedGlobal QaW Qxf QbI.
Import QX1 QHR QX0 QVf Qo1 Qwx Qqp QaC QkF QBd QlR Qck.
Import QYN QYO QnZ Qdr.
Import QZX QQQ QX2 QUz QZG.
Import QXp QNZ Qeu Q0m QGw QbP.
Import Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn.
Import Q4x.
Import Q17 Qpx.
Import Q4M Qky QST.
Import Q7L QahK Q2r QLg QfL Qbb QHw Q57.
Import QaJu.
Import QaJ7 Qtg QBu QCO Qet Qb1 Qkt.
Import Qazk QaDQ QaBG.
Import QaGe QJY QaIQ.

Import QIV QaE.
Import QbHY Qm8 QaFS.
Import Qbks.
Import Qaxg QaQ.

Import Qaeg Qago QdJ Qkd Qk9 Qcd Q7n.
Import QLP.
Import Qav Qbc Qcj QcV Qqn QlX QtK QEK QmD QdW.
Import Qac QHZ QQj QG3.
Import QMd Qjn Qbx Qat QZR Qcy Qbz.
Import QH3 QbQ QaA.

Import Qagq.

Import QaOX Qa2a Qbf9 QapJ.
Import Qbga Qat5 QafO.
Import Qad1 Qafj.
Import QM2 QU0 Qpw Qfy QbJ Qas QdH Qap Qad QcL Qbh Qby QU Qak Qaf.
Import Qd4 QKF.
Import Qy4 Qhv Qafv Qae.
Import QoJ QfS Qcm Qaw.
Import Qk3 QY.
Import QIx.
Import QHB QAr.
Import QbRw QbRx QbW8.
Import QccV Qpb.
Import QhZ QbZ Qb2.
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qaa QG.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qez Qan.
Import QFU Qme QcC Qa5 QaL QcI Qao.

Import Qaj Qkm QaT Qax Qjb QHR Qqp.
Import Qbq.
Import QTW QSd QHZ QbB Qbm.
Import QJM Qtg QhZ QQj.
Import QcnE QbW9.
Import Q4M Q7n.
Import QakW QamC QafO.
Import Qanp Qay Qky.
Import QamD QamE.
Import QbzG.
Import QccY QaLt QaJ8 QlM QlP Qhv.
Import QQQ QIV.
Import Qamr Q9A.
Import Q2r QLg QfL Qi6 Q71.

Import Q9Y.
Import Qau Qcz.
Import Qad1 Qafj.


Import Qafv.
Import Qamd QGq QkO Qag6 Qalq.
Import QaNt QaL9 QaMM.




Import Qbks.
Import QcnJ QaLu Qame.
Import QcWK QccZ.
Import Q0l QdY Q4K Qns QmX QC0 Qbb.
Import Qaal QqA.
Import Qbu.

Import QbI QbyT QaXO Qdz Qah Qag.
Import QNK Qcc.
Import QaA Qfr Q1G.
Import Qfz Qb1 QdW.
Import QNu QaZ QoC.
Import Qnw QuE.
Import QJh QQ2 Q7K.
Import QavF QbDg QFw.

Import Qkv Qakh QaoF QCO QZ QdJ.
Import QbPQ QbPR QBd QCC QkF Qet.
Import Qb1N QbVo Qbvi Qfu QeO.
Import QcjM QXe.
Import Qkt Qa2 QaJ Qbj Qdl Qa3.
Import Qc4 QdM Qac.
Import QcV Q6M Qpt QMe QaY.
Import QlX QcjI QMd QmD Qak6 QfQ Qdr Qoj.
Import QbZ Qb2 QY.
Import QST.
Import Qbk QIx QPE.
Import QOX.
Import Qbl QoJ.
Import Qd8 QxQ QIM QyD Qaw.
Import Qi3 QaP8 QaBL QzQ QaG.
Import QJr Qrl QJI.
Import QAj QaQ6 QaR3 QrW Qs7 Qakx.
Import QK1 QgL QNc QbS QbY Qaye.
Import QaLv QaR4 QaS9 Qbz QLr.
Import Q0p QHG QhD.
Import QaDv QtL.
Import Qazi QaMK.
Import Qc8 QMW QHB QMb QFV QeH.
Import Qn1 QaPf QaOi Qao2 QaML QEi QaMC QL7 QnZ Qa5 QaKI QJY Q6m Q7M QalW QUz Qaf3 QcC Q7L QJ Qaf QG QU QN QT QdE QQ Qab Qaa Qak Qav Qy4 QHw QaL QlR Qf9 Qaz QfB Qam Qk9 QTD Qoo QaPY Qan Qae Qad Qme Qao Qai Qap QaK Qb3 QaHo QaMa Qcd QaE QbJ.
Import QaP QJZ QaPZ Qck Qbr QbF QaV QXp.
Import QaFS QfS Qar Qx3 QbW Qm8.
Import List.
Import Qn1 QkO QJM QbZ QGq QQj QhZ.
Import QFV Qc4 Qet Qb1 QeH QfS Q0l.
Import QuE Qso QMd Qi6 QcC QEK QlX Qs7 Qkv Qcz Qtg Qbu Qau Qbx QdW.
Import QaFB QdH Qas Qpw Qaw Qcm Qdp QjZ Qac QaD.
Import QayY Qb6 Qhw Qb8 Qnj Qdl Qrd QbW QeL Qfk Qhj QaG Qxy Qws Qbj.
Import QbT Qbe QaR Qa3 Qef QaX Qcq Qe8 Qe0 Qb2 Qko QaJ Qaj.
Import Qbd Qa2 Qar Qaz Qei Qgx Qam QbG.
Import Qx3 QaDl Qcr QaH QbJ.
Import Q6m QL7 QaP7 Qaf3 Qkt Qm8.
Import QaOi Qad1 Qafj.
Import QMb QaR5.
Import Qme QU Qp3 QLP QHw QlR QaL QaZ Qdz Qv8 Qo1 Qago Qkd Qax QaBC Qag6 Qgu QN QT QY QVS QZ QHR Qma.
Import Qalq QYj QYi QSG.
Import QamD QaKI QaPe QaO7 QaN9 QTU QTD Qy4 QaN8 QaHo QIE QBm QaEw QaLl QamE Qdy Qay Qa5 QJZ QaOh Qcy.
Import QiC QgY Qba Qaf Qae.
Import QaLt QaMK QaJ8 QM2 Qhv Qazi QlP Qbo.
Import QaLu QaML Qame.

Import QbzH Qcd.
Import QaA QaMC Q8o Qf9 Qah QbI Qav QGG QEi QaEv Qap Qak QaP Qbb QaE QaBf QQ Qab Qai QJ QoC Qaa QG Qbv Qad Qao.
Import Qnw QFw.
Import QaPf Qb3.
Import QaR6 QY6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Opaque guestAst guest_table.

 
Theorem guarded_beneficiary_allocation_reach_k input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
returning_environment_word start (lower+1) ->kloop_word start (lower+1) ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached QG.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcC.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->reservation_beneficiary u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(reached_trans _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia) Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)
as(_ & _ & be & he & Ke & _ & Before & He & HeCap & Loc).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
destruct(entry_beneficiary_word_k input ctxt s0 k (lower+1) en D Up Spair Ret KW At
ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia))
as(env & output0 & ben & Word0 & BenLo & BenHi & _ & Names).
destruct(Names _ _ ToU)as(En & Out & _);destruct(Loc _ _ ToU)as(En0 & Out0 & _).
rewrite En0 in En;injection En as <-;rewrite Out0 in Out;injection Out as <-.
set(a:=(be+n2w 32)%w)in *.
pose proof(environment_to_array_cell start e u a he M (reached_trans _ _ _ _ _ _ At ToE) Au He Before HeCap)as Ku.
destruct(block_record_above_sponge _ _ start u lower address_allocation_after_record M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ At ToU) Time)
as(output & top & BoU & Htop & _ & Limit).
destruct(Loc _ _ ToU)as(BeU & Output & _);rewrite Output in BoU;injection BoU as <-.
unfold heap_ptr_at in Hp;rewrite Hp in Htop;injection Htop as <-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.

Theorem guarded_warm_k input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
returning_environment_word start(lower+1) ->kloop_word start(lower+1) ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->88<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall pre,reached QG.entry_call start tx_body pre ->lower+1<=clock pre ->inv pre ->block_environment_rows pre bs bo) ->
forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(guarded_environment_layout_reach input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & Keys & Band).
split;[|exact RecipientSeed].
assert(Mid:reached QG.entry_call start(transaction_after_fresh false)mid)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);lia) Ipre)as GapPre.
refine(initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia) Name H
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(split_caller_path _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
exact(guarded_beneficiary_allocation_reach_k input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia)
Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End Qaid.

Module QaR7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qh3 QT QZ QatM QXG QbT Qgo QQ Qai QcC QJ Qbi QN QG QaJ Qdh Qi6 Qad QaR Qd1 Qdq Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem fresh_caller_links {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start QcC.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock s ->evaluate(QcC.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->heap_ptr_at s h ->
sourceBase<=w2n bs /\w2n bs+80<=w2n h /\linked_block_index s bs) ->
caller_table_links t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & Ts & G & Dom & Byte & Mem).
rewrite TG in Ts;injection Ts as <-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low & Above & h & r & Hr & (D & Cell) & R & W).
unfold heap_ptr_at in Hr;rewrite H in Hr;injection Hr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & Floor & Tx & Ptr & A & Cap & Rows).
rewrite TG in Tx;injection Tx as <-.
destruct(returning_fresh_transaction_fields_after_record start s t M B At Run)as(owner & Tx & Fl).
rewrite TG in Tx;injection Tx as <-.
split;[exact Fl|split].
- intros spec I.
destruct(ordered_linked_row t tx (heap_next tx(n2w 72)) stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I) I Rows)as(q & Sq & Tq & _).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+ unfold sourceBase in Low;unfold gas_cell in *;rewrite Mem;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ apply(widen_truncate_row t tx stop r ltac:(lia));apply(truncate_row_segments s t tx r R Dom Byte).
intros b len x Seg [L End];pose proof(proj1 R)as(Base & Width & Str & Contents).
destruct(reusable_table_contents_segments s tx _ _ _ _ Contents Base Str b len Seg)as(Lb & _ & Roof).
apply Mem;lia.
Qed.
End QaR7.

Module Qapw.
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
Import QbJ QIV Qas QlR QY QbZ Qy4 QnZ Qap QaR7 QaP Qgo QaL QQ Qai Qme QcC QJ QST QN QG Qad Qao QhZ Qdq.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import alignment.
Definition admission_index_path (start pre m e first:state 64 HostMemory.HostMemory)
lower bs pl rows n bo arr ws (cells:word 64->Prop):Prop:=
reached QG.entry_call start tx_body pre /\
evaluate(QcC.fresh_tx_call,pre)=(None,m) /\
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m /\lower<=clock e /\
mapped first /\prior_withdrawal_catalog first bo arr pl rows n bs ws /\receipt_catalog_seed start first bs pl rows n bo arr /\
encoded_descriptor_seed start first bo arr /\w2n sponge_frontier<=w2n pl /\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
transaction_request_invariant bo arr pl rows n bs cells pre /\
gas_cell m bo 24=gas_cell first bo 24 /\
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).

Theorem admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->caller_table_links m.
Proof.
intros M B U P (At & Fresh & Path & Time & _ & _ & _ & _ & Sponge & (c & C) & _ & (_ & Cats) & _) Link.
assert(Fsite:reached QG.entry_call start QcC.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by( pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(fresh_caller_links start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0 & _ & Pl & _) & _ & (hp & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
rewrite Bg0 in Bg;injection Bg as <-.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
split;[lia|exact(conj End Link)].
Qed.
End Qapw.

Module QFK.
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
Import Qazi QLP QY QU Qy4 Qhv QaL Qme Qcm Qa5 QaQ QN QHw QtX Qbks.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import alignment.
Local Example sender_after_environment:
spine_slot mark_msg (strlit "sender") environment_allocation=true /\
spine_slot process_message_binding (strlit "sender") msg_node=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma sender_local_at_invoke {F}(m e site:state 64 F):
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0 & Env & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(spine_slot_sound _ _ _ _ _ _ After(proj2 sender_after_environment))
(spine_slot_sound _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition sender_reservation {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
has_word site(strlit "m")msg /\has_word site(strlit "sender")key /\
gas_cell site msg 16=Word key /\reserved_address_key site bs tx msg fence first key.

Lemma reserve_sender_at_invoke {F}(site:state 64 F)bs tx msg fence first key owns:
message_tables_owning site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
has_word site(strlit "m")msg ->has_word site(strlit "sender")key ->
gas_cell site msg 16=Word key ->sender_reservation site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(seed_owned_runtime_tables site bs tx msg fence first owns Tables) Region).
Qed.
End QFK.

Module QaZG.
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
Import QBu Qb1 QlR QLP QaIQ QY QU Qazk QbZ Qm8 Qav Qy4 QnZ Qhv Qap QZ Qak QaP QCO QaL QQ Qad1 QbRw QM2 Qkt QFU QccV Qai Qme Qaf QcC QJ QST Qa5 Qaa QN QaGe Qat5 QG Qad Qao QhZ QbRx Qpb Qafv Qaxg Qbks QaFS QHB QbHY Qae.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import alignment.
Import Qdq Qapw.
Definition sender_aligned_at {F}(sc:state 64 F):Prop:=
forall msg key,has_word sc(strlit "m")msg ->gas_cell sc msg 16=Word key ->aligned 3 key.

Import QFK.
Definition sender_at_invocation (start site:state 64 HostMemory.HostMemory)lower:=
sender_aligned_at site /\
exists e,reached QG.entry_call start environment_allocation e /\
reached environment_allocation e invoke_message site /\lower<=clock e /\
(caller_table_links e ->caller_table_links site) /\
sender_reservation site /\
exists pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells.

Theorem ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached QG.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(QcC.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->sender_at_invocation start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached QG.entry_call start QcC.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).

destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out & p & q & tx0 & log0 & buf0 & dir0 & floor0 & key0 & _ & _ & _ & Tail & Align & _ & Sq & _).
assert(Se:has_word e(strlit "sender")key0)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold has_word in SenderE,Se;rewrite SenderE in Se;now injection Se as <-. }
assert(Reserve:sender_reservation site).
{ refine(reserve_sender_at_invoke site bs tx msg fence first_table key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold has_word;rewrite(sender_local_at_invoke m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(warmed_caller_links e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold has_word in Nm,Named.
rewrite Named in Nm;injection Nm as <-.
rewrite SenderCell in Cell;now injection Cell as <-. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QaZG.

Module QduD.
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

Import Qb1 Qb3 QlR QU QbZ Qav Qy4 QnZ Qhv Qap QccZ QaZG Qak QaP Q7K QJZ QaDv QaL QQ Qad1 Qn1 Qai Qme QcC QJ QST Qa5 QN QG Qaz Qad Qao QhZ Qafv Qbks QaFS QHB Qae.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Theorem guarded_sender_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem guarded_sender_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start tx_body pre ->inv pre ->evaluate(QcC.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached QG.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_sender_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QduD.

Module QarS.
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
Import QN QT QJ QQ QG Qab Qa5 Qaa QcI Qnw QoC Qbs Qb3 QaZ QaL Qag Qdz Qcc.
Import alignment.
Import SourceSemantics.
Import QuE Qkv Qc4 Qb1 Qso Qn1 Qkt Qm8 QhZ QmD QlX Qs7 QMd Qi6 QcC QEK QbZ QcjI QbyT QaP Qai Qbu Qac Qaa Qaf Qad QaA Qbx Qau Qcz.
Import SourceSemantics Parameters.
Import Qn1 QkO Qaf3 Qm8 QJM QbZ Qme Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGq Qb3 Qae QQj QhZ.
Import QFV Qc4 Qet Qb1 Qkt Qaz QeH QfS Qa5 Q0l QN QT.
Import QuE QoC Qso QMd Qi6 QcC QEK QlX Qs7 Qdz QaZ Qkv Qcz Qtg QG QaP Qau Qbx QdW.
Import QFw QaY Qbg Qav Qak.
Import Qac.
Import Qbu.
Import QaL.
Import Parameters SourceSemantics.
Import QbI QuE QbyT QaXO Qdz Qnw QoC Qb3 QaZ QaP Qf9.
Import QaB Qat Qcc QbP QaC QfZ QeZ Qdg QcD Qba QaI.
Import Qbs Qjc Qbz.
Import QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import QeW Qbp Qag Qbt Quk QeY QbC Qbo QbH.
Import Qqs Qgg Qjr QaN Qgd.
Import Qck.
Import QJK Qi4.
Import Qa4c Qbn.
Import QLi QKq QaBF QFl Qci Qaj QOk.
Import Qwx QJW.
Import Q4c QLX Qa4.
Import Qbfh QaLX Qke QbuY Qarc Qbv.
Import QawF.
Import QT QN QJ Qaf Qan QgH Qbb Qob Qay QbX Qpg Qp9 Qhe Qcb Qad QG QZ Qaa QQ Qc8 QU Qa8 QaG Qf1.
Import Qwc QbS Qwg QrF Qai QbN Qsh QfE Qp2.
Import QwW QKx Qa5 Qax QZI QaL Qbu Qdy Qab Qdx QalA Qch.
Import Qab6 QaqO QzQ Qajy QTO Qbmg QapG QafY QdK Qae QpH Qb7 Qbm Qtr.
Import Qwr QI2 QvT Qbh Qi3 QhY Qah ProtectedGlobal Qcl Qce QcK Qd9 Qao.
Import words alignment.
Import QT QN QJ Qay QbX Qs1 Qp9 Qae Qp2 Qw2 QvR Qa1 QsM QdD QeF QbU Qap Qad QG QZ QgH Qaa QQ QU QaG Qf1 Qbm.
Import Qwe QapG Qie QcK Qcl Qce.
Import QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qi3 Qbh Qao Qd9 QhT.
Import QalA Qtr QcL Qc8 Qab.
Import QFl Qpe.
Import Qf9 Qbr Qbb QdU QaV Qbv Qah QcP Qa8 Qaf.
Import alist.
Import option.

Import QaA QT Q0z QaAJ QaG QQ Qab QJ Qac Qeu QN Qad Qao Qae.
Import Qajy QzQ QaqO Qarc QaLX.
Import QwB QboF Qxu Qhe Qbb Qf9 QcL QFl Qaa Qah.
Import QfL QaNh.
Import Qjb Qk0 Qbx Qdy Qax Qce QbF QZ.
Import QMe QbBP Qpv QlX.
Import QaXO QbyT.
Import QL7 QaBf.
Import Qc4 QcV QdM QNK Qaf Qcc.
Import QQ2.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

 
Lemma history_tail_effects_sf {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[exact(read_only_observation (fun x:state 64 F=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

 
Theorem joint_prefix_actual input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>guarded_transaction_state first bo arr pl rows n bs ws s /\block_environment_rows s bs bo /\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached QG.entry_call start beacon_call_site b ->state_frame first=state_frame b ->J first ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached QG.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E(G & Gap & W);split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G)|split].
- change(block_environment_rows(state_frame v)bs bo);rewrite E;exact Gap.
- change(memory(state_frame v)x=memory first x);rewrite E;exact W. }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
destruct(fresh_call_block_frame start u v lower M B Visit U P ltac:(lia) Run1)as(hf & H & _ & _ & Dom & Byte & Older).
destruct(older_receipt_rows u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq & Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+ exact(fresh_transaction_request_output start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+ intros c C;exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+ exact(proj2(older_block_rows u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+ rewrite(block_fresh_preserves_older start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+ apply(history_ancestor_output u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as <-;exact Before.
+ intros c Wc;exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+ exact(eq_trans(history_ancestor_preserves_block input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+ exact(ancestor_receipt_rows u v bo arr pl rows n bs ws Mu Run1 C Rows).
+ exact(ancestor_block_rows u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+ rewrite(history_ancestor_preserves_older input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as <-;exact XBs)Run1);exact W.
Qed.
End QarS.

Module QIh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QaA Qfr QaZ Q1G.
Import Qfz Qb1 QdW.
Import QdM Qac.
Import Qc4 QcV.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Example history_call_is_system:exists args,history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

 
End QIh.

Module QcWS.
Import Qaz.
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
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6 Qdh.
Import Qbzy QWM Qi6 QYc Qf9 Qoo QZ.
Import QbDc QbDb Qhw Qe3 Qff QaDl Qcr Qe8 Qbx Qau Qch.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qa36.


Import Qs2 Qe4 Qei.
Import Qko QaH Qjd Qqk QjZ.

Import Qb3Y.

 
Definition reusable_read_record_gap {F}(en:state 64 F) bo owner tab (gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qar.table_stride r=24 /\24<=gn /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) \/ (base=gb /\bytes=gn) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r).

Theorem reusable_read_record_gap_base {F}(en:state 64 F) bo owner tab gb gn:
reusable_read_record_gap en bo owner tab gb gn ->reusable_read_record en bo owner tab.
Proof.
intros(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & _ & Outside).
exists bs,hp,r;repeat (split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem reusable_read_preserves_gap_word {F}(en fin:state 64 F)bo owner tab gb gn val (a:word 64):
mapped en ->reusable_read_record_gap en bo owner tab gb gn ->contained_word gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Wide24 & Outside) Cell Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
destruct(Outside gb gn ltac:(intuition))as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qar.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry.
Qed.
End QcWS.

Module QbDj.
Import Qaz.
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
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6 Qdh.
Import Qbzy QWM Qi6 QYc Qf9 Qoo QZ.
Import QbDc QbDb Qhw Qe3 Qff QaDl Qcr Qe8 Qbx Qau Qch.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qb3X QEk.


Import Qb3Z.

Import Qs2 Qe4 Qei.
Import Qko QaH Qjd Qqk QjZ.
Import Qb3Y Qbi Qg5.
Import QcWS Qcct.

 
Definition system_block_lookup_ownership_gap {F}(sys:state 64 F) lower bo (gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn.

Lemma ownership_gap_base {F}(sys:state 64 F) lower bo gb gn:
system_block_lookup_ownership_gap sys lower bo gb gn ->system_block_lookup_ownership sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(reusable_read_record_gap_base _ _ _ _ _ _ (Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

 
Definition entry_system_read_table_gap {F}(s:state 64 F) cap bo (gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\
reusable_instance_ready s cap r /\Qar.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r)) /\
88<=w2n gb /\24<=gn /\w2n gb+gn<=w2n bo /\
let ar:=table_arrays_at r in table_outside_segment gb gn (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qar.table_stride r).

Theorem entry_system_read_to_reusable_gap {F}(s en:state 64 F) bo owner tab (stop:word 64) gb gn:
entry_system_read_table_gap s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
allocated_through(w2n stop)(globals en) ->reusable_read_record_gap en bo owner tab gb gn.
Proof.
intros(bs & r & Bs & Slot & BL & BH & BoL & (Low & Width & Wide & Content) & Stride & Outside & GLo & GW & GHi & GOut)
(G & Dom & Byte & Cells) Old Gap Tab (hp & H & Bound & Cap).
pose proof(reusable_table_contents_segments s owner (table_address r) (table_bytes r) (Qar.table_stride r) (table_arrays_at r) Content Low Wide)as Bounds.
assert(R:reusable_instance_ready en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s en owner hp (table_address r) (table_bytes r) (Qar.table_stride r) 3 (table_arrays_at r) Content ltac:(lia) Width Stride Dom Byte).
intros b n a Seg [L Hi];destruct(Bounds b n Seg)as(Lb & _ & End);apply Cells;lia. }
assert(Loaded:leaf_table_slot en bs 72 (table_address r)).
{ destruct Slot as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cells;[exact Val|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first [exact Outside|exact GOut|split;[lia|]].
all:unfold table_outside_segment;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold array_segments,table_segment;auto 8.
Qed.

Lemma entry_table_system_ownership_gap {F}(sys:state 64 F) lower bo gb gn:
(forall owner,heap_ptr_at sys owner ->entry_system_read_table_gap sys owner bo gb gn) ->
system_block_lookup_ownership_gap sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(entry_system_read_to_reusable_gap sys en bo owner tab stop gb gn (Entry owner H));try assumption.
- change(block_prefix_frame sys(state_frame en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Frame.
Qed.
End QbDj.

Module Qac3.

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

Import QG Qai Qah QJ Qaf QT QN Qak Qav QQ Qaa Qac.

Import QeS.

Import Qao QQ Qab.

Import Qau.

Import QaP.

Import QU.

Import QQ QG Qaf QJ Qac QN QT Qaa.

Import Qah.

Import Qai QjI Qao Qac.



Import QT Qai QjI Qaf QJ Qac QN QG.

Import QeS QhK QQ Qak Qab.


Import Base.
Import SourceSemantics.

Import QT QU Qap Qak QQ Qab Qai Qaf QJ Qaa QN QG Qaz Qao.

Import Parameters.
Import extra.

Import Qac.

Import QjI QeS QhK.

Import Qaa Qah Qav.



Import Qjz.

Import Qah QJ Qaf Qaa QG Qac QN QT Qai QeS.

Import Qac.


Import QG Qaf QJ Qaa QN QT QQ.


Import QG QJ Qaf QN QT Qaa Qah.



Import list.

Import Qah QG QJ Qaf QN QT Qaa.



Import QkC.


Import QhK.


Import QG QT QN QQ QJ Qaf Qaa Qac QaA Qau Qao QU.


Import Qab.







Import Qai.

Import QhK QkG QeS Qak Qav QaP.


Import QkG QhK QG Qai Qak Qav QQ QT QN.

Import QT QN QU QJ Qac.

Import QQ Qah Qaa.



Import Qao Qab Qaf.










Import Qai QG Qaf Qav Qak.


Import QeS QkG Qdk.





Import QaP.




Import Qy3 QkC Q7l.

Import QhK Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import QCc QzC QjI QeS QAz QkG QlN Qoq Qow QG Qo0 QoD QgQ Qb1 Qdk Qav Qak QQ QT QN QJ.


Import Qjz Qaa.


Import QhK QG QQ QT QN QJ Qav Qak QU Qaa Qac Qai Qaf Qah.


Import QkC.

Import Relations.

Import Qai QaP QU Qaa Qab.
Import Qy3.

Import QeS.
Import panSem.

Import Qac.

Import lemmas.

Import QT QN QU QQ.
Import asm.









Import alignment.




Import QJ Qau.

Import Qac.


Import Qaa Qaf Qab.


Import Qah.

Import Qab.

Import Qah.






Import Qai.

Import QT QN.

Import QU QQ.


Import Qau QJ.

Import Qao.


Import Qaf Qab Qaa Qak QG QJ.



Import Qah.





Import Qac.










Import QkG.



Import QkG.
Import finite_map alist.
Import QN QT QJ Qaf QU.






Import QG.




Import Qao.


Import QQ.





Import Qaa.

Import Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qo0 QG QT QQ QJ.

Import Qb3 QN.





Import Qao.


Import QJ.






Import QeS.



Import QN QT QJ Qaf QU Qau.

Import Qaa QaP.

Import QN QU.

Import QQ.
Import QT.


Import QJ.

Import Qau.

Import alist.
Import panProps.
















Import Qap QG Qak Qav.


Import QaP.

Import Qaa Qah.

Import QaP.

Import Qaf.

Import Qai.


Import QT QN QU Qau.







Import QQ.


Import QN QT QJ Qaf.



Import QG Qc4 Qb1.




Import QT QU Qau QN QQ.





Import Qac.



Import QJ Qaa.


Import Qai.



Import QkG.






























Import QJ Qaf QN QT QQ Qah QgQ Qaa.


Import Qab QN QT Qac Qaa QG QQ QJ.

Import Qab Qaa Qaf.

Import QU QN QT QJ Qaf Qab QQ Qah Qac.


Import Qah QJ.

Import Qaa.

Import QT QN QU QJ Qac.


Import Qah Qao QaA.

Import Qaa.

Import Qah.



Import Qab.







Import QQ QN QT QJ QU.
Import Qab Qaa.

Import QQ QN QT QJ QU Qab Qaa Qac Qah Qau.




Import QT QN QU.

Import QJ Qac.

Import QQ Qah Qaa.


Import Qao Qab Qaf.








Import QaA.

Import QG.



Import Qap.

Import Qak QaP Qbb.


Import Qai.


Import Qau.





Import Qav.


Import Qaz.

Import Qcd.




Import Qcz.






Import Qb3 Qb1.

Import Qc4 QcV QdM.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qbb.












Import ZArith.











Import Classical.


Import QN QQ QJ QU.


Import Qap.

Import Qau.


Import QN.

Import Qau Qac.


Import Qab.

Import Qac.




Import Qah.

Import Qbb Qah QQ QaA.
























Import QQ.



Import Qaf.



Import Qah.


Import QT QN QU Qau Qao QQ Qah.







Import Qao QaA Qah.



Import QU QJ QQ QT QN Qaa Qab Qah.













Import Qah.


Import Qdk Qak Qav Qai.








Import QG QJ Qaf Qab QQ QN QT QU Qac Qak Qah Qaa.

Import Qai.



Import Qau Qac QJ QN QG QT Qaf.



Import QT QN Qaa QJ.



Import Qaf.

Import QQ.




Import QaP Qai.

Import Qap QJ.

Import Qah Qac QJ Qaf QG QQ QN QT Qaa Qao QU Qab.











Import QQ QN QT QJ QU Qab Qaa.

Import Qau.

Import Qac.

Import Qak Qdk QkG QG.

Import Qav.


Import Qdk.

Import QG Qai QJ Qaf Qaa Qak Qav Qac QQ Qab QN QT QaP QU Qah.


Import QkG.


Import QQ.





Import QQ.

Import QT QN QU QQ.

Import Qac.




Import QN QT QU Qac.

Import QJ QQ.




Import QJ QQ.



Import QQ.

Import Qac.


Import Qau Qaf QG.
Import Qak Qao.

Import Qah.

Import QeS.

















Import Qao.






Import Qav.


Import QT QN QU Qac.







Import QQ.

Import QJ.


Import Qau.


Import QU Qau QN QT QQ.


Import QQ Qac.

Import Qab.
Import SourceAllocation.























Import QQ Qau.

Import Qab Qaa.

Import Qac.




Import QaA.















Import Qao QU QJ QT QN QQ Qac Qaa.


Import QoT.


Import Qau.






Import Qah.


Import Qac.



Import Qac.





Import QkG.




Import QaP.



Import QT QQ QN QJ QU.





Import Qau.




Import QaP.


Import QN QT QJ Qah Qaa QQ Qab.

Import QQ.

Import QkG.








Import QQ.

Import QkG.








Import QaA.



Import QkG Qai QG Qaa Qak QQ.


Import QaP.






Import QkG.







Import Qaz.








Import Qac.




Import Qac.



Import Qah.




















Import QaA.



Import QT QQ.

Import QN QJ.










Import QN QT QJ QG QQ Qac QU.



Import QaA.

Import Qah.



Import Qao Qaf Qab.





Import Qaz.















Import Qah Qav Qap Qak QaP QQ Qai Qaf QJ QN QG.


Import QT Qah Qbb Qaf QJ QN QG.



Import Qaz.


Import Qai.

Import QN QT QJ Qaf Qah QU.

Import Qbb QG Qau Qao QQ.

Import Qaa Qcz QG.

Import Qab Qak QG.



Import Qav QU Qap.

Import Qab Qao.

Import Qap.



Import Qap.


Import QaP.

Import QaA.

Import Qau.

Import Qah.

Import Qb3.

Import Qb1.



Import Qc4 QcV QdM Qac.

Import Qaz.

Import Qcd.






Import Ast HostMemory.

Import QaA QT QU Qav Qap Qak QQ Qab Qac QJ Qaa QN QG Qao.









Import QT QU QQ Qac QN.


Import QaA QT QU QQ Qab QJ Qac QN.
















Import Qcd.




Import Qaz.








Import QN QT.





Import QN QT QU QQ.

Import QJ Qaf Qai QG.


Import Qaa.

Import Qac.















Import QaA Qah.




Import Qab.

Import Qbb Qap Qab.















Import QN QT QQ QU Qao.

Import QaA.

Import Qah.


Import Qaf QG Qav QJ QQ Qac.

Import QJ Qac QU.

Import QN QT.


Import QT QQ QN.


Import QN QJ Qaf.

Import Qah.

Import QaP.


Import Qaa.

Import Qap.

Import Qao.








Import Qab Qaa.


Import Qah.






Import Qav Qak.
















Import QN QT QU QQ.



Import QJ Qaf Qab.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import QQ QG QT QN QJ Qak Qoq Qow QlN Qdk Qo0.

Import QoD QgQ Qb1.






Import Qak Qav QQ.








Import QT QN QJ QU QQ.







Import Qaz.












Import QN QT QU.

Import Qau QQ.




Import QT QU QQ Qab Qac QJ QN.










Import QU QN QT.

Import QQ QJ.

Import QQ Qah.





Import QT QU QN QQ.

Import Qau QN QT.









Import Qac.


























Import Qak Qav Qah.





Import QQ QG QN QT Qak Qav QJ.

Import Qab Qaa Qac Qao QU Qah Qaf.







Import Qab.



Import Qaa Qai Qav Qdk.




Import QhK.


Import QkG QeS.




Import Qai QN QT.

Import QJ Qaf Qah.

Import QU Qbb.

Import QG Qau QQ Qao Qaa.

Import Qcz.

Import Qab Qak.

Import Qav Qap.



Import QaP.

Import QaA.

Import Qb3 Qb1.


Import Qc4 QcV QdM Qac Qaz Qcd.









































Import Qaf Qaa.






Import Qav.

Import QkG.











Import Qac.




Import Qak QG.

Import Qap Qai.









Import QaA.





Import Qaz.







Import Qah.






Import QN.

Import QJ.

Import QJ QN.



Import Qaa.







Import QN QT QQ.


Import Qai Qav.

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

Import Qau Qao.



Import QJ.







Import Qac.


Import QN QQ.













Import Qav Qak.


Import Qac QN QT QJ Qaf QG Qao.


Import QaP Qaf QJ QN QG.

Import Qs8 QaKE QaJX QSV.


Import QN QT QJ QU.

Import QG QQ.

Import Qab Qak.

Import Qap.












Import Qdk.



Import Qah QaP Qaf.





Import QG Qak QQ Qab QT QN Qau Qac Qdk QJ Qav QaA.

Import Qjz QhK.



Import Qaz.

Import QN QT QJ Qaf Qah QU.

Import Qbb QG Qau Qao QQ.

Import Qaa Qcz.

Import Qab Qak.

Import Qav Qap.






Import Qb3.















Import QbZ.












Import Qcd.




Import Qab.











































































Import QeS.





































Import QG QQ.

Import QN QT QJ QG.

Import QU.

Import Qak QQ Qab Qdk.


Import QN QJ QG.


Import Qaf.


















Import Qaa.


Import QN QT QJ Qaf Qah QU.

Import QG QQ.

Import Qaa.

Import Qab Qak.


Import Qav Qap.
Import QaP.

Import Qb1.
Import Qc4 QcV Qac.

Import Qcd.


























Import QcV QaP.










Import QN QT QJ Qaf Qah QU.

Import Qbb QG QQ.
Import Qab.

Import Qap.
Import Qc4 QcV QdM.


Import QbZ.




Import QN QT QJ Qaf QG Qao.

Import Qaf QU.



Import QaP.

Import QG.


Import QaP.


Import Qs8.

Import Qah Qai QJ Qaf QG QQ QN QT Qab Qak QU.

Import Qav.

Import Qaa QaP.




Import QaP.



Import Qaa Qjz.

Import Qav.





Import QAQ.

Import Qac Qaa QU Qah QJ Qaf Qab QQ QG QN QT Qao.




Import QU Qah QJ Qaf Qab QQ QG QN QT Qao.

Import Qak Qav Qaa QaP Qai.

Import QhK QJ Qav.





Import Qaa.

Import Qak Qav.







Import Qai.


Import QaP QaA Qaa.





Import Qah QN QQ QG Qaa QJ QU.



Import QQ QU Qac QJ QN QT Qau.


Import QQ.


Import Qac.





Import Qau.

Import QN QT Qah.




Import Qav Qaa Qac QJ Qaf QG QQ QN QT Qab QU Qak Qai Qah.



Import Qap Qaz Qao.



Import Qab QQ QG Qaf QJ Qaa.

Import QN QT Qao.



Import QQ QG QJ Qaf Qaa Qac Qab QU QT QN Qah.




Import Qah Qac.




Import QaA.








Import QQ.


Import Qah.

Import Qab.

Import QG QJ Qaf QQ Qab QT QN Qau Qcz.

Import Qaa QU Qao Qah.


Import Qah.


Import Qah.






Import QU QaA QQ QJ QN QT.

Import QN QT QQ Qac QJ QaA QU.







Import QlR QT Qah QU QbZ Qap QaP QQ Qab QJ Qaa QN Qao QhZ Qau.

Import Qau Qac.








Import Qah QQ QG QN QT QJ Qaf QU Qab Qaa.




Import QJ Qaa Qac QQ QG QN QT QU.











Import pan_commonProps.

Import Qaz QbZ Qap.



Import QU Qaa QQ QN QT Qaf QJ.










Import QU.





Import QG Qah Qao QJ.












Import Qaa Qab Qao Qah.



Import QSC.

Import Qah.







Import QJ.

Import Qab.

Import Qah QG QU Qac QQ Qak Qaf.

Import QN QT Qao QaA Qaa QJ.


Import QQ Qau.

Import QaA.






Import QJ Qac.






Import Qaa Qah.










Import Qah.












Import Qap.











Import QG Qaa Qaf QJ QU QQ QN QT Qab Qav Qak.

Import Qau.


Import Qac.

Import Qah.



Import Qap.


Import QG QJ Qaf QN QT Qau QU Qab Qao.

Import QQ QG.

Import Qaa.







Import QN QT QJ Qaf Qaa Qab QQ QG Qao QU.

Import QQ.


Import QG Qap Qak.





Import QU QaA QQ QJ QN QT.

Import Qac QN QJ Qaf.


Import QaP Qab Qaa QJ.

Import QN QT QJ QQ.

Import QN QT Qah Qbb QQ Qaf QJ Qaa QG.

Import Qav Qak Qaz Qcd QQ.

Import QU.

Import QaA.


Import QU QJ Qaf.

Import Qao.

Import QT QQ Qab QN Qac.


Import Qaa QG.






Import QT QU QJ QQ QG Qaf Qab.


Import QN QT QJ Qaf QQ Qao Qab Qaa Qac Qah QU Qak.




Import QG QaA.








Import QJ QQ QU Qab Qak QN QT.

Import Qac Qah QaP Qao.



Import QeS QJ Qaf QN Qah.

Import QN QU.

Import QT.





Import QaP QG Qaa.

Import HostMemory.

Import Qaf.


Import QT QN QU.

Import QaA QQ.

Import Qau.




Import QN.

Import Qao.


Import Qap.


Import Qau.


Import Qau.
Import Qao.


Import Qab Qaa.



















Import Qap Qak Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.




Import QT.
























Import QT QN QJ Qaf Qbb QG Qaa QQ QU.

Import Qah Qao.

Import Qau.

Import Qap.

Import QT QN QJ Qaf QG QQ Qaa QU.


Import Qap.

Import Qah.












Import Qao.

Import Qai.

Import Qak Qav.

Import Qah Qaa Qab.


Import QT QN QJ Qaf QG QQ Qaa QU.


Import QJ.



Import QN QJ Qaf Qaa QaP.







Import Qaf Qah.




Import Qao Qbb Qab.

Import Qah.

Import QaP Qai Qah QQ QG QJ Qaf QN QT Qab Qaa Qak Qav Qap.




Import Qah Qav Qak QQ Qai Qaf QJ Qaa QN QG Qao.







Import Qab QQ QJ Qaf Qaa QU QN QT Qao.


Import QN QU QJ QT.



Import Qac Qaa QJ QQ QG Qaf Qab QU QN QT Qao Qah.






Import QJ Qaa Qah Qao.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qao.



Import QJ Qaa.














Import Qau QJ.



Import Qac.


Import QG QT QN QJ Qaf Qaa QQ QU Qau.


Import Qac QU Qab.
Import Parameters.




Import QJ.



Import Qab Qac.








Import QG Qac Qab.

Import Qah.






Import QU QQ QJ Qac QN.


Import QQ Qaf QT QN QU.

Import QJ QG Qaa Qac Qau.

Import Qcz Qao QaA.







Import Qcz.





Import Qah Qao QaA.




Import list rich_list.

Import QJ QN QT QU.







Import Qap.

Import QT.

Import Qaa Qao.


Import QU.

Import QT QN QJ Qap QG Qaa QQ.

Import Qav.

Import Qai.


Import QaA QT QU QQ Qab Qac Qaf QJ Qaa Qao Qau.
Import QN.








Import FunctionalExtensionality PropExtensionality.


Import Qav.


Import QG QT QN QJ Qaf Qab QQ Qak Qav Qai QU.





Import Qc4 Qb1.
Import QdM QcV Qac.

Import Qcd Qaz.



Import QN QT Qaa.

Import QN QT QU QaA QQ.


Import Qau QaA QJ QU.

Import Qao QG QJ Qaf Qau Qcz Qab.


Import Qaz Qcd.






Import Qcd Qbb Qah QG Qaf QJ QQ QT QN Qaa Qaz Qav Qak.

Import Qaz.

Import QT Qah Qbb QQ Qaf QJ Qaa QN QG Qcz Qao Qau.





Import QSC.

Import QSC.


Import QU Qac.


Import QSC.




Import QauW QRM.


Import Qap Qak Qai QQ QG QN QJ Qaf Qaa Qaz Qac QU Qab.

Import Qav QT.

Import QaP.

Import Qao.

Import QlR.

Import QhZ QnZ.



Import QgQ QaA.



Import QST QbZ.

Import Qah Qbb QhZ.

Import Qcd.

Import QcV Qb1.









Import Qcd.


Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qaf Qai QaP Qao QcV Qb3 QbZ.

Import Qac.

Import QhZ QaA.

Import QbZ Qao QG QN QT QJ Qaf QQ Qab Qaa Qai QaA.







Import QbZ Qap QG QJ Qaa QaP Qai QU QN QT QQ Qak Qaf Qab.









Import QhZ QbZ.

Import QT QN QJ Qb3 Qab QQ Qai Qao Qaa QG.

Import QaP Qah.



Import Qao.


Import QN QT QU QQ Qab QG QJ Qao Qau.

Import Qb3.

Import Qaa Qac QaP.

Import Qai QhZ QbZ.

Import Q7K Qn1.



Import Qn1 Qb3 QJZ Qau.





Import Qn1 QJZ Qb3 QbZ.

Import Qah Qbb.



Import Qao QbZ QaA Qau Qcz Qai.





Import Qn1 QJZ Qb3.

Import QFw QST.



Import QaDv.

Import QL7.




Import QbZ QG Qc4 Qb1 QcV Qcd Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz.

Import Qkv.



Import Qah QoC Qb3 QG QQ QN QT QJ QaP Qai Qab Qaa.

Import Qc4 QcV QdM Qaf.

Import QaA.

Import Qb1.

Import Qkv QoC.

Import Q7K.

Import Qc4 Q7K.
Import QavF QbDg QFw.


Import Qkv QaP Qs7.


Import QbZ QST.


Import Qc4 QdM Qac.

Import QcV QaP Qai.


Import QbZ.
Import QST QnZ QFV QrW Qs7.





Import QEi.


Import QFV QrW Qs7.


Import Qcd Qaz.


Import QaDv.

Import QEi.

Import QL7 QFV Qn1.

Import Qn1 QEi QL7 QnZ QJ Qaf QG QU QN QT QQ Qab Qaa Qak Qav QlR Qaz Qao Qai Qap Qb3 Qcd.

Import QaP QJZ.

Import List.

Import Qn1 QbZ QJ Qaf QG QQ Qab Qaa Qai Qao Qb3 Qac QhZ.

Import QFV Qc4 Qb1 Qaz Qs7 QN QT.

Import QoC Qs7 Qkv Qcz QG QaP Qau.

Import Qaz QU Qac QN QT QJ Qaf QQ QG.

Import QaA.

Import QT QU QJ QQ Qak Qab.

Import Qaz.


Import QL7.



Import QG QJ Qaa QU Qao QlR Qap QaP Qai QQ QN QT Qav Qak Qab.


Import QaP QJZ Qb3.

Import Qaf.



Import QbzH Qcd.

Import QFw Qav Qak.


Import Qah QaP.



Import Qbb Qah Qaa Qcd.

Import QL7 QEi.

Import QaA Q8o Qah Qav QGG QEi Qap Qak QaP Qbb QQ Qab Qai QJ QoC Qaa QG Qao.

Import QFw.

Import Qb3.

Import QY6.

Import QN QT QJ QQ QG Qab Qaa QoC Qb3.

Import Qkv Qc4 Qb1 Qn1 QhZ Qs7 QbZ QaP Qai Qac Qaa Qaf QaA Qau Qcz.




Import Qab Qao.









Import Qab.


Import QT QN QJ Qaf Qap QG Qaa QQ QU.

Import Qah.


Import Qao.

Import Qab.


Import Qbb Qah Qaf.

Import QaA QT QQ Qab Qaf QJ Qac QN Qao.


Import Qbb Qaa Qah.





Import QL7.

Import Qdk Qao.

Import Qb3 Qab QU.


Import Qau.

Import QoC Qah.


Import Qb3.

Import QaA.

Import Qb3 QaP.


Import Qdk.


Import QN QT Qaf QJ QG Qbb.



Import Qai QQ Qab QaP QU.

Import Qah.

Import Qaa QaA.

Import Qau.

Import QoC.

Import QN QT QJ Qaf QG QQ Qao Qau Qdk.

Import QaA Qb3 Qaa QU Qak Qav Qap QT QN.

Import QaA.


Import QT QN QaA QQ.


Import QJ Qah Qao Qau.

Import QG Qao.

Import Qaf.

Import Qbb Qaa QJ Qaf QG QT QN QU.


Import Qap Qak.

Import Qcd Qah Qbb.

Import Qaid QY6 Q8o QGG.

Import QarS.

Import Qc4 QcV QdM Qdk Qai.












Import Qau.












Import Qao Qs7 Qcz Qac.

Import QcV Qc4 Qb1 QU QaA Qac Qai Qak Qab Qaa QG QQ QN QT Qaf QJ.

Import QbZ Qav.

Import Qau.






Import QL7.

Import QJ.

Import Qau.

Import Qn1.


Import QIh.
Import QcV Qau.
Import Qc4 QaP Qb1.
Import QOJ.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Lemma open_system_call2 {F}(u v:state 64 F)args:
panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z /\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
system_call_entry args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

 



 



 
End Qac3.
